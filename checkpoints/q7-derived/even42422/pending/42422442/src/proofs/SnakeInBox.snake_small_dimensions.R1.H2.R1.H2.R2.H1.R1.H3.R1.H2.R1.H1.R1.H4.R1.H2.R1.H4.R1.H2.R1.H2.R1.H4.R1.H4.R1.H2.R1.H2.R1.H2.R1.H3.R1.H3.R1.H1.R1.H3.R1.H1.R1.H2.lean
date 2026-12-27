import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s29041 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293509) (lf 57349) (lf 57349)) (node (lf 972861642219094152) (lf 9664266256) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953575599) (lf 131953475846196) (lf 12953575599) (lf 12953575599)) (node (lf 8929278100447367282850) (lf 107761535320076) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13356032135) (lf 3228023) (lf 13356032135) (lf 13356032135)) (node (lf 1035927981531652258) (lf 8855446045267516456984) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 48933703852041) (lf 1130531058946473992) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175177963) (lf 91270471270436) (lf 16175177963) (lf 16175177963))) (node (node (lf 9731956875) (lf 954852741804097566) (lf 9731956875) (lf 9731956875)) (node (lf 131404458762415) (lf 7084324430306089467934) (lf 131404458762415) (lf 131404458762415)) (node (lf 119311307530437) (lf 16846340214) (lf 119311307530437) (lf 119311307530437)) (node (lf 16443416757) (lf 17181868148) (lf 16443416757) (lf 16443416757))) (node (node (lf 117108525703317) (lf 1597512) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819292311) (lf 15033172008) (lf 12819292311) (lf 12819292311)) (node (lf 2056413) (lf 1130538761970434152) (lf 2056413) (lf 2056413)) (lf 3408145))) (node (node (node (lf 1204363) (lf 3244369) (lf 1204363) (lf 1204363)) (node (lf 8117414155484147122316) (lf 8855139800492854706200) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 141300197728433) (lf 963875879145504832) (lf 141300197728433) (lf 141300197728433)) (node (lf 15906676933) (lf 91268994875406) (lf 15906676933) (lf 15906676933))) (node (node (lf 84122371432583) (lf 684626312694005776) (lf 84122371432583) (lf 84122371432583)) (node (lf 90068884478223274941366282) (lf 963856087935942684) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120960239304844) (lf 1130537656418992142) (lf 120960239304844) (lf 120960239304844)) (node (lf 16175194287) (lf 127554489745446) (lf 16175194287) (lf 16175194287))) (node (node (lf 9346855575561) (lf 327715) (lf 9346855575561) (lf 9346855575561)) (node (lf 132503030833297) (lf 98966650126366) (lf 132503030833297) (lf 132503030833297)) (node (lf 48934106488855) (lf 1044926383417786406) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023657) (lf 7969885242734605287460) (lf 2023657) (lf 2023657))) (node (node (lf 47830433718291) (lf 16107044931) (lf 47830433718291) (lf 47830433718291)) (node (lf 516157) (lf 8265006130714777223212) (lf 516157) (lf 516157)) (node (lf 1843421) (lf 7231790284410349322248) (lf 1843421) (lf 1843421)) (lf 3359007))) (node (node (node (lf 9463472261) (lf 3440993) (lf 9463472261) (lf 9463472261)) (node (lf 352291) (lf 7822194189957278826520) (lf 352291) (lf 352291)) (node (lf 14295801989) (lf 14227767368) (lf 14295801989) (lf 14295801989)) (node (lf 16040927463) (lf 107762072190996) (lf 16040927463) (lf 16040927463))) (node (node (lf 15944059559947) (lf 783709902542848024) (lf 15944059559947) (lf 15944059559947)) (node (lf 97318390292645) (lf 98966515908636) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750363153) (lf 1130494776001740822) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419363537) (lf 118760409858116) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 792713258540826760) (lf 819754099167117364) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 16308953267) (lf 7896161313535881281566) (lf 16308953267) (lf 16308953267)) (node (lf 9076770979996205891734) (lf 891820488761327684) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1711431637323710524) (lf 140751985311832) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 118207768879239) (lf 7084252365015470014480) (lf 118207768879239) (lf 118207768879239)) (node (lf 1466523) (lf 98967723868206) (lf 1466523) (lf 1466523)) (node (lf 53332690018385) (lf 134149546344456) (lf 53332690018385) (lf 53332690018385)) (lf 3162411))) (node (node (node (lf 1543626759) (lf 3178861) (lf 1543626759) (lf 1543626759)) (node (lf 1026915284114751620) (lf 7822284261949826400280) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964805) (lf 1130480481410842632) (lf 48933166964805) (lf 48933166964805)) (node (lf 13282128667113555558440) (lf 9003056024455457079316) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11611021453) (lf 819744752848519196) (lf 11611021453) (lf 11611021453)) (node (lf 8707709976289488437388) (lf 8265096193911231774748) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5839167571) (lf 16845930564) (lf 5839167571) (lf 5839167571)) (node (lf 7986913395) (lf 17181573200) (lf 7986913395) (lf 7986913395))) (node (node (lf 46731190509587) (lf 105564055601216) (lf 46731190509587) (lf 46731190509587)) (node (lf 12148056213) (lf 12080021544) (lf 12148056213) (lf 12148056213)) (node (lf 14564384981) (lf 1130531063107223622) (lf 14564384981) (lf 14564384981)) (lf 3350935)) (node (node (lf 48929945346057) (lf 810727102596153360) (lf 48929945346057) (lf 48929945346057)) (node (lf 499741) (lf 131953073193006) (lf 499741) (lf 499741)) (node (lf 942187) (lf 8560172030501967134728) (lf 942187) (lf 942187)) (lf 3359035)))) (node (node (node (node (lf 548875) (lf 3260743) (lf 548875) (lf 548875)) (node (lf 1302683) (lf 123154966773776) (lf 1302683) (lf 1302683)) (node (lf 12819226783) (lf 954863182198407222) (lf 12819226783) (lf 12819226783)) (node (lf 7047258181) (lf 127552744914956) (lf 7047258181) (lf 7047258181))) (node (node (lf 22541129293831) (lf 3187075) (lf 22541129293831) (lf 22541129293831)) (node (lf 22542605918217) (lf 6346391615862070296604) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485861384) (lf 1130538755527983112) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132507057823917) (lf 114360215797796) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 96217938927759) (lf 10940039198) (lf 96217938927759) (lf 96217938927759)) (node (lf 8781442908838841073806) (lf 8264916051025648255006) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 119311307415701) (lf 747687708499165220) (lf 119311307415701) (lf 119311307415701)) (node (lf 65427854778423) (lf 7969741127546529169444) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 117108525670533) (lf 1080980466318344259) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653868811560468630) (lf 8264925065921484406828) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826971) (lf 140754334613612) (lf 1826971) (lf 1826971)) (lf 3277077))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10551960982613777399830) (lf 7822131139562495524888) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 581699) (lf 7896161332227578953792) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 127552879132686) (lf 15369543845) (lf 15369543845))) (node (node (lf 79174032212100) (lf 89619861930000) (lf 79174032212100) (lf 79174032212100)) (node (lf 11745452171) (lf 7084324429206577840156) (lf 11745452171) (lf 11745452171)) (node (lf 14966988999) (lf 16845537300) (lf 14966988999) (lf 14966988999)) (node (lf 1974385) (lf 13154779204) (lf 1974385) (lf 1974385))) (node (node (lf 1224988445433233416) (lf 810742495423397932) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1080961229026328720) (lf 8855256897381701435422) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 119311441748167) (lf 1130537658029604902) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007273) (lf 9076843009546522525732) (lf 2007273) (lf 2007273))) (node (node (lf 47832447000599) (lf 684626310882066448) (lf 47832447000599) (lf 47832447000599)) (node (lf 417835) (lf 1080958476085690412) (lf 417835) (lf 417835)) (node (lf 1810589) (lf 8559955857719852957704) (lf 1810589) (lf 1810589)) (lf 3490079))) (node (node (node (lf 10000375941) (lf 3539297) (lf 10000375941) (lf 10000375941)) (node (lf 1400995) (lf 8264925054926368129048) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 15033172040) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 134150351650836) (lf 16040911047) (lf 16040911047))) (node (node (lf 9887652990688889487364) (lf 89620398800920) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318390243469) (lf 864776895194464284) (lf 97318390243469) (lf 97318390243469)) (node (lf 1513271053890756624) (lf 1130537656955863062) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 132507057856689) (lf 17181474884) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 936845489248256136) (lf 954862082686738484) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 29140480991253) (lf 8855401012569777553438) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332287348821) (lf 1130522266879852612) (lf 53332287348821) (lf 53332287348821)) (node (lf 141303419248833) (lf 7674737355146901635140) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 118209782145171) (lf 7822131135164449013776) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056347) (lf 8265006131814288850990) (lf 2056347) (lf 2056347)) (node (lf 1585320401457348688) (lf 1153011673687425032) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3457325))) (node (node (node (lf 4764917767) (lf 3162479) (lf 4764917767) (lf 4764917767)) (node (lf 30239724216359) (lf 105563317338136) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729796874311) (lf 10402988040) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449976939) (lf 11812388886) (lf 7449976939) (lf 7449976939))) (node (node (lf 11611119757) (lf 954852741669879836) (lf 11611119757) (lf 11611119757)) (node (lf 61026049777679) (lf 8855401011470265925660) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309215443) (lf 16846028880) (lf 16309215443) (lf 16309215443)) (node (lf 16309182643) (lf 134154915053656) (lf 16309182643) (lf 16309182643))) (node (node (lf 46732801155093) (lf 1008911880586788928) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857884217955877012) (lf 1008911876090232872) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384921) (lf 1130533262801600592) (lf 14564384921) (lf 14564384921)) (lf 3547567)) (node (node (lf 1261056275853262868) (lf 98965710602256) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12685058221) (lf 7822284277342989189172) (lf 12685058221) (lf 12685058221)) (node (lf 1892581) (lf 7969930263337716285448) (lf 1892581) (lf 1892581)) (lf 3506491)))) (node (node (node (node (lf 1138821) (lf 3457353) (lf 1138821) (lf 1138821)) (node (lf 10478164998020038606868) (lf 6346382606463792283672) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 175926223028284) (lf 12214403126) (lf 175926223028284) (lf 175926223028284)) (node (lf 7315693605) (lf 17181016076) (lf 7315693605) (lf 7315693605))) (node (node (lf 40133852274697) (lf 3416479) (lf 40133852274697) (lf 40133852274697)) (node (lf 1333088032240467976) (lf 711654507863588892) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14027366541) (lf 1130494775330652172) (lf 14027366541) (lf 14027366541)) (node (lf 1957999) (lf 134151425392676) (lf 1957999) (lf 1957999))) (node (node (lf 10671480971) (lf 98966985670696) (lf 10671480971) (lf 10671480971)) (node (lf 106114751783085) (lf 7895990176750040891422) (lf 106114751783085) (lf 106114751783085)) (node (lf 8117540287063797563540) (lf 1130537657895387172) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1684411688424226870) (lf 972874287541846052) (lf 1684411688424226870) (lf 1684411688424226870))) (node (node (lf 7822122132367603810436) (lf 1080981565829988419) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953510041) (lf 7896017206044386557996) (lf 12953510041) (lf 12953510041)) (node (lf 1810525) (lf 140754334679156) (lf 1810525) (lf 1810525)) (lf 3408153))) (node (node (node (lf 2483101701) (lf 3359067) (lf 2483101701) (lf 2483101701)) (node (lf 855771350710796430) (lf 86871619387416) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1630403) (lf 8265105220901695832128) (lf 1630403) (lf 1630403)) (node (lf 7986815079) (lf 7231862345302922264590) (lf 7986815079) (lf 7986815079))) (node (node (lf 1006739467) (lf 1080953530431176720) (lf 1006739467) (lf 1006739467)) (node (lf 24741897609229) (lf 94568469331996) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040648847) (lf 1130522263658627092) (lf 16040648847) (lf 16040648847)) (node (lf 62129722695761) (lf 15570698344) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 97316511015053) (lf 963864889196724268) (lf 97316511015053) (lf 97316511015053)) (node (lf 1466419) (lf 7896071241543333707806) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 138001998282822) (lf 135804250415303) (lf 135804250415303)) (node (lf 2105561) (lf 140749300875302) (lf 2105561) (lf 2105561))) (node (node (lf 84023517546408279781031942) (lf 7084234350616960499728) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1548459) (lf 8855392013067104190508) (lf 1548459) (lf 1548459)) (node (lf 6376054815) (lf 91268592222216) (lf 6376054815) (lf 6376054815)) (lf 3227941))) (node (node (node (lf 13221666949) (lf 3309923) (lf 13221666949) (lf 13221666949)) (node (lf 29139809902597) (lf 8264952076524132401176) (lf 29139809902597) (lf 29139809902597)) (node (lf 12027736542807803314182) (lf 117661971955796) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15503777959) (lf 9002749779680795328532) (lf 15503777959) (lf 15503777959))) (node (node (lf 95118293049483) (lf 963853888912646168) (lf 95118293049483) (lf 95118293049483)) (node (lf 130304007577741) (lf 8855301932278463594524) (lf 130304007577741) (lf 130304007577741)) (node (lf 16175079633) (lf 16845668388) (lf 16175079633) (lf 16175079633)) (node (lf 141303419314353) (lf 135253218738246) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10134659219) (lf 12080021539) (lf 10134659219) (lf 10134659219)) (node (lf 11363464594523139899412) (lf 963864884028997672) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 48934106505241) (lf 1130534361507938372) (lf 48934106505241) (lf 48934106505241)) (node (lf 3195139) (lf 1153035866970128452) (lf 3195139) (lf 3195139))) (node (node (lf 6715326495144419672198) (lf 9664004112) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362575917) (lf 1080959575597318190) (lf 4362575917) (lf 4362575917)) (node (lf 9445746397716005191888) (lf 882802293115224072) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3277107))) (node (node (node (lf 10134560903) (lf 3457393) (lf 10134560903) (lf 10134560903)) (node (lf 30239724199943) (lf 1080947480969412632) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729259986953) (lf 747682759421771784) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943787) (lf 127553416003606) (lf 16040943787) (lf 16040943787))) (node (node (lf 25840603766799) (lf 89620801191966) (lf 25840603766799) (lf 25840603766799)) (node (lf 11142328850567594852366) (lf 131951865233436) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1744981) (lf 16846225512) (lf 1744981) (lf 1744981)) (node (lf 7852679221) (lf 130857453863016) (lf 7852679221) (lf 7852679221))) (node (node (lf 86321931657363) (lf 116553870278691) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424633258007) (lf 123151745351720) (lf 65424633258007) (lf 65424633258007)) (node (lf 1008925627905638552) (lf 1130533263338471512) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3211529)) (node (node (lf 10268893333) (lf 864770298124697616) (lf 10268893333) (lf 10268893333)) (node (lf 1564735) (lf 1008905279020531764) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 1153049057083326472) (lf 1876131) (lf 1876131)) (lf 3440961)))) (node (node (node (node (lf 1138823) (lf 3293515) (lf 1138823) (lf 1138823)) (node (lf 846763051944411276) (lf 702645109585575960) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 21475369020) (lf 117659958689846) (lf 21475369020) (lf 21475369020)) (node (lf 15906709733) (lf 9076536751577721241612) (lf 15906709733) (lf 15906709733))) (node (node (lf 79791760605864921497911300) (lf 3539325) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1400875) (lf 86871887822876) (lf 1400875) (lf 1400875)) (node (lf 14832672909) (lf 1130494775464869902) (lf 14832672909) (lf 14832672909)) (node (lf 16175194347) (lf 107763280150566) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745222791) (lf 4832387112) (lf 11745222791) (lf 11745222791)) (node (lf 132504104607919) (lf 7084360459103108497438) (lf 132504104607919) (lf 132504104607919)) (node (lf 9003002018649834291348) (lf 1130511269750145062) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 135805995245751) (lf 7969876235535350530084) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7822230220957885309060) (lf 15033172003) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1581237) (lf 8264961094718503436332) (lf 1581237) (lf 1581237)) (node (lf 761941) (lf 6051171642093026263048) (lf 761941) (lf 761941)) (lf 3440925))) (node (node (node (lf 4630618117) (lf 3539291) (lf 4630618117) (lf 4630618117)) (node (lf 8191210140077751713934) (lf 10200875032) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11953940559313576148996) (lf 131954281152576) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449927751) (lf 936845489046421518) (lf 7449927751) (lf 7449927751))) (node (node (lf 11476770955) (lf 734172511369134104) (lf 11476770955) (lf 11476770955)) (node (lf 59926403915789) (lf 95667980976156) (lf 59926403915789) (lf 59926403915789)) (node (lf 130856783577230) (lf 1130538756333289492) (lf 130856783577230) (lf 130856783577230)) (node (lf 132507192107185) (lf 16510222454) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 97316510998665) (lf 11543273516) (lf 97316510998665) (lf 97316510998665)) (node (lf 12282405043) (lf 963857187447832606) (lf 12282405043) (lf 12282405043)) (node (lf 135804653068487) (lf 138004548419692) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056427) (lf 936856486444400708) (lf 2056427) (lf 2056427))) (node (node (lf 87421443301511) (lf 8264825971336519286800) (lf 87421443301511) (lf 87421443301511)) (node (lf 1564843) (lf 117659287601196) (lf 1564843) (lf 1564843)) (node (lf 1827031) (lf 114358336749576) (lf 1827031) (lf 1827031)) (lf 3227943))) (node (node (node (lf 1006706695) (lf 3228009) (lf 1006706695) (lf 1006706695)) (node (lf 125906229502117) (lf 819738699897421848) (lf 125906229502117) (lf 125906229502117)) (node (lf 14430036103) (lf 123159664394326) (lf 14430036103) (lf 14430036103)) (node (lf 62129453998121) (lf 972874286468104212) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 95117487743109) (lf 10201096216) (lf 95117487743109) (lf 95117487743109)) (node (lf 8707709976289488486564) (lf 1008892084880998428) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15101206673) (lf 1441947) (lf 15101206673) (lf 15101206673)) (node (lf 9445818464107210014896) (lf 129756331606096) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 7748434236364146507923) (lf 954863187500105782) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170917) (lf 11677319208) (lf 12148170917) (lf 12148170917)) (node (lf 53332287234073) (lf 1130517868967493702) (lf 53332287234073) (lf 53332287234073)) (node (lf 3285391) (lf 8560262142076933308496) (lf 3285391) (lf 3285391))) (node (node (lf 7896026205551489900678) (lf 6641611572038928285712) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4094074909) (lf 8265105211006091182126) (lf 4094074909) (lf 4094074909)) (node (lf 1153045214564909264) (lf 140749300629512) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3522869))) (node (node (node (lf 11208351879) (lf 3228021) (lf 11208351879) (lf 11208351879)) (node (lf 88859811084653856798556166) (lf 116558433779736) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57730333745221) (lf 1130512367248523272) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315742765) (lf 7231862349700968775702) (lf 7315742765) (lf 7315742765))) (node (node (lf 9961448974183116652550) (lf 864780749256523806) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 105015240155303) (lf 1008893184392364062) (lf 105015240155303) (lf 105015240155303)) (node (lf 64327135043605) (lf 16375832692) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724904574675183108148) (lf 17181802604) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 117108525670547) (lf 131948912115779) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512784544503578646) (lf 1008922871206674472) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 778267) (lf 140754334449752) (lf 778267) (lf 778267)) (lf 3195149)) (node (node (lf 10268876937) (lf 105562780467216) (lf 10268876937) (lf 10268876937)) (node (lf 4228309039) (lf 116560312827956) (lf 4228309039) (lf 4228309039)) (node (lf 1892515) (lf 6051207673089068548108) (lf 1892515) (lf 1892515)) (lf 3547567))))) (node (node (node (node (node (lf 90117) (lf 3162439) (lf 90117) (lf 90117)) (node (lf 237595) (lf 8265096187314162008080) (lf 237595) (lf 237595)) (node (lf 12953575583) (lf 8265006136212335362102) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 108861046964236) (lf 1876069) (lf 1876069))) (node (node (lf 7305658333200028598407) (lf 3252619) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1035923583015338118) (lf 123155503644696) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729796874249) (lf 1130533257969762312) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507057873069) (lf 11812503588) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 87420906365063) (lf 954849988058832926) (lf 87420906365063) (lf 87420906365063)) (node (lf 131403384938639) (lf 774706002158518302) (lf 131403384938639) (lf 131403384938639)) (node (lf 117112149942421) (lf 2097179) (lf 117112149942421) (lf 117112149942421)) (node (lf 134705544077493) (lf 17181884534) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117108257235077) (lf 963886879429279828) (lf 117108257235077) (lf 117108257235077)) (node (lf 12282290327) (lf 16107044904) (lf 12282290327) (lf 12282290327)) (node (lf 1810587) (lf 140754334580840) (lf 1810587) (lf 1810587)) (lf 3440913))) (node (node (node (lf 1335435) (lf 3424597) (lf 1335435) (lf 1335435)) (node (lf 1302559) (lf 85772107743256) (lf 1302559) (lf 1302559)) (node (lf 17248559281) (lf 1008911876090298432) (lf 17248559281) (lf 17248559281)) (node (lf 15906676901) (lf 11812323342) (lf 15906676901) (lf 15906676901))) (node (node (lf 84122371432581) (lf 711647910458277904) (lf 84122371432581) (lf 84122371432581)) (node (lf 11745468587) (lf 1008892084880736284) (lf 11745468587) (lf 11745468587)) (node (lf 129756332327052) (lf 1130538755930636302) (lf 129756332327052) (lf 129756332327052)) (node (lf 16040943791) (lf 130853024677926) (lf 16040943791) (lf 16040943791))) (node (node (lf 44531361898509) (lf 1335336) (lf 44531361898509) (lf 44531361898509)) (node (lf 132504104607889) (lf 819741998432305182) (lf 132504104607889) (lf 132504104607889)) (node (lf 65426915254295) (lf 1130531060959739942) (lf 65426915254295) (lf 65426915254295)) (node (lf 2023641) (lf 8560181053094384680996) (lf 2023641) (lf 2023641))) (node (node (lf 30238650343447) (lf 16107724912) (lf 30238650343447) (lf 30238650343447)) (node (lf 516147) (lf 105564659515436) (lf 516147) (lf 516147)) (node (lf 15101304989) (lf 7305577260705321746440) (lf 15101304989) (lf 15101304989)) (lf 3408159))) (node (node (node (lf 10000343173) (lf 3473761) (lf 10000343173) (lf 10000343173)) (node (lf 417827) (lf 8264916047727113371672) (lf 417827) (lf 417827)) (node (lf 15369543813) (lf 1008923970718318664) (lf 15369543813) (lf 15369543813)) (node (lf 15638257863) (lf 114359142055956) (lf 15638257863) (lf 15638257863))) (node (node (lf 24740957888523) (lf 810737553325326360) (lf 24740957888523) (lf 24740957888523)) (node (lf 97318390292621) (lf 7084369465202851627036) (lf 97318390292621) (lf 97318390292621)) (node (lf 62127843385361) (lf 138000521674774) (lf 62127843385361) (lf 62127843385361)) (node (lf 141303419363505) (lf 127556503011396) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 936828446616682632) (lf 864790088998453300) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16308920467) (lf 8265096195010743402526) (lf 16308920467) (lf 16308920467)) (node (lf 9076798002144061472918) (lf 1130512371275055172) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17248952545) (lf 140753059053672) (lf 17248952545) (lf 17248952545))) (node (node (lf 118209782161559) (lf 702640711539064848) (lf 118209782161559) (lf 118209782161559)) (node (lf 2056371) (lf 8264961095818015064110) (lf 2056371) (lf 2056371)) (node (lf 53332555800657) (lf 135249057988616) (lf 53332555800657) (lf 53332555800657)) (lf 3244331))) (node (node (node (lf 2617368583) (lf 3195245) (lf 2617368583) (lf 2617368583)) (node (lf 1026919682161262724) (lf 7896071238244798824472) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729259987013) (lf 1130481580922486792) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175145191) (lf 1153055654958497812) (lf 16175145191) (lf 16175145191))) (node (node (lf 95118293049477) (lf 819740898585133084) (lf 95118293049477) (lf 95118293049477)) (node (lf 1433647) (lf 8855392004271011168284) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 13288824902) (lf 14430150867) (lf 14430150867)) (node (lf 7852679219) (lf 127557845188696) (lf 7852679219) (lf 7852679219))) (node (node (lf 15944596496389) (lf 954868685058244672) (lf 15944596496389) (lf 15944596496389)) (node (lf 16443154597) (lf 100060390408232) (lf 16443154597) (lf 16443154597)) (node (lf 119311441764505) (lf 140754334302278) (lf 119311441764505) (lf 119311441764505)) (lf 3449251)) (node (node (lf 48929945329673) (lf 7822230214356251344912) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953559221) (lf 8264961099116549947444) (lf 12953559221) (lf 12953559221)) (node (lf 876611) (lf 1153029265873731592) (lf 876611) (lf 876611)) (lf 3391803)))) (node (node (node (node (lf 548883) (lf 3293511) (lf 548883) (lf 548883)) (node (lf 1269907) (lf 131951059927056) (lf 1269907) (lf 1269907)) (node (lf 864796144030826654) (lf 963870381587365942) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7047258149) (lf 129751768203276) (lf 7047258149) (lf 7047258149))) (node (node (lf 40133315338247) (lf 3219847) (lf 40133315338247) (lf 40133315338247)) (node (lf 57727112241189) (lf 6420178592157042720796) (lf 57727112241189) (lf 57727112241189)) (node (lf 1486246156182241290) (lf 140754333794312) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 16175177901) (lf 118758262374436) (lf 16175177901) (lf 16175177901))) (node (node (lf 10671497359) (lf 10603749406) (lf 10671497359) (lf 10671497359)) (node (lf 8781505959783715651726) (lf 94568603549726) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 121510330671253) (lf 1130494776941264932) (lf 121510330671253) (lf 121510330671253)) (node (lf 1684411689229664310) (lf 8560036937906308562980) (lf 1684411689229664310) (lf 1684411689229664310))) (node (node (lf 117110136348821) (lf 14227767331) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953510069) (lf 95669054717996) (lf 12953510069) (lf 12953510069)) (node (lf 2056403) (lf 1130537662861443182) (lf 2056403) (lf 2056403)) (lf 3326229))) (node (node (node (lf 1089541) (lf 3178841) (lf 1089541) (lf 1089541)) (node (lf 10551960982613777399822) (lf 7895918115857467949080) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 614467) (lf 8265096213702441074752) (lf 614467) (lf 614467)) (node (lf 9003074085041038983332) (lf 135249460641806) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 83572078723204) (lf 954852740864573456) (lf 83572078723204) (lf 83572078723204)) (node (lf 15772016811) (lf 7822194192156302082076) (lf 15772016811) (lf 15772016811)) (node (lf 16040730823) (lf 1130494775867523092) (lf 16040730823) (lf 16040730823)) (node (lf 62129856946281) (lf 13288996934) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1225023080250851340) (lf 819749701120606252) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 8855301943827497320592) (lf 100066161770526) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 119311441748119) (lf 1130538757541249062) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007257) (lf 1153049058962374692) (lf 2007257) (lf 2007257))) (node (node (lf 47832447049751) (lf 6420151563962208682000) (lf 47832447049751) (lf 47832447049751)) (node (lf 11584834534455200006170) (lf 11543314476) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1826911) (lf 1153002877594271752) (lf 1826911) (lf 1826911)) (lf 3522847))) (node (node (node (lf 11074117765) (lf 3162467) (lf 11074117765) (lf 11074117765)) (node (lf 1466531) (lf 95667712540696) (lf 1466531) (lf 1466531)) (node (lf 56630687883271) (lf 16107044936) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040911015) (lf 135249863294996) (lf 16040911015) (lf 16040911015))) (node (node (lf 86321394720907) (lf 83567716098072) (lf 86321394720907) (lf 86321394720907)) (node (lf 130304007577765) (lf 7822284264148849655836) (lf 130304007577765) (lf 130304007577765)) (node (lf 1843409) (lf 1130538756467507222) (lf 1843409) (lf 1843409)) (node (lf 141303419347121) (lf 114362497499206) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 936845489248239752) (lf 963869282075697204) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 64324987412517) (lf 117658348077086) (lf 64324987412517) (lf 64324987412517)) (node (lf 48934106603545) (lf 1044942876092203076) (lf 48934106603545) (lf 48934106603545)) (node (lf 141303352131776) (lf 8560181070686570725444) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 100615985488007) (lf 86871082516496) (lf 100615985488007) (lf 100615985488007)) (node (lf 9224227824150015983770) (lf 105564793733166) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1585320401457315920) (lf 792724803009429512) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359023))) (node (node (node (lf 4765048839) (lf 3211631) (lf 4765048839) (lf 4765048839)) (node (lf 25841275035655) (lf 954846689523990552) (lf 25841275035655) (lf 25841275035655)) (node (lf 44535120453641) (lf 16845438984) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742795) (lf 108861718052886) (lf 7315742795) (lf 7315742795))) (node (node (lf 6346382602072256233604) (lf 1080949679992627228) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11142112669538808283150) (lf 117658213859356) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14430134419) (lf 14496784472) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056519836713138) (lf 135254426697816) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 29139004465157) (lf 12885426211) (lf 29139004465157) (lf 29139004465157)) (node (lf 1499191) (lf 12885426216) (lf 1499191) (lf 1499191)) (node (lf 15101272277) (lf 1130537660848177232) (lf 15101272277) (lf 15101272277)) (lf 3358983)) (node (node (lf 1261056275853262856) (lf 819734301850910736) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 12685058205) (lf 8265006135112823734324) (lf 12685058205) (lf 12685058205)) (node (lf 1925349) (lf 8560226073697495678984) (lf 1925349) (lf 1925349)) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3539273) (lf 1204357) (lf 1204357)) (node (lf 10478164998020038606860) (lf 6641530511643681980440) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 175926223028284) (lf 8265096208204882935862) (lf 175926223028284) (lf 175926223028284)) (node (lf 7852564549) (lf 7231862344203410636812) (lf 7852564549) (lf 7852564549))) (node (node (lf 40134926016521) (lf 3441021) (lf 40134926016521) (lf 40134926016521)) (node (lf 1333122667058085924) (lf 7895918118056491204636) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 14832771213) (lf 882790748511567884) (lf 14832771213) (lf 14832771213)) (node (lf 62129856897071) (lf 135250937036836) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 11745222795) (lf 100066497314856) (lf 11745222795) (lf 11745222795)) (node (lf 97318524526737) (lf 8264925058224903012382) (lf 97318524526737) (lf 97318524526737)) (node (lf 9003002018649834406036) (lf 140754334023716) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577880279) (lf 1107982276363206692) (lf 16577880279) (lf 16577880279))) (node (node (lf 7822230220957885309074) (lf 14362001443) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1581239) (lf 8264952087519248678956) (lf 1581239) (lf 1581239)) (node (lf 6510321749) (lf 76974940848136) (lf 6510321749) (lf 6510321749)) (lf 3424537))) (node (node (node (lf 4630585349) (lf 3391835) (lf 4630585349) (lf 4630585349)) (node (lf 999886538786652302) (lf 810731499300388888) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1728707) (lf 8855401031261475225664) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 7305649321597894688782) (lf 7047274567) (lf 7047274567))) (node (node (lf 2885787659) (lf 9663963152) (lf 2885787659) (lf 2885787659)) (node (lf 59926403964965) (lf 7084333436405832597532) (lf 59926403964965) (lf 59926403964965)) (node (lf 130856783577286) (lf 1130531059751780372) (lf 130856783577286) (lf 130856783577286)) (node (lf 1657386792662171728) (lf 15839133804) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 97316511015049) (lf 1008900885470511148) (lf 97316511015049) (lf 97316511015049)) (node (lf 3691421747) (lf 8265006123018195828766) (lf 3691421747) (lf 3691421747)) (node (lf 119311441649815) (lf 138002669371472) (lf 119311441649815) (lf 119311441649815)) (node (lf 1908953) (lf 8560262118987189125158) (lf 1908953) (lf 1908953))) (node (node (lf 87421443301523) (lf 684626313029550096) (lf 87421443301523) (lf 87421443301523)) (node (lf 1548443) (lf 116559775957036) (lf 1548443) (lf 1548443)) (node (lf 15101321431) (lf 11812274184) (lf 15101321431) (lf 15101321431)) (lf 3260709))) (node (node (node (lf 13221798021) (lf 3342691) (lf 13221798021) (lf 13221798021)) (node (lf 88255274378863047984037892) (lf 8855247886883911794712) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821732469624815622) (lf 8855446078252865290324) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266164902) (lf 792724803814735892) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10537246859) (lf 1080947480969371672) (lf 10537246859) (lf 10537246859)) (node (lf 130304812884133) (lf 105563585773596) (lf 130304812884133) (lf 130304812884133)) (node (lf 15101206673) (lf 11141341222) (lf 15101206673) (lf 15101206673)) (node (lf 132506789224625) (lf 17181491270) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14161191059) (lf 12080930868) (lf 14161191059) (lf 14161191059)) (node (lf 11363716799950764785700) (lf 1008900880973791272) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 53332287332425) (lf 1130537660042870852) (lf 53332287332425) (lf 53332287332425)) (node (lf 3219847) (lf 8560262135479863541828) (lf 3219847) (lf 3219847))) (node (node (lf 7895918115861830975622) (lf 6420241635954756255760) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362575901) (lf 11677532206) (lf 4362575901) (lf 4362575901)) (node (lf 1013431976714764496) (lf 891809492369981448) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3375413))) (node (node (node (lf 11208302727) (lf 3482023) (lf 11208302727) (lf 11208302727)) (node (lf 56628540203047) (lf 10201137176) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933703852101) (lf 1130494775062216712) (lf 48933703852101) (lf 48933703852101)) (node (lf 1126030764565946538) (lf 135249997512726) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 25840603750411) (lf 86865915215902) (lf 25840603750411) (lf 25840603750411)) (node (lf 11142328850567594819598) (lf 774706000279437342) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327403610181) (lf 16846258284) (lf 64327403610181) (lf 64327403610181)) (node (lf 7852564565) (lf 135255500439656) (lf 7852564565) (lf 7852564565))) (node (node (lf 99516071190675) (lf 116559171977288) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424633159703) (lf 131948912115752) (lf 65424633159703) (lf 65424633159703)) (node (lf 778333) (lf 1130534362850115672) (lf 778333) (lf 778333)) (lf 3293449)) (node (node (lf 10268893321) (lf 7822284257551779889168) (lf 10268893321) (lf 10268893321)) (node (lf 4362592311) (lf 1080962874132201524) (lf 4362592311) (lf 4362592311)) (node (lf 1925351) (lf 78074720927756) (lf 1925351) (lf 1925351)) (lf 3473729)))) (node (node (node (node (lf 1204359) (lf 3342667) (lf 1204359) (lf 1204359)) (node (lf 990878240020267148) (lf 7822122132363240767512) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575601) (lf 123157516910646) (lf 12953575601) (lf 12953575601)) (node (lf 16443580645) (lf 936845488912203788) (lf 16443580645) (lf 16443580645))) (node (node (lf 79791760605869319544422404) (lf 3383707) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3154485291) (lf 810733698323644444) (lf 3154485291) (lf 3154485291)) (node (lf 15906414733) (lf 1130511268139532302) (lf 15906414733) (lf 15906414733)) (node (lf 132507192090799) (lf 108862791794726) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11745353871) (lf 116559171977256) (lf 11745353871) (lf 11745353871)) (node (lf 132503030849681) (lf 7822230222052832739358) (lf 132503030849681) (lf 132503030849681)) (node (lf 1761367) (lf 1130512369261789222) (lf 1761367) (lf 1761367)) (node (lf 2023669) (lf 8560172045895129923620) (lf 2023669) (lf 2023669))) (node (node (lf 1237015) (lf 15033720928) (lf 1237015) (lf 1237015)) (node (lf 1482905) (lf 100067101294636) (lf 1482905) (lf 1482905)) (node (lf 6241820701) (lf 792711608869699592) (lf 6241820701) (lf 6241820701)) (lf 3473693))) (node (node (node (lf 2483200005) (lf 3318163) (lf 2483200005) (lf 2483200005)) (node (lf 1335331) (lf 6641602569237720039448) (lf 1335331) (lf 1335331)) (node (lf 97926681115941660810297348) (lf 963886874261880904) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927719) (lf 82473304375316) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476787339) (lf 702645109250031640) (lf 11476787339) (lf 11476787339)) (node (lf 11068316684945203691532) (lf 7084360458003596869660) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 130856783495310) (lf 140754333892628) (lf 130856783495310) (lf 130856783495310)) (node (lf 141303419363561) (lf 2097328) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 114908697043081) (lf 1008901984982138926) (lf 114908697043081) (lf 114908697043081)) (node (lf 12148170899) (lf 1008893184392626206) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571270) (lf 138005085290612) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 208914994790460) (lf 972885283463430212) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 100615985504407) (lf 83572547584016) (lf 100615985504407) (lf 100615985504407)) (node (lf 1564827) (lf 123156845821996) (lf 1564827) (lf 1564827)) (node (lf 14967038111) (lf 118756383326216) (lf 14967038111) (lf 14967038111)) (lf 3260711))) (node (node (node (lf 1543577607) (lf 3260777) (lf 1543577607) (lf 1543577607)) (node (lf 125905692565637) (lf 8264961083723387158552) (lf 125905692565637) (lf 125905692565637)) (node (lf 15503777927) (lf 131955757547606) (lf 15503777927) (lf 15503777927)) (node (lf 13282160193960349040712) (lf 7305793440084505690132) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9731940485) (lf 711654507528044572) (lf 9731940485) (lf 9731940485)) (node (lf 8707655931444491223180) (lf 1080949679992668188) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16174948497) (lf 2056368) (lf 16174948497) (lf 16174948497)) (node (lf 8892402629997261095088) (lf 130855843250256) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1220629) (lf 954863182198366262) (lf 1220629) (lf 1220629)) (node (lf 12148170901) (lf 98960878764072) (lf 12148170901) (lf 12148170901)) (node (lf 12691792317210438565912) (lf 972886381565771846) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3293443) (lf 1153049061915164752) (lf 3293443) (lf 3293443))) (node (node (lf 1253401) (lf 6715398548333900709904) (lf 1253401) (lf 1253401)) (node (lf 499765) (lf 8855401021365870575662) (lf 499765) (lf 499765)) (node (lf 1153045214430691536) (lf 7305793433487435923464) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3359031))) (node (node (node (lf 13355835527) (lf 3277173) (lf 13355835527) (lf 13355835527)) (node (lf 88859811120682653817520134) (lf 8265105198911463276568) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933166948361) (lf 1130517864806744072) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584194605) (lf 8560027923010472411158) (lf 7584194605) (lf 7584194605))) (node (node (lf 9961448981879765196806) (lf 864777994370547742) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 97318524477583) (lf 1080950779504033822) (lf 97318524477583) (lf 97318524477583)) (node (lf 102762974726248130400632900) (lf 16846323828) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443662549) (lf 135255903092846) (lf 16443662549) (lf 16443662549))) (node (node (lf 117110136283283) (lf 589859) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282388647) (lf 14227767336) (lf 12282388647) (lf 12282388647)) (node (lf 12765570287955020955674) (lf 1130533264412213352) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3244301)) (node (node (lf 119307280490633) (lf 954842291477479440) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228309023) (lf 8265105214304626065460) (lf 4228309023) (lf 4228309023)) (node (lf 1990891) (lf 90169349013516) (lf 1990891) (lf 1990891)) (lf 3178821))))) (node (node (node (node (node (lf 548871) (lf 3211591) (lf 548871) (lf 548871)) (node (lf 253979) (lf 116557896908816) (lf 253979) (lf 253979)) (node (lf 12819292335) (lf 8855301946572114755638) (lf 12819292335) (lf 12819292335)) (node (lf 7315726437) (lf 114358605185036) (lf 7315726437) (lf 7315726437))) (node (node (lf 1122313) (lf 3277175) (lf 1122313) (lf 1122313)) (node (lf 1035927981061849222) (lf 131951596797976) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57730333745161) (lf 1130534357481406472) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726061) (lf 107763145932836) (lf 15906726061) (lf 15906726061))) (node (node (lf 96216999387271) (lf 963857187447791646) (lf 96216999387271) (lf 96216999387271)) (node (lf 7010555477762724118670) (lf 7822194193255813709854) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 121510599237829) (lf 2097307) (lf 121510599237829) (lf 121510599237829)) (node (lf 1103514964915290292) (lf 792724804888477732) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117110136316053) (lf 963886874261880899) (lf 117110136316053) (lf 117110136316053)) (node (lf 16577388711) (lf 783720897994670124) (lf 16577388711) (lf 16577388711)) (node (lf 1827027) (lf 1130534364192292972) (lf 1827027) (lf 1827027)) (lf 3457297))) (node (node (node (lf 1597579) (lf 3539285) (lf 1597579) (lf 1597579)) (node (lf 10551816850382935736334) (lf 6715326495137909162008) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1153027620231151792) (lf 1080969471201968192) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16443547845) (lf 108861181181966) (lf 16443547845) (lf 16443547845))) (node (node (lf 684626317392527492) (lf 89619861667856) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11611234443) (lf 10469310492) (lf 11611234443) (lf 11611234443)) (node (lf 129757137731724) (lf 1130485979774369812) (lf 129757137731724) (lf 129757137731724)) (node (lf 16040911023) (lf 135251071254566) (lf 16040911023) (lf 16040911023))) (node (node (lf 44531361898505) (lf 810742494416699427) (lf 44531361898505) (lf 44531361898505)) (node (lf 864788446912544912) (lf 7896026205547059920926) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 65426780905495) (lf 1130533259983028262) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248985305) (lf 8560262117887677497380) (lf 17248985305) (lf 17248985305))) (node (node (lf 47830836387863) (lf 5756068777307456864272) (lf 47830836387863) (lf 47830836387863)) (node (lf 516139) (lf 954857684640268332) (lf 516139) (lf 516139)) (node (lf 1810645) (lf 7674512142180183867400) (lf 1810645) (lf 1810645)) (lf 3440927))) (node (node (node (lf 11074084997) (lf 3490145) (lf 11074084997) (lf 11074084997)) (node (lf 1351843) (lf 8855211858086892765208) (lf 1351843) (lf 1351843)) (node (lf 125908377182341) (lf 1080981565829988424) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638257831) (lf 118757188632596) (lf 15638257831) (lf 15638257831))) (node (node (lf 15944059559941) (lf 810731500307120152) (lf 15944059559941) (lf 15944059559941)) (node (lf 130303739125925) (lf 8264961085922410414108) (lf 130303739125925) (lf 130303739125925)) (node (lf 62128917192721) (lf 1130511268676403222) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507191877809) (lf 134153572876356) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7674638247921714299016) (lf 98966985834548) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 8929043885775664726162) (lf 116558836432926) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798001593970114710) (lf 1130517868833275972) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248952513) (lf 140753327489132) (lf 17248952513) (lf 17248952513))) (node (node (lf 100615985488019) (lf 7822122127965194256400) (lf 100615985488019) (lf 100615985488019)) (node (lf 1400987) (lf 100067235512366) (lf 1400987) (lf 1400987)) (node (lf 12986944728738600517712) (lf 17180983304) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3375405))) (node (node (node (lf 4764852231) (lf 3244397) (lf 4764852231) (lf 4764852231)) (node (lf 8412526040113556504708) (lf 8265006119719660945432) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 40136939708425) (lf 1130484879457419272) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175145189) (lf 90170020102166) (lf 16175145189) (lf 16175145189))) (node (node (lf 10537246853) (lf 864780749122306076) (lf 10537246853) (lf 10537246853)) (node (lf 25841409253391) (lf 116558702215196) (lf 25841409253391) (lf 25841409253391)) (node (lf 16309199059) (lf 16845946950) (lf 16309199059) (lf 16309199059)) (node (lf 7986896947) (lf 129756868477016) (lf 7986896947) (lf 7986896947))) (node (node (lf 29139004497941) (lf 954868679756505152) (lf 29139004497941) (lf 29139004497941)) (node (lf 16443154581) (lf 1008906378532012072) (lf 16443154581) (lf 16443154581)) (node (lf 15101272279) (lf 1130522267685158992) (lf 15101272279) (lf 15101272279)) (lf 3482023)) (node (node (lf 1261021641035644936) (lf 8264952072126085890064) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12953559213) (lf 100067638165556) (lf 12953559213) (lf 12953559213)) (node (lf 942147) (lf 7674737322161552801800) (lf 942147) (lf 942147)) (lf 3440955)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1269899) (lf 5829873772398985314328) (lf 1269899) (lf 1269899)) (node (lf 1581121) (lf 1008906378532159542) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 134149814779916) (lf 7852630117) (lf 7852630117))) (node (node (lf 13745036271621) (lf 3375485) (lf 13745036271621) (lf 13745036271621)) (node (lf 57727112241161) (lf 6641539521041959993372) (lf 57727112241161) (lf 57727112241161)) (node (lf 14832771269) (lf 10403020812) (lf 14832771269) (lf 14832771269)) (node (lf 15906676909) (lf 127554355527716) (lf 15906676909) (lf 15906676909))) (node (node (lf 11745239183) (lf 94568939094056) (lf 11745239183) (lf 11745239183)) (node (lf 8781505959783715618958) (lf 783713201413275678) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 134704470204565) (lf 138000521789476) (lf 134704470204565) (lf 134704470204565)) (node (lf 1684411689229533238) (lf 1153012775078117412) (lf 1684411689229533238) (lf 1684411689229533238))) (node (node (lf 117110136283269) (lf 14228414548) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282405017) (lf 7084360466799689891884) (lf 12282405017) (lf 12282405017)) (node (lf 1728667) (lf 1130538762373087342) (lf 1728667) (lf 1728667)) (lf 3162391))) (node (node (node (lf 872488965) (lf 3211609) (lf 872488965) (lf 872488965)) (node (lf 105014031999119) (lf 8264852997332330070040) (lf 105014031999119) (lf 105014031999119)) (node (lf 680003) (lf 8855392024062220468288) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 17181032462) (lf 1892455) (lf 1892455))) (node (node (lf 83572548509830) (lf 963859940119330832) (lf 83572548509830) (lf 83572548509830)) (node (lf 8633859947400709554314) (lf 7895981168451274506268) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027382927) (lf 138000521658388) (lf 14027382927) (lf 14027382927)) (node (lf 62129856946257) (lf 13960085584) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1225023080250851336) (lf 94568939323436) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1080969475564880016) (lf 864777994706092062) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 122610110881991) (lf 140754334040102) (lf 122610110881991) (lf 122610110881991)) (node (lf 17248887001) (lf 1098975077242667046) (lf 17248887001) (lf 17248887001))) (node (node (lf 47832446984199) (lf 6641512492847125954576) (lf 47832446984199) (lf 47832446984199)) (node (lf 1564861) (lf 7896161321232462676012) (lf 1564861) (lf 1564861)) (node (lf 6510338135) (lf 82472499068936) (lf 6510338135) (lf 6510338135)) (lf 3178789))) (node (node (node (lf 13221601413) (lf 3195235) (lf 13221601413) (lf 13221601413)) (node (lf 1351717) (lf 7084360455804573614104) (lf 1351717) (lf 1351717)) (node (lf 12027736550504451858498) (lf 8265105231896812109908) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16577781959) (lf 17181081620) (lf 16577781959) (lf 16577781959))) (node (node (lf 95117487743115) (lf 954852741401444376) (lf 95117487743115) (lf 95117487743115)) (node (lf 103915728511117) (lf 7896071240443822080028) (lf 103915728511117) (lf 103915728511117)) (node (lf 1974481) (lf 140754333909014) (lf 1974481) (lf 1974481)) (node (lf 132507057660081) (lf 118760544075846) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1543675923) (lf 1008905283517022260) (lf 1543675923) (lf 1543675923)) (node (lf 64324987412501) (lf 123155906297886) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332287348809) (lf 1130531062973005892) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162371) (lf 7969930296323065118788) (lf 3162371) (lf 3162371))) (node (node (lf 118208171532423) (lf 79169669365776) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548349) (lf 963865983540854830) (lf 1548349) (lf 1548349)) (node (lf 1585320401323098192) (lf 7969741112153366380552) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3457327))) (node (node (node (lf 79187223900077411688054791) (lf 3244399) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 56628003282983) (lf 963853888912949272) (lf 56628003282983) (lf 56628003282983)) (node (lf 57730333745223) (lf 738675560167014408) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315742763) (lf 114359276273686) (lf 7315742763) (lf 7315742763))) (node (node (lf 1171471) (lf 10940022812) (lf 1171471) (lf 1171471)) (node (lf 11142328850567594852390) (lf 8855446047466539712540) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16309182611) (lf 16846094424) (lf 16309182611) (lf 16309182611)) (node (lf 2007157) (lf 17181638744) (lf 2007157) (lf 2007157))) (node (node (lf 46732801187861) (lf 12886237248) (lf 46732801187861) (lf 46732801187861)) (node (lf 30239992635415) (lf 116553870278696) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564368537) (lf 1044953871208480856) (lf 14564368537) (lf 14564368537)) (lf 3522823)) (node (node (lf 1261056275853246472) (lf 8264961079325340647440) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 12684992669) (lf 105565196386356) (lf 12684992669) (lf 12684992669)) (node (lf 1990885) (lf 1153035862943596552) (lf 1990885) (lf 1990885)) (lf 3375425)))) (node (node (node (node (lf 1335429) (lf 3162443) (lf 1335429) (lf 1335429)) (node (lf 85837127663780156267462668) (lf 6715317487938654404632) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 175926223028284) (lf 116560447045686) (lf 175926223028284) (lf 175926223028284)) (node (lf 7852564517) (lf 7969732107153134878732) (lf 7852564517) (lf 7852564517))) (node (node (lf 40134926082057) (lf 3473789) (lf 40134926082057) (lf 40134926082057)) (node (lf 1333122667058085896) (lf 8264852999531353325596) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 15906513037) (lf 1130531059214909452) (lf 15906513037) (lf 15906513037)) (node (lf 1648379043718709350) (lf 17181212708) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 96217938911367) (lf 105564055535656) (lf 96217938911367) (lf 96217938911367)) (node (lf 132503030849709) (lf 8855220868584682405918) (lf 132503030849709) (lf 132503030849709)) (node (lf 9002984002601856041108) (lf 96768163627035) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577781975) (lf 140749300858916) (lf 16577781975) (lf 16577781975))) (node (node (lf 7822230218758660702340) (lf 14362632278) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1499289) (lf 98967589650476) (lf 1499289) (lf 1499289)) (node (lf 794717) (lf 792710509358055432) (lf 794717) (lf 794717)) (lf 3375389))) (node (node (node (lf 1409392645) (lf 3440987) (lf 1409392645) (lf 1409392645)) (node (lf 999903581552459926) (lf 83567715876888) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1613893) (lf 117660629778496) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 8560027918612425900046) (lf 7047274535) (lf 7047274535))) (node (node (lf 5033271307) (lf 10939924496) (lf 5033271307) (lf 5033271307)) (node (lf 59926403964941) (lf 7895990175650529263644) (lf 59926403964941) (lf 59926403964941)) (node (lf 122059750949006) (lf 1130534358286712852) (lf 122059750949006) (lf 122059750949006)) (node (lf 1657386792662138960) (lf 15973351534) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 114908697059465) (lf 11543085091) (lf 114908697059465) (lf 114908697059465)) (node (lf 7717953587) (lf 8855301933377975222302) (lf 7717953587) (lf 7717953587)) (node (lf 135804116164807) (lf 138003206242392) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153056760913527000) (lf 1153049059096592422) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 100615582834835) (lf 7822104113566684741648) (lf 100615582834835) (lf 100615582834835)) (node (lf 2056381) (lf 8265105209906579554348) (lf 2056381) (lf 2056381)) (node (lf 1843423) (lf 107761266884616) (lf 1843423) (lf 1843423)) (lf 3309861))) (node (node (node (lf 7231862348606289805445) (lf 3178857) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88255274414891845003001860) (lf 98966247473176) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027736550504384708614) (lf 123159530176596) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1908841) (lf 9002758786880050085908) (lf 1908841) (lf 1908841))) (node (node (lf 11610988683) (lf 10200834072) (lf 11610988683) (lf 11610988683)) (node (lf 130303739076749) (lf 954848888547246108) (lf 130303739076749) (lf 130303739076749)) (node (lf 16174948497) (lf 16845684774) (lf 16174948497) (lf 16174948497)) (node (lf 141303419117745) (lf 118761215164496) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12013723795) (lf 12080144436) (lf 12013723795) (lf 12013723795)) (node (lf 11363716799950764785684) (lf 11543085096) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 53332287332377) (lf 1130538759554515012) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227907) (lf 1153049061109858372) (lf 3227907) (lf 3227907))) (node (node (lf 7896026205551489900690) (lf 7084324422609508073488) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 532541) (lf 8265096203806836424750) (lf 532541) (lf 532541)) (node (lf 1153045214564942040) (lf 936845488643768328) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3391797))) (node (node (node (lf 13355786375) (lf 3178869) (lf 13355786375) (lf 13355786375)) (node (lf 56628003266567) (lf 8265096191712208519192) (lf 56628003266567) (lf 56628003266567)) (node (lf 57729796874309) (lf 138000521560072) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941613) (lf 17181098006) (lf 1941613) (lf 1941613))) (node (node (lf 25840603750407) (lf 774708756708950046) (lf 25840603750407) (lf 25840603750407)) (node (lf 97318524510375) (lf 86866250760222) (lf 97318524510375) (lf 97318524510375)) (node (lf 48933972254741) (lf 16846274670) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852564533) (lf 17181769832) (lf 7852564533) (lf 7852564533))) (node (node (lf 117108257235091) (lf 116553870278723) (lf 117108257235091) (lf 117108257235091)) (node (lf 11437260579116744491030) (lf 589864) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 761883) (lf 1130537661385048152) (lf 761883) (lf 761883)) (lf 3326217)) (node (node (lf 119307280507017) (lf 8265006115321614434320) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362592303) (lf 12080185396) (lf 4362592303) (lf 4362592303)) (node (lf 1990887) (lf 792711609138135052) (lf 1990887) (lf 1990887)) (lf 3506497)))) (node (node (node (node (lf 1335431) (lf 3178833) (lf 1335431) (lf 1335431)) (node (lf 990895282651873428) (lf 7895909108658213191704) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 141300197744817) (lf 131953610063926) (lf 141300197744817) (lf 141300197744817)) (node (lf 15638241477) (lf 82472901722126) (lf 15638241477) (lf 15638241477))) (node (node (lf 79791760605869320014209030) (lf 116559171977283) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3154468875) (lf 864776894657396764) (lf 3154468875) (lf 3154468875)) (node (lf 15906611341) (lf 1130522263255973902) (lf 15906611341) (lf 15906611341)) (node (lf 16175194343) (lf 114360350015526) (lf 16175194343) (lf 16175194343))) (node (node (lf 6420178585566483398790) (lf 123156241842216) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 106114751766673) (lf 7896017198347805163550) (lf 106114751766673) (lf 106114751766673)) (node (lf 48934106587159) (lf 1130517866820010022) (lf 48934106587159) (lf 48934106587159)) (node (lf 2105591) (lf 8781532974780047196196) (lf 2105591) (lf 2105591))) (node (node (lf 17044108140563) (lf 15033172035) (lf 17044108140563) (lf 17044108140563)) (node (lf 1581209) (lf 864785691287486508) (lf 1581209) (lf 1581209)) (node (lf 761885) (lf 81372987424776) (lf 761885) (lf 761885)) (lf 3490077))) (node (node (node (lf 4630683653) (lf 3375457) (lf 4630683653) (lf 4630683653)) (node (lf 303139) (lf 7084324427007554584600) (lf 303139) (lf 303139)) (node (lf 11953940565910645915652) (lf 1008922871206674504) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7986798663) (lf 90169885884436) (lf 7986798663) (lf 7986798663))) (node (node (lf 765696608578928779) (lf 89620398538776) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 11068532865973856059428) (lf 810733699665920028) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1712209) (lf 10403102742) (lf 1712209) (lf 1712209)) (node (lf 132507192074449) (lf 108864805060676) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 114910844559501) (lf 11678277678) (lf 114910844559501) (lf 114910844559501)) (node (lf 16308936883) (lf 1080950779504295966) (lf 16308936883) (lf 16308936883)) (node (lf 8191327264458147414166) (lf 138005219508342) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 208914994659388) (lf 140750643134532) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 118208171548823) (lf 5829873768000938803216) (lf 118208171548823) (lf 118208171548823)) (node (lf 2056383) (lf 131952938975276) (lf 2056383) (lf 2056383)) (node (lf 1826975) (lf 127552476479496) (lf 1826975) (lf 1826975)) (lf 3326247))) (node (node (node (lf 2617319431) (lf 3309929) (lf 2617319431) (lf 2617319431)) (node (lf 810742502000967812) (lf 100065759117336) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1035945575395639430) (lf 131956428636256) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13282160193960349040680) (lf 7674728321559367811092) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 95118293082253) (lf 89620666974236) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709976289488486540) (lf 10469572636) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 132506252353681) (lf 13153894427) (lf 132506252353681) (lf 132506252353681)) (node (lf 9445818464106941382832) (lf 134154378182736) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 15944596496403) (lf 12215148598) (lf 15944596496403) (lf 15944596496403)) (node (lf 12685058213) (lf 954862082686615592) (lf 12685058213) (lf 12685058213)) (node (lf 12691760790363645214744) (lf 1130522267014070342) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3318163)) (node (node (lf 13745439023113) (lf 8264925050528321617936) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094009373) (lf 117659421818926) (lf 4094009373) (lf 4094009373)) (node (lf 843877) (lf 7674728314962298044424) (lf 843877) (lf 843877)) (lf 3408183))) (node (node (node (lf 11208417415) (lf 3309941) (lf 11208417415) (lf 11208417415)) (node (lf 88859811120685952352403462) (lf 8855401009271242670104) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259970569) (lf 1130522262853320712) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693613) (lf 8781388851895389683734) (lf 7315693613) (lf 7315693613))) (node (node (lf 87420906365067) (lf 86866250719262) (lf 87420906365067) (lf 87420906365067)) (node (lf 131403519221927) (lf 10603528222) (lf 131403519221927) (lf 131403519221927)) (node (lf 102762089264516544363790356) (lf 16509747227) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662517) (lf 17181818990) (lf 16443662517) (lf 16443662517))) (node (node (lf 86321931657349) (lf 1335368) (lf 86321931657349) (lf 86321931657349)) (node (lf 12282388631) (lf 1008923970718318632) (lf 12282388631) (lf 12282388631)) (node (lf 1827037) (lf 1130534363923857512) (lf 1827037) (lf 1827037)) (lf 3211535)) (node (node (lf 14563877013) (lf 963849490866438160) (lf 14563877013) (lf 14563877013)) (node (lf 4228243487) (lf 117659824472116) (lf 4228243487) (lf 4228243487)) (node (lf 1925283) (lf 91268860657676) (lf 1925283) (lf 1925283)) (lf 3195205))))) (node (node (node (node (node (lf 155659) (lf 3227975) (lf 155659) (lf 155659)) (node (lf 1286299) (lf 117657408552976) (lf 1286299) (lf 1286299)) (node (lf 12819292319) (lf 105565330604086) (lf 12819292319) (lf 12819292319)) (node (lf 7852597349) (lf 118756651761676) (lf 7852597349) (lf 7852597349))) (node (node (lf 13745036271623) (lf 3449251) (lf 13745036271623) (lf 13745036271623)) (node (lf 8486322024707295297670) (lf 711654505716105244) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99135164195684672269221896) (lf 1130537656016338952) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16175177957) (lf 108862657576996) (lf 16175177957) (lf 16175177957))) (node (node (lf 9731956871) (lf 1080950779504255006) (lf 9731956871) (lf 9731956871)) (node (lf 8781505959783715651750) (lf 7895981169550786134046) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 134704738771141) (lf 2097403) (lf 134704738771141) (lf 134704738771141)) (node (lf 2023543) (lf 7231871364596804927524) (lf 2023543) (lf 2023543))) (node (node (lf 99516339626117) (lf 1008922875703066708) (lf 99516339626117) (lf 99516339626117)) (node (lf 135801968320663) (lf 7895990184446622285868) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056415) (lf 1130537662727225452) (lf 2056415) (lf 2056415)) (lf 3522833))) (node (node (node (lf 1335443) (lf 3359063) (lf 1335443) (lf 1335443)) (node (lf 10551960965571011592206) (lf 7084261376612771282968) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 565315) (lf 12885491776) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 114358739402766) (lf 16443547813) (lf 16443547813))) (node (node (lf 684626317392527492) (lf 810737552788455440) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 15772000427) (lf 6641602571436743295004) (lf 15772000427) (lf 15772000427)) (node (lf 129757137633420) (lf 10403086356) (lf 129757137633420) (lf 129757137633420)) (node (lf 1080995317913796782) (lf 17181229094) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 44531361882121) (lf 810742501865848876) (lf 44531361882121) (lf 44531361882121)) (node (lf 1080969475564880044) (lf 8264961087021922041886) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 103366625961301253300994070) (lf 1130534359494672422) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2105589) (lf 8781695104366632828964) (lf 2105589) (lf 2105589))) (node (node (lf 30238247673863) (lf 5829855753602429288464) (lf 30238247673863) (lf 30238247673863)) (node (lf 516123) (lf 1008900880974020652) (lf 516123) (lf 516123)) (node (lf 14832803997) (lf 7969660047360073564168) (lf 14832803997) (lf 14832803997)) (lf 3473695))) (node (node (node (lf 13221568645) (lf 3514795) (lf 13221568645) (lf 13221568645)) (node (lf 1368227) (lf 94568200896536) (lf 1368227) (lf 1368227)) (node (lf 1026937276495052932) (lf 14362001480) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577847527) (lf 127553281785876) (lf 16577847527) (lf 16577847527))) (node (node (lf 24740957921293) (lf 864780748853870616) (lf 24740957921293) (lf 24740957921293)) (node (lf 103915728511141) (lf 100066027552796) (lf 103915728511141) (lf 103915728511141)) (node (lf 1513271052884049936) (lf 1130522263792844822) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 132507057856721) (lf 135253084520516) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 936845489248256140) (lf 954862087988478004) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1482805) (lf 8265105202209998159902) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 972885282054144068) (lf 1777753) (lf 1777753)) (node (lf 17248821441) (lf 140753864360052) (lf 17248821441) (lf 17248821441))) (node (node (lf 118208171532435) (lf 85771570872336) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056363) (lf 7822284274044454305838) (lf 2056363) (lf 2056363)) (node (lf 1585320401457348696) (lf 7969732104954111623176) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3391789))) (node (node (node (lf 2617434119) (lf 3260781) (lf 2617434119) (lf 2617434119)) (node (lf 1368103) (lf 8855301930079440338968) (lf 1368103) (lf 1368103)) (node (lf 48933703852103) (lf 1130485978969063432) (lf 48933703852103) (lf 48933703852103)) (node (lf 131957033582820) (lf 91269531746326) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 11610988677) (lf 85766739353628) (lf 11610988677) (lf 11610988677)) (node (lf 61026049810471) (lf 8265105201110486532124) (lf 61026049810471) (lf 61026049810471)) (node (lf 14295916691) (lf 13959913552) (lf 14295916691) (lf 14295916691)) (node (lf 16577880275) (lf 130856380121176) (lf 16577880275) (lf 16577880275))) (node (node (lf 46731190542357) (lf 963875884313002048) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702322458773) (lf 105557948629032) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709622509721) (lf 1130531063778312272) (lf 123709622509721) (lf 123709622509721)) (lf 3514795)) (node (node (lf 10330573011789929414664) (lf 8855247882485865283600) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953559197) (lf 864790089333997620) (lf 12953559197) (lf 12953559197)) (node (lf 106994141370981130044981282) (lf 8560181037701221892104) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3473723)))) (node (node (node (node (lf 1106053) (lf 3424585) (lf 1106053) (lf 1106053)) (node (lf 1286173) (lf 702645107438092312) (lf 1286173) (lf 1286173)) (node (lf 175926223028284) (lf 1080963973643829302) (lf 175926223028284) (lf 175926223028284)) (node (lf 7315693637) (lf 135249326424076) (lf 7315693637) (lf 7315693637))) (node (node (lf 22541666230281) (lf 3391869) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727112224777) (lf 7084261378811794538524) (lf 57727112224777) (lf 57727112224777)) (node (lf 15906513093) (lf 738675560435449868) (lf 15906513093) (lf 15906513093)) (node (lf 1080994218402152620) (lf 130852890460196) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 96217938911371) (lf 95668450738216) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959233624260750) (lf 7822203200455068467230) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9003002018649834406084) (lf 1044925283906158628) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13798700558169410289718) (lf 891809494249029668) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 6641530511650192507012) (lf 14227767363) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1499317) (lf 7822230229749414133804) (lf 1499317) (lf 1499317)) (node (lf 1126021967398977690) (lf 140754334629998) (lf 1126021967398977690) (lf 1126021967398977690)) (lf 3277079))) (node (node (node (lf 1409359877) (lf 3277145) (lf 1409359877) (lf 1409359877)) (node (lf 122606218043535) (lf 8855148807692109463576) (lf 122606218043535) (lf 122606218043535)) (node (lf 1614019) (lf 116561118134336) (lf 1614019) (lf 1614019)) (node (lf 7449944167) (lf 792723703900438542) (lf 7449944167) (lf 7449944167))) (node (node (lf 83572548509828) (lf 1008895936393117712) (lf 83572548509828) (lf 83572548509828)) (node (lf 1417261) (lf 8855211860285916020764) (lf 1417261) (lf 1417261)) (node (lf 14966907023) (lf 1130511268542185492) (lf 14966907023) (lf 14966907023)) (node (lf 62129856913489) (lf 14496956504) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1225023080250834952) (lf 954857689941966892) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1080969475564863632) (lf 7822284265248361283614) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 122610110881943) (lf 138001864065092) (lf 122610110881943) (lf 122610110881943)) (node (lf 2105577) (lf 1107982276497424422) (lf 2105577) (lf 2105577))) (node (node (lf 84023517546404981246148614) (lf 6715299469142098378768) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1548467) (lf 8265096202707324796972) (lf 1548467) (lf 1548467)) (node (lf 6510338079) (lf 90169080578056) (lf 6510338079) (lf 6510338079)) (lf 3195173))) (node (node (node (lf 11074183301) (lf 3228003) (lf 11074183301) (lf 11074183301)) (node (lf 29140078370853) (lf 810731500642664472) (lf 29140078370853) (lf 29140078370853)) (node (lf 12027664485213765386246) (lf 8855401042256591503444) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16577781927) (lf 792723704303091732) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731940491) (lf 954846689523949592) (lf 9731940491) (lf 9731940491)) (node (lf 130304812916909) (lf 8265006121918684200988) (lf 130304812916909) (lf 130304812916909)) (node (lf 1712273) (lf 11007123492) (lf 1712273) (lf 1712273)) (node (lf 141303419314385) (lf 127556637229126) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3422724115) (lf 1080962877555081268) (lf 3422724115) (lf 3422724115)) (node (lf 64324987297813) (lf 131951999451166) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332287348761) (lf 1130533261996294212) (lf 53332287348761) (lf 53332287348761)) (node (lf 3187075) (lf 8560226106682844512324) (lf 3187075) (lf 3187075))) (node (node (lf 118209782210711) (lf 954842291477217296) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575925) (lf 1008901980485648430) (lf 4362575925) (lf 4362575925)) (node (lf 123710025179345) (lf 1153012773199069192) (lf 123710025179345) (lf 123710025179345)) (lf 3162419))) (node (node (node (lf 9597689991) (lf 3285391) (lf 9597689991) (lf 9597689991)) (node (lf 30239321546759) (lf 1008889885857742872) (lf 30239321546759) (lf 30239321546759)) (node (lf 48933166964745) (lf 1130493675550572552) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040960235) (lf 118757322850326) (lf 16040960235) (lf 16040960235))) (node (node (lf 25839664226311) (lf 10469531676) (lf 25839664226311) (lf 25839664226311)) (node (lf 11142328842320922066958) (lf 123155772080156) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8929188018558074372242) (lf 15570526312) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852679253) (lf 129757942218856) (lf 7852679253) (lf 7852679253))) (node (node (lf 83418980840614172431630340) (lf 12885450816) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65424633258023) (lf 117653516124200) (lf 65424633258023) (lf 65424633258023)) (node (lf 15101272217) (lf 1130531064315183192) (lf 15101272217) (lf 15101272217)) (lf 3178761)) (node (node (lf 84122774184073) (lf 100065222246416) (lf 84122774184073) (lf 84122774184073)) (node (lf 864795044384964764) (lf 954862082686779444) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1876163) (lf 8560262102494514708488) (lf 1876163) (lf 1876163)) (lf 3408193)))) (node (node (node (node (lf 1597573) (lf 3244363) (lf 1597573) (lf 1597573)) (node (lf 103914386137229) (lf 7084252369413516525592) (lf 103914386137229) (lf 103914386137229)) (node (lf 21475369022) (lf 8265105215404137693238) (lf 21475369022) (lf 21475369022)) (node (lf 6778560549) (lf 8560027917512914272268) (lf 6778560549) (lf 6778560549))) (node (node (lf 79791760533807327459983364) (lf 3506557) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1333122667058069512) (lf 8855148809891132719132) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 15906611397) (lf 140754333827084) (lf 15906611397) (lf 15906611397)) (node (lf 13503521126143666995246) (lf 11812519974) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10671480967) (lf 10939334696) (lf 10671480967) (lf 10671480967)) (node (lf 106114751783057) (lf 95668115193886) (lf 106114751783057) (lf 106114751783057)) (node (lf 9003002017000365523092) (lf 138000521805862) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577650871) (lf 7305793448880598712356) (lf 16577650871) (lf 16577650871))) (node (node (lf 7822230220957683957892) (lf 14362001475) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953493657) (lf 7084369473998944649260) (lf 12953493657) (lf 12953493657)) (node (lf 6510321693) (lf 78074452492296) (lf 6510321693) (lf 6510321693)) (lf 3391773))) (node (node (node (lf 2483134469) (lf 3490139) (lf 2483134469) (lf 2483134469)) (node (lf 999903581552459918) (lf 1008889885857480728) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 11953940565910847266882) (lf 123158187999296) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7986864231) (lf 1153012773601722382) (lf 7986864231) (lf 7986864231))) (node (node (lf 9597722763) (lf 9664225296) (lf 9597722763) (lf 9597722763)) (node (lf 59927477723173) (lf 8264925057125391384604) (lf 59927477723173) (lf 59927477723173)) (node (lf 130855843971214) (lf 1130537656821645332) (lf 130855843971214) (lf 130855843971214)) (node (lf 141303419363565) (lf 16376004724) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 114910844559503) (lf 11544059948) (lf 114910844559503) (lf 114910844559503)) (node (lf 92487031301390908245950482) (lf 105563719991326) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 118211661586583) (lf 138004279984232) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056435) (lf 891820490170613828) (lf 2056435) (lf 2056435))) (node (node (lf 118207768879251) (lf 7895891089861657165840) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564851) (lf 8855401020266358947884) (lf 1564851) (lf 1564851)) (node (lf 15101321375) (lf 108860778528776) (lf 15101321375) (lf 15101321375)) (lf 3162407))) (node (node (node (lf 1105927) (lf 3211625) (lf 1105927) (lf 1105927)) (node (lf 99517413499013) (lf 7084369463003828371480) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503909063) (lf 131955623329876) (lf 15503909063) (lf 15503909063)) (node (lf 57731273269289) (lf 936845489449074708) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 86321394720901) (lf 10939990040) (lf 86321394720901) (lf 86321394720901)) (node (lf 6936768500368374268044) (lf 963856087936204828) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16175079633) (lf 1441819) (lf 16175079633) (lf 16175079633)) (node (lf 9445818464107210014928) (lf 127557308317776) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14161207443) (lf 864791188510081078) (lf 14161207443) (lf 14161207443)) (node (lf 11363716799950764670996) (lf 1008901980485435432) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 48933972287513) (lf 140754334285892) (lf 48933972287513) (lf 48933972287513)) (node (lf 3260675) (lf 8560226107782356140102) (lf 3260675) (lf 3260675))) (node (node (lf 7896026202252887867526) (lf 94567664025616) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4094074925) (lf 116559910174766) (lf 4094074925) (lf 4094074925)) (node (lf 1153045214564942032) (lf 972874285662797832) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3424565))) (node (node (node (lf 10134610055) (lf 3195253) (lf 10134610055) (lf 10134610055)) (node (lf 88859811120685952419553314) (lf 8855392002071987912728) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 44535120437257) (lf 1130511267736879112) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584194667) (lf 792723704437309462) (lf 7584194667) (lf 7584194667))) (node (node (lf 9961376916589078724614) (lf 810734798842003486) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 97318524510351) (lf 963857187447570462) (lf 97318524510351) (lf 97318524510351)) (node (lf 64327403610133) (lf 16375513115) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852433461) (lf 135255768875116) (lf 7852433461) (lf 7852433461))) (node (node (lf 99516339626131) (lf 117653516124227) (lf 99516339626131) (lf 99516339626131)) (node (lf 11437512784544503578662) (lf 963886874261880872) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 778323) (lf 1130538760896692312) (lf 778323) (lf 778323)) (lf 3178765)) (node (node (lf 14563877015) (lf 8855301925681393827856) (lf 14563877015) (lf 14563877015)) (node (lf 4362592287) (lf 8265096207105371308084) (lf 4362592287) (lf 4362592287)) (node (lf 1892547) (lf 81373255860236) (lf 1892547) (lf 1892547)) (lf 3522881)))) (node (node (node (node (lf 1597575) (lf 3211601) (lf 1597575) (lf 1597575)) (node (lf 990895282651873420) (lf 8264843990133075312664) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953559217) (lf 954868679756546112) (lf 12953559217) (lf 12953559217)) (node (lf 15638241445) (lf 90169483231246) (lf 15638241445) (lf 15638241445))) (node (node (lf 79791760605869320014209028) (lf 734170311808974864) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 7181033515) (lf 954848888546983964) (lf 7181033515) (lf 7181033515)) (node (lf 129757137731780) (lf 1130533258372415502) (lf 129757137731780) (lf 129757137731780)) (node (lf 132507192058031) (lf 118758396592166) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1187857) (lf 131952334995496) (lf 1187857) (lf 1187857)) (node (lf 132504104607917) (lf 8264952079822667284510) (lf 132504104607917) (lf 132504104607917)) (node (lf 65426915254343) (lf 1130522264866586662) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577798361) (lf 9076680879959936892964) (lf 16577798361) (lf 16577798361))) (node (node (lf 30238247673875) (lf 16107462768) (lf 30238247673875) (lf 30238247673875)) (node (lf 105565331554456) (lf 7896071249239915102252) (lf 105565331554456) (lf 105565331554456)) (node (lf 15101305045) (lf 792714907404632072) (lf 15101305045) (lf 15101305045)) (lf 3522845))) (node (node (node (lf 4630814725) (lf 3408225) (lf 4630814725) (lf 4630814725)) (node (lf 319523) (lf 774702703623634968) (lf 319523) (lf 319523)) (node (lf 15369674949) (lf 1080980466318344264) (lf 15369674949) (lf 15369674949)) (node (lf 6912794663) (lf 11812372500) (lf 6912794663) (lf 6912794663))) (node (node (lf 1155085) (lf 774708756306296856) (lf 1155085) (lf 1155085)) (node (lf 11068532865973856059404) (lf 8264952078723155656732) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 62128917192777) (lf 16845553686) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192074417) (lf 114362363281476) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 114910844559497) (lf 11677491246) (lf 114910844559497) (lf 114910844559497)) (node (lf 12282388627) (lf 10603790366) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061571222) (lf 17181925552) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 208914457788476) (lf 972886382975057990) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 100615582834823) (lf 6641530507245635469328) (lf 100615582834823) (lf 100615582834823)) (node (lf 1466539) (lf 8264952088618760306734) (lf 1466539) (lf 1466539)) (node (lf 1843297) (lf 129751499767816) (lf 1843297) (lf 1843297)) (lf 3457321))) (node (node (node (lf 4764803079) (lf 3342697) (lf 4764803079) (lf 4764803079)) (node (lf 1026919682631049378) (lf 864774696171208728) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 44535120453701) (lf 16845766683) (lf 44535120453701) (lf 44535120453701)) (node (lf 108807456308923179341512744) (lf 7674737328758622568468) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10537279629) (lf 810737553593761820) (lf 10537279629) (lf 10537279629)) (node (lf 8707709974640019669132) (lf 7896161312436369653788) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728595) (lf 13154607172) (lf 1728595) (lf 1728595)) (node (lf 9445818463007429755056) (lf 135253889826896) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 29139004465171) (lf 12214362166) (lf 29139004465171) (lf 29139004465171)) (node (lf 12685058197) (lf 1008905279020367912) (lf 12685058197) (lf 12685058197)) (node (lf 12691792317210304249880) (lf 1044943975603830854) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3326211)) (node (node (lf 48929945346069) (lf 95667175669776) (lf 48929945346069) (lf 48929945346069)) (node (lf 499757) (lf 123156980039726) (lf 499757) (lf 499757)) (node (lf 942183) (lf 7969876220142187741192) (lf 942183) (lf 942183)) (lf 3424567))) (node (node (node (lf 13355901063) (lf 3342709) (lf 13355901063) (lf 13355901063)) (node (lf 819750800901554310) (lf 117657945423896) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57730333810761) (lf 1044920334828765192) (lf 57730333810761) (lf 57730333810761)) (node (lf 13429734148749317144620) (lf 792724803948953622) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 96216999387275) (lf 86866250981406) (lf 96216999387275) (lf 96216999387275)) (node (lf 105015240155279) (lf 6641602572536254922782) (lf 105015240155279) (lf 105015240155279)) (node (lf 102762974726248130400632852) (lf 16510050422) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443547861) (lf 135256305746036) (lf 16443547861) (lf 16443547861))) (node (node (lf 99516339658901) (lf 589891) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819292327) (lf 14362001448) (lf 12819292327) (lf 12819292327)) (node (lf 1810643) (lf 1130537662458789992) (lf 1810643) (lf 1810643)) (lf 3244303)) (node (node (lf 14563877001) (lf 1008885487811231760) (lf 14563877001) (lf 14563877001)) (node (lf 12953575607) (lf 123157382692916) (lf 12953575607) (lf 12953575607)) (node (lf 1990819) (lf 11812306956) (lf 1990819) (lf 1990819)) (lf 3260741))))))
set_option maxRecDepth 524288 in
private def p29041 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa123aec75d1001027e4029034813b426c04b4001813a000404f50a3870a0a127f0c427006610ea388c1f11fc1111e21784468e1b1e5c3d145df8e22177c38650a180664052223c051088d427e11f863f04f542763228fdaa1371dd484cc7eb101a40d284bc4290c7a147c229509585fa3f3a849c1ff01594246370870ea11f003c00f86250a0e111a166c2cd05860f2a846cfb310091d3e3a787fa8a5f17ec353452b8a5e14ac2c7508b8cc242268038854a02b109c30984f30875150e21890148a8315042c28542a10f158c842c4e30a7d420e27a843aa103189428390169eeb10bc7ba507786e641da83fc63d0a4a114a83ed05b00be41ee42e809b0ee720ec3b941f583ea01c405550798c9a01d422e5077847e41c23bfc8830efd41d6009800f03a141ce00781d2a0e318d4033827aa0df1eec3c7c86f0f1d41b62698ffa9f6302047d8506b8302169c289506989a22e362da85d683b30f541ef8b8c83ab076400d81d4a0cf3c0474a834f1c9941966ce8dc1069e36ba831c24500960972830c3f70b5e3fd282fc151031d3dee01080d31ef5417615f8895912a1f2643987c8a0b718cc330505985360bc282bc62904c94156281858ea0a702dc075423787660eb42db8236a0a30444014504f8bd217ac353504d84123fdc11a485f8fd6217a825c6211f49094e11e80370572094a824c1510329411e05b811ca08b16e42c74f8f84123e3c2c7504382f2410a74dc4011d35176e2be84b2846b16f411a45d98bb615f42ec47df910e1f7a821c5a7082d3eee2048fba843f081c10f504188021a9a81fc5b70ba540f627286eaa077215c43bc88b10ed408612482a50051200e02f90208e9f1d3c4018450a07300743005037824e3b7281ac63f08a310a4228430186021a9a819c42900d6114a818c7b310f721bc43d502f848e192c300502d8f6e1dba815c1570a5613ba814c5b50969409e32580730505409628090168f5f02643d7888b0ee1408e3db8854a04310a42288099203f200c444876ea03b0a8c182501b89f640664498823910e208a80bc42f202b011c22346e78c021cdc373858ea02700343d688890e9940461fa8410a01f20fc2e3500d87a6104a805c3d50e7510e62138438a01310a422650079112200a802ce831d620a2c74b50038b061282800c23d04a53ffe04084b49ffb109c304847508713fee2da85d29ff3182423c86609fef05440c84f77880e3dda7facfed0b8d3fce10283fb034608a2417c3f5105d3fc61ea85950b5a3fbe2e48fed882a3fae42288470fe93f7e10482349d370a8c188830a9c4b1d8c3d241998406171c27b82108327064c0098198815f0914022862706c6098a056c0af001e02b23a9c07101591d4600687530ea11e4e420827f910e1e4a043c05b00ba017c02c80871c4a39ac7558e9b00ae0bec123838304fd39b630582529c3b091c1414087824e016c02c80871cda12b470e4fdb848e3faa043c12700ba016402b80871d5a389c74e82fb0117091c3288282810f0224043808b00ba01647ef8fda9fd70e0c1424fdf8ca2091c218805708ba3f7c1424fcf848e19141414005800a00047e74fe98b4a12927f3c4310c8611727f2c051032920be1ea84148eb31d64417855c9fc70abc1954fe182a2075a7efc1c314693f76123827e9fb712b47104fd9885e111a7ebc42f048a014c0144fd589c6163a7e9c5a50b1d21f67e9866090d32224434475d8eba21f27e9c78b10ad3f46369832c8f17222c3d7476189ea29aa17cc7610f1502f610680bc85eb0be417a83ca9f9f18243308fa708753f0e437882e8f57168426584a08ed31eac2e4876910911e867e187a09f9b20f42e44fcb8c9e0a12143c247050d05560aa81d09f9305440e84fc782360c2a7e2c3ed04393f0e44d883c9f8306240bc80289f7f05d40c18028843b169c10e4fbd905217227ddc5bd0412046c11b4fad840e3eb27dcc2470ca20a1a7dbc3e708491dee441877a9f6b0e7451c478990de1e22432c88310c91f663b487d89f67222c3fe4fb18ca20a12413c89b104d3ebe3cb883e8f8f22443e34829911e20fa3b1c76310513eb62d483e7043d3eae1f28f969f531ff4445882c9ec716a47b14fa78ffa222c42b4fa58cde1a3a7d1c7d7110e224a7d0c767112d3e7e05f86751f2d3e760478db290e3063422085188ecb1d944384f8587ba3e127cdc0e5043d3e66124824b07953e5e15182dc9f2b0fcc1bc4f938fde1e5e44887969f233df420847c18e9e1f041504f8f82ae08d23eac8910fa93e36219858e9f17039c12b82de9f13056c37685129f0f19ec15f4f858b3a19ec39f433986723e0e15183e907953e06101859d04213dfe0ad81e89efb223c3f74f7b843e086c1f5819486f30ccc1bc4f798b3a1cf27bbc209037608d27bac625088d3dce3d687b791121eda7b8c0f11c451fde3b487f690971d3c42585e68f9b21cc3e647cb91361f2a7b7c15100513db610482369ed7138c289488f9122223a7b4c20507ee10541158f678fda3d9644d87a08f53211c3d44f63840e03a41f6821e8f3b0fd43c0c3d30406105406387f504261d9e3b3879c8257080c0638213025610663cb88910f01087610381810439105e103821c874310641d084169ec3080c2cb83d30421173610285af07ee08a22e5c5cd0ae6172a7afc3f3082d3d7633983c50b1d) (ReplayFast.packedGroup 6 0x3a2c7438e851d2244342798c3a8e9f18cc3a74e3d83f2441478c8e89216a222c44384b71e2e38f40a38f1b85fa409a78cd105110e01d443981f91c7b399474580611d1a38f47428dfb1d021fe40a68035084e02c411f90fc9117222c03a8fe71e363c6423a8f24a20b441470f51099d1242d48838887096e21140a39110a20b07fc8824e159bf2148470a5105a21207e488251158b6e08ca882ce89216a441444391110142051c25b911511363a0288ace87085240d4402911380c608fc71e8dfb1cca053401a80b10ea139b67368146a22327f4887ce87221b3a2c2908e64a2171884252450d8a1a3dd2884c04700ea11742f48fd90ada01d487d845d0bd212e42c280471fb2169429c85130e4e3a52883c0751fcd441602390ff0c3a3f642b6910500ea41fc7445105a20a011c0a380a8a20b43fc7f391038c3a440642284b6a1ff3a240ff90c49c6716f411945dd8bba10e2718ce3308be38c287ec74d0ff542d670f81231bf53c5e4fe90f1216640a428889ff13f6152474548878ea6004c03881f3110d1ee63dc827c9c2f42d479184751e2d384e70b84751c253c6e23f84731e3543ee324845c9c6b38d42348e32a1bf38d423a8e309e0f3c2c23a8f06a18b3a3423f8e8aa16b11a422f8f1a9ebb3d7481a50b38b0a12d281dd03b0df1420e74684691d0d41fe74584671d0d41f636183269f37032c0144f878b6e3db2790c5a30435220e4418f2108d23c927aec80d0f7a09e2736c4b711370bf4448c64b1c39222e4458f2108be3c62445c47308ce3c5a444c7890019221e0e981d7110b101c2de8f6c90db21b434b488388fe119c79148738ca21172438c1df216506662cb819890df11c483e412b87ba04aa429c7391eb921461ef8f86909f010486f484780de42d2422c641218920ee214907e90731b0c1804837847a39b241ac5a510e108461018210844b0814112422b840a08aa419c5a91f35095611e82548427080c10942158406085221bc427086d10f6213843c845308141144227840a089a13ec23f04f9114e214845284f308fc13c4277847e09da22ac42908a91fe623c90828eaf1fe43ab479f8ff21e7a3c3c7f90f0d1fa642387e88fd7211c422475f8fd61d7a3e8c83b0fa11d6e41d875a901720ec405481190e620423dfc8730f7d1e164398784901f221c40747d7910e1f5a3f3c8910fcd1db6448876c902b226c40a406d913601b23edc89b0fb51dae437876a906321bc44247e591061f92150c8830541208644188208ef3222c3bc47e391121f8a19bc889066d1d36444874c8bcf214c2f3481b90a2179a40cc84f0bcd15ee41c857a902f20d42bd4815906215ea3f4c8370af51f9e419857a8917206c24547e5902e122a3f1c81509151f4640c848a87571fa41d547cf8fca0eaa3e1c7e707551db63f183aa866f1f3c19b476b8fa20cda150c7c3054101b63b5806c8eaf1db4036400d8eae00323aac75500191d363a6800c8eb71d6c006475f8ebe00323fec2070ff9429e03290a6a14b168c81f5079886241e282bc46f214940f61229056a04f091c813502b8e6e40f2129c61104a510ce219902aa06b01ac81a4fdb80fa3f6a0acc20b02b11bae39b86ea855b09241564281848e0a0210cc2070431086e103821a8443081c1104265848a0992131c24504c5097e122825e84c3091413046738e7219ca22ec43108b90d16125834489df10cc277425d848a0972119c209046508e61048238846308241184f7987c23de21c3c07d070d427603e909c9f9f01e47e74fb981023ee2226c6330852422c22650f9836600a286fc13901493f2e23c90de8ea701c40f980aa85c307cc3a9427b8c6a08fc7e5827a850701cc12382fb05050b6e16d83b105c142d609980a4a0e31aac32d506f80ce08fc85a906f20e143de0999092a10700f484150f5831e008407550f3821a051a878c57d09690ce62028338a1df011c05550ed80e6217a3dec7eb0f7943ae0fd804321b943a61bd83caa1cf04741929047065a02ec36582dea1cb16e425a50e3a046197a870c04703e9437e01e8ff91f4e420a86ec07301553f2e8118660870f091c1c38fcaa1b7422432f50d98ea220121c2c247070a193c14050cf8b7a12ca142c247050a0a0c1bd82f49ef716a47bd485f848e217a841c4270c12420a865c05d0cc2432c86750d79f26103a851c4292145415628590548877109c21d50d5847e09ea869c1210131434631984509f63091c7d850cf805e078c04d50cd822600a2851c52108a53ec61c18fb090bf193c85147758eea217c32f50cb90be1dd285ac14d03be06ba29cc1f9216914d629c8534a19312bc2c750c78b4a144a862c6bf0ccd218e4458862a187425425b50c18c2613e437c486d910621b285fc1fb216942f630e84478a12111a3f0c89b0fc20eaa85dc3e906d1427e22780968bbb1774228444f8eea1fac4068429089d42660359099213d42e61238fb08a3307bc05545158a2a15fc28c5099a1321ef285bc3e505ad42d602180aa8ffb169c10d409f8ffa222c035809ea16700f427a814d087606bc3fd878d91121e32858c2e30d2d42be1af835b0795426e02f909b013520b63fe84f5111620b42af50ad8cd219fa11ac235208d42ae0a681ae9f9f0bec7e750a98932163a29ac5350b1d429e31c8450a14b017c84b484d911621342f34801848e)) (q (ReplayFast.packedGroup 6 0x1f7c3d251658c960a028afc5b509a2174a412c3ed22bd1f66273815886af20943ec8356a2c71e7c412516189ba17628afc5a3226945763118262a2b719d439f46b58eca1ad28a0c3e5062245028acc4e30a79455e26a814a971b134c5c651558b66159c2ea51538a8e41b28a8c5671ff5453e44b87eb0b89453634580e105b9225633d8f85112a0af28a5c16504213e8e7d18354a293062c20b5147904613ea8a2c5b30aca17528a1c31722831004212513f85661db289ec3330fc108560b68214a27715ac2cf85d4a273191414051378f22079289ac0dd043d1e463cb8790a267013c12e4fc38c3e097a70ec25f04ba17a40078e1c8fff0174237863f0136407c229455f89ea157c7e1803d0ffe42327b7c0771edd44c631f8278850f01e414347718c1600c43b8876f0f161edc41b82551cda0f5c14d87c28003026c04380008f8718d402e8e6d21aa0ccc1fc82f10f9a1f0a07cc4f901f144be08f8802912301e4448512d8c6a1982895c34704a91af635e8666a253187433351278c52447a88cc04f223144962dd8f6ca10718a4029908286cf013c313836704c517ae2f582ad0795434e016805921a5448e0a88361032944861b18262a23f014c7ec511d805a18bc09386af0eeb1dd404c44a98952163a296c48d0a5314b4294858e8f671ecc12a511b85d239b2445c62f1115422e029908a8a1b014428651198c3e445e1b082628c2f185c21c51138c86199a3d9c7b302dd4446403876ea05b18ec02e812505d202648168278a21f443414285e904c609841ac82c105ea0f2c1bf8fdca21b0b1c1ae825ca2130b041e54fd185fe106c7e85105805a0484880c059214e407c04b50ff8e9a43be3bb80c8a1bf01140fa4f079e0e215a86dc57d0a7d43661f48f96a18b038425150c3836e0562851c61f04c142462719044a11b13d421d4887910e197a845c6450c3e420e4008e1d04c60ce4130507f8c52098a837c6d30ccd3ff631482609f530b241304fa783be3ca640f85210eb31d644044f23829a02c401a8f229e4f01c40f980a49e4710a486c881e9e3f011412e480d8ebe203422a4f1d8b7212e278cc5b90a753c1e3c582549d2301d40544e878b7a3f7a3d9c7890f653a1602380a89cfb05fc1f58e7b8b52105a73cc60b0cc11e3e31a878e9cdb18d414682789ccb1a2c36d42878606192c14348918606224240fc0692145131e01c84c68bbb171c3f3883e898f131c40f881d1f66401c2ee485b8e1e20c442d4e3585561802718c585097138be2c484b4817319c405c82ac9c333e9c32d4e178806109270ac2e30651384e1a3839e87630ec410f4df98c0e196a621c6050d62196a416c82d0ff1302e1b9852320dd29b6789871d1e2923f62df874a9117114435790da910f2154403d00720691ee631984510c12422a3c7c6090cc11dfe7d4843683f7168424f4007800e01cc0fd80ad015601044398e6c836305ec0ac40079c3e001c74140f98c2610ea003ce81110e07ec3dc8007220e3a1c03280ad0272047c31f9035100a201c4068fb30efe1ef407c81b1096e38cc32088450d7e17ac38f836b04fa0b8c353471f8e3e2ce40d18c0a8e3f06a40d28b22836329b429285211d261c7c74540f99bf202c407c82e91cfa2114301861d1cf2067601c843881f706a422940079c3e221c3dc80071cee07ec80288fc800f3a0444381fb0f720674056811f188623f409c8e871c2e018481a880710121dfc3c7888b01ee03ec00380b104d206c470a85250e463862445c7b91d1240d44048831100a384c2148061110e3a340d181a51bf6444c44580431d0a14347488e950e3a42447494e1794da14942908e930e463a2a621c8871cc906763dc81fb110e3a2403a90fb015a02ac08f802b008e0104021819c91fb310c87e8e1683433c442918f12833b38cc73280611c5e067459c88ff034223f40588dfa833b01847468e81033a06946fd8e85047e25dc0588ffc9c5f01844658e811bf63a3c88980b105d21df407c4e17946a2dbc0d28af4988728d45b781a916c51ee63dc8e8903f6310c8838e310c3a44047174c439c6a310c86f47b983f61ee403988731c2e01cc0558041015a430c0a34e178f7201cc43981fb1d1243bc70b4e3d9cf603e23dcce3d0f723a0c74491031e3138f63dc90829c2718d431f8f228f7307ec4438e8900ea41e47f390fb08ba18b471e8061015602b40238041023e3c1c70980b11e3a0ba478f80f906e61dfc3dc4f1f9e5211d478f4f1d9e4e11d478e4e3da1de38f2621c04700ea02aa0fdc1ff03f52f361f384168c37100c11841fb9c3e221c0fd907f179a423430d4bcd9d1212dc8148e3322224314078910f179a310c35084c5188943f62038230a18b443c59c49fd93d606ac4fe50b58676056283fc61b20fe423609c8e82a0ff01d478bc041015107ee74481fb1e2d220e03980a883f73a24846888303f641fa441d0ff1106186c020861d0ada3f62841d0831d11220e846861b00823a24441861d1fb2169485987290a25423630d80411d1201d47f3845d0bd23f642b690c4a04f16a410d461b83fe186a7fed0fd1ff923f607b88fd1cf53c5e78b8f199d0e117c7424f1780ea3f9c74284751d1939ee3bf87549c7b39ec23a8e788c37186c70f488b807218cc7fe908d08a5186e7448e3d220e4414445888721e242cc884861b0a1e) (ReplayFast.packedGroup 6 0x3c5a01fc03f0c2d44c60359130a2ef16648bb51298c8644a28cbc47b214103e601e80f883e307c48cb513587da44d28a4c5a7229120ee034883a9067081c419521d87ce087211cc5bd0471482e218920a9ffb014c7fe4873810221ca81ec0532079486e20191c6a433105c10f80b71f81485e2cc816707c2084290ac4cb097117462d085d0a4270f4420742398812046c11c52098e02144a885d10b094147fe06f91aaa3f316b42cb85c6a1fb073c87e4889816200d444451f78b62069411451e38a9e172a883c5bd21c7042c7b650c18afa16140c2c701030941c62ce8212a08f132c25245d189a217427aecf5d097140e602890550c413ffe2d4821e9cdb129402985a51cd93f561f082129f7b13342524f5da08e01ec2594e6d8c523f6224bc4970b1d10ee019860910de18cc304905b0066215c42a8fb3200e10ec2a584529a8f00c4305886e9a8301747364d218c1238648504d0f8c0a41c2684d1070b7218742a185a51fa933e630e80811fb23f9c677c5a52121338e322888309b6199a65ec34f04a9222e035888a994f438c13c4c7180d631c2649c4bf19cd323e03d8c9298ff007c81c4c718c7e3d723b0c1e30ec126fe63889ad02ce26fa638c16d02d22692363c6c71a8d31b6304843890bf3ef439f4847871e0e6c0ea42d580960b523acc0530be9186643d86f8878b1d641e086190e660f1230cc5830bea012c02984a0878b16241e291ff241216247ff83c58c320f1463f475998e231b4423813d0eb2188c2fa82cb009e1ccc12f8347041a082c7eb8c8f19be33bc653828d08fa334c42f91e319fe33e437080f90ebb1d7486047598eb231b2638cc6d001e17d43ac4c6d878231a2423c3c118d21b343ac86230596097c1cc832e8eb31ccc667828f19dd186630c8d210512343a30cc28d051e34221e2cc71051631b216ac62305aa09821e0c5890b1a211c0ed81f903fe07cc1e083c5048e217c8fc853f0c3221cc6a08cbd19c633ac6538cdf19fe01a43ac46198c8a0e5440043c5908e07cc0ff85890b1a0f1490991f7220d0f1690983c1078a485430c8846a42b04cc66c46198e4207cc0ff81f903b63a1465e8cd319c633ac6538cdf19fe019c2308758878b211c2c49213096a18641e283bb0d8e199c66c8641073a04fc187832c878301bc03980750782484e66c9211241e333a1e0c589078212ea907c0450be9444e36486192225211e0568847008233640238583027e1282423c847015547f6105820d23f9211e03a8cd9108e483c717521199a60a2c677520f815a04fc66c45f5859617d2890c62722411ece30a834f0f65400642284ba9ee73dcc800445188ca114278bc13b1e2d483632486bf2251482e105820d048e02040145209913612e23d7c7af2001481e1038583041a03ac026849ea3ff0bec03c889b23fd48161448098a4070d8428952018c0a0a3432f51ff8b12022c2594d6d8b3a0f8439f4d5f9ece104a045c0810115356e241860b051e44726a5c7c90fe50f0600e801f0c820f02444c88902dd351e30c86668fff078429087fe9a8335046af846308f2356a6a0cd411a9611b46a34d5f9ada357a8fec5ef0be200a26b6c4611ad947ee21884b28e8305a43a051f98416083421780470051324e1e283bb041a082408e84b1060d323e105820d191e3f5c64951f78e4214fa1e0c6190782163433786010e521c843754c93805a00cc649475989ea1d62647c031005a323a8fac6b70d1d47ce028905e88a7017c22951f18cde40ba8f7c6c70ccd47b6355865c8003094c3da8773000147ae2d791b8a157146c1b5805b03ba42aa8f4c20b041a098412285ef0051479e1fb8412a12f069411347598a3e1d6484b50838ca2020484151e5831606041cf51e386c6097a340c6810d0e18028f0c59522d5477e2dd8717039e14fa8eec3f306ea104c8edc7df0fe147661da821ea3af165c8a551d5838e073401451d3885e127a8e8c08f025d473e20385bb039e3f7a8e6c5ad1869472e20381bb046147262dd81bd0465471e2dd81bd1fbd471620381cb0461470e2cb9018a383165c80c8faf0b8d46fe2cb90191f5e17228dec787109146ee0728220a37308ac8dbc7a10b8d46d62dc84baa367133425c501987ba031c1094f578b5e2cda7aacf4f1bd611947ab4f5188ee11d46f84de39ea2378c2418f548e83166437b8741203246ba8d8c5b30aca174a8d7c4e10a9613fa15fc3d1057d0c3626784a086130c341dc8308a35b16e40db85690a7d46ae0c087fca3370fac8cd51a981be086a175c7cb05d5193e3278280a34f13ac0ac51a588b212d28d1c0430151468603c8fdca33f0a6c13482eca33b42e425b5187a30e224a1a9c7d706a5466e0bf82188beb188c130452f8bea14ba8ccc5a320d9465e1c1807d1f911f163f087c505792e362d18b8ca32b3c547a291938c46097a8c8c26905d5463e06f8faca31b100418c8424857f0a6c15f51858b4646128c5c6f71f45462626a86a1021a12e28c3c82309fd1d6e3ad881a8d071a243418600a30b1d0c83451838ade46063a1917f89a217628bec59f22f715ac836517985460434182517787b61bdc39e517589a6175a8b9c4d90b42174a06cc0d9019a00a28b8c101017945be25086218c423f628b6cf910e7945ae20891699efa1cfa8b0c74322c106160c285129f470f6c7d1873ca2cf))) (q (q (ReplayFast.packedGroup 6 0x4a0c93493239f26484a98fc3990736386c7ce8bbb169a2a0c1fd931f03463fcc11285ab264303b498e531f8f463d943cb87ed2456484c567531d8d4246ca154c2a901a602f2918d23117752d1e0d481a3168d46768ce8308a63709fc3d25319855202f298bc249048e0c1a8b3d16706e94c56311868ea6271a8c3528600a623072c0e28028a61f200403e8304a61b16947b5525d8e6e4972400c80106153cbe6de8db1051636ba705cdfd1c12364c1468e0a9c370e6408f8f9d064a0e6c08f92c1015a36ca705cdfd1c12364c6fd8e051c1600c4305825509061e2c42b91e09b3737c4020801901d536566ca8d9b0242049470d437186e23cba15fc2bf242546ee2d483eb23750dc61b887e0a6171e5c80c52bb89d6163a7c6c5bd1f1a4aea984c7a5260f09fc0f4418b8e02169c0c547a980fe075a0c5c18b1ed50eae3d483aaa60b1e9413f81e4a60702fc7d65301864a3aea97fc67504e713347f4427184e609c43ad52fd80ee074297dc29b05753dae2b08f6aa5f33df47bc52f788063db297ac5a5093d4bce2de91b2a5e33e745dd52ef87f2306a20cc0c708314bb62c585810a211e463c881eca5cf166c97352eb837238ca42cc86510b14ba62cd83d325cf059c10848018d4a200418252e5811e372a971c64b0d4d4b863808fd8a5bf06946d652dda0a238ca37ec3e11f010cf627487130dfa0cf296dc6830ce61802150c2a10ea94b661348ea69f3b0e647ce4e398ad215026f2c4631bc9372e1348dca9beb3f7c03b8f6c9bab0fa40c380e30431366e6cd8df5024e38e26cacd9b1b2a048c6ea4df18082029a6e7cdf11b9d4b5e2dc84b2883341c420c8128a26f0f8489b8f80a5ab130c0964f9d9f3a30da95bc5bd1fbe4adc7b652d380fa226a968c07310013e762068f9ca59f13dc39e52cd811e09a4965cdd9249a3cc2964c08f1bb13f1e18a82a31f8d3e0e2048f82a4031a249004fc788123f1a963c19b1fbd490e2d39242a58b459492051b5a2ca3ee48d091b4a58703a494bc5a90949193e3278fb91fba01f42a04f9d9ec63e72920cfb9234212da6f8cdc9051637c2910c3f3081d436642b88630cfd3e7608f839b1f3a0e843f7879721b24b043a592bca06340c437c50d9a1b22bba7ced221023e0cb41cd9241015a287c7ce8aa2a4830f4c08f832d1d761cc475783a10fde223c3cb838f073616747c080ad0e7e36cc0f19240a443047c1cd83e915de2f7c96083d5105e1fbc3f98797111e1efc7c090712442056c05f838f015a4a5c6e2824d24fe0efc1b452c19506024462452bf87aa1cf295ec0ad1b893f1e3508fc6a57741447b652b98b7221ca95bc1b320a1352e34582da857f352c15f52b5817e0b7a959c4cd25114ac6037807704014abe3a58ebaa46348c462e52ada1721502953c5bd0d424a9a955c57f094d4aa63f78414a54f046c8d952a5849649ba86cc31520e202fc34590d8a54706f411c529d99b64a7219ccd051a0e0ce2950cfa120e14a7e2be84a4a53b336419c529b8b7246ca87cc1b921f14a6603780a8a52f306c6248b8104d2024c148529581d20862949c7971f014a4686b8f8085d709a41755283a5062e62947c1b30fb1414608b9050a51b06ac2d8928b881e3d9c114506b8ac6138c8355289817e3fa2943c59d0e7d4a161fe822aa19b223c39f411582324332087c115021d46ee0c391baa50748ac56252818dc21d7293fc2df0d960b5a175c3f5105e0a6c17587eca4fb05dc0c38028837706ec11c527b9ece08aa589c3f507ee2c4a93cc0bf20e149de77e8ef50d563be293aca7b035628b2087c10f005149ce0b98028a4e3296c60b81a5164d0cf619e86ea8ebb1d7407c526f867600a2936c30724ca0c2a935c583240e1292714ced71d120a2c74e4e219c42387c1458e289c6b3e6471a83caa4d30fdc1f98b26a4cf012c851526187ea4982932c0791001498e7c983a0a4c30fcc5e1525f824e37fa92ec33d0795496e0d58224a4b348941b447b190ca1ec292bc3cb1f320a9c300400b801605ba92ac25905b5494e6af8ff28d2b19a442a88690d2949461f48359221112562d48ee1092a087a927c1271b8949360398fdca4970ea4176524986563aea923c3590795491633d8eb2a487062c1105241865a2a0451b8a4914b609a475d872f1d2e3ac48b286ab1d6948fe1ac82dea433169c90c523d87e63e4291dc5b1045548e61fb822aa46f0fb407482dca46b0cb475d523381da3db2918d22915dd48be15386729f53012c7d4514987d64522916c1ab0b6208a2915c59d203148a67c2859d1f424062913c67b1df148961df82dea4431bb438092210e79488e34c869d0c0148862cc8c54a4170fac20b520187d20c5412c82a305b11a7e15586728d371a6c34f8600912b0f8444a511d89064472263c45f098d10ee231843a9a431214690488b88d2222a3b0c47b0ec1478631a92009ef70f548f04001806e0002416c47910591ee623187b89a1f00447bd4cf98c5e343a65ed20b19f1185630a8cbc88a3017c228474187b61d028d6c4eb2359425e2d89096a2970f648a5514d8642453290fc61d20dd446e02e911aa11b00f4846433784860cda3b5c2430ed51f0612087c08543090415047e588561f92245c42b09151f4621587d08fc710ac3f152158b6a4852860c56d218141c61f09070a08f1684823461780ea) (ReplayFast.packedGroup 6 0x1ee267dd1271e1233d46788c6b19c24d3c67d46379b663ad475c8eb71d623aa431b8d20a18713ac86153938b2a4e4a9cbcae5272b15545114f079e0e29842a78c289e0f15542a48a629dcb3b8c6dd8ee51d3e3a2c30291e100623c1a9c9c3d51fe93b9e0298ee6a72328e49c7c55516f54e365078555153d27264d3855513914bc6503854f137526964e28555134949ce393836886b716a424f40bb87d6081c03d84310432087c1ad858107963e6405d927ca4b30f548f352578b5e1da411349eb93d64e344f840db81b600a20d8c33b0361430e19d90c2a48f0044007811ca36f0fa492b4e079dc636ec703828d1d3d447602192730155365e6cb911d1c0a04846dc511d824604946c94e2780ea37ce02280a88f431e841144d979c4e37cc0938d969c47388c9788eac9e6716bc8db82289e4b011494c4f0986ba491a6e6d0e707d20c923aece451dd21d747604dc79e4a371c145828f1b99371e6e3828d1e113c967928def05123cca773c3e9009a014492c4e079c0e3b8c76a8ee71d3e3b946dd860500ba447292fcead24be36ca9c6c3f31ef549be1f582071f3249bc1e5538b9efa0e829c4c68b099a4b0a8b6c3d522d93ffe06f8ffea70f16bc11553858b5e0fdc9bbc5c90f4208aa9a9c3fd23d546e62d783f723714cf60498dcaa6731fac2e553378aaa27ea963c559012213042435293821647228bcc01b001e065a172c3fd040a0b9237fc6fb0dfd457607084cf1fd1450e25c858f09ca4c4a7dbc407220d1f761fb8b4c8fa70ff48fb47c597fe1f4c1f3829718ba28248718b4d228608145ef83fd07261f745c08bdf18360ccc5dd824f07ae0a6c3e24b3b945a025459d47dd81ba0c7410c8fb707720b5c16e804f22b91f4e5ff839326a6438c99b8b8115de2d3460d93610fa645e43ee839d15051f7619981a30fba0dd28bcc26704d22f7c20091788fbb05941ec92930fb91f4e1ce8b811776093c60d833321c62d349b08aef07b24b1c99c8a83080204340b281a306a24cf43e95375832638fa99bc39326a6438c963831d062e4cdc62e8b8115de2eec5ef8c1b07b2093c14d83330f8b19ec3e25339a66e2e045778bbb15062f7c60d824f05360ccc99c536f9ffa464c83184a2a6af093c78a4895849e0a6c44a5353852e2822943c3e10f2e223c8389287017e4d5a871c5bd0806438a172cf650fb61f8411282e506e949c633d8740968f2d1c9384f6987aa3da2012d359004a1802132d03d04ca188c24f527580424bf25a3cb4724e94cce071817d043131fe02280a48043008400d811c804b31fc012811c87830f0416f421587b2085298dc24f16d108562cd8214a58f080c1028a94a32b16a40be936e874b0f548bb8f7d20210ca62de92c6852f0ca45a683a5186e0fdc5c08e1b17fe0f3c20787ed1eca1fbc447811f052e45dc5778c55263606048ca929587da4a5298dcd05169a30dc1fb8a8323ee4ddc62c523183464cca1d2d2311ec60e92981c1e526360892918ce1b17fe2e045dd824f26ea4c0c1d2c39d1c362ffc5c08aef06522d3454183a503460e4c60d432986523d8c5c0923115de0a5e70d8bff186e0f3c62e83a10fde1fcc3cb888f0f7e3e04624865901260a5a918c3291ec62bbc70d8bff08062e041ce83931506306c9a983a48653386c08f8329232b0cbc5ff8b811776093c8ca8c5c865348c408f8e171f760ca29c1c28d1e614e06134924d1d4d4dfe2018e86a69b05949a6537d8b7642129bdd19320c640f49415379849e3a529bbcd0719dd465633d9194a6eb38448318e94a60b4c141145373849e3a0a9b8c7ed24254dbe072821aa6db073c11c536b87aa1cfa9b4c4e90b1d4d9e38984e90a754d9638987150d054bae2d390908dcf414497580288c9b193437351af82d246ba9b1c4cd093d4d861fd8c1aa6bf0a6c1eb876c9c2f0f9c70b535d8d1648da39dc73b268f1f1c3b6834b05793e967d2866f268d3e362de82071f3216a44198f8f1f194d6e931914aa3b70ccc1f9922123b60dda996cf6724413e069968f80a6b3008c00e811ca6af19d416d513d87f244f299cc16507b2080c99c8350a6ab0f640b2932522954d4e0cd81a91fbe16ec62c46e98dd213ac1a253518afa12e28eec33323b94d3e3178d209f471bdc2cc81691f454cd67c08f7902b64cd29a6c16915c14d2e9958fa122ed4d2686b914a9ccb133473253478bd21a9a9a2c0d523a94d0e1f98c1aa6830ad43f0435386a61f3a99fc5b118b14cf63ed87e106ea0a641338304a677190c30053398fae1f3a99bd2ef17bd0d261a482baa19b20bc7b487ef0ae6433299ac6ed1ed54cce1fd87db1eca0dd4112826701da0c12983d3070f3143d602490f4a5ff02fc97f53318c3e098a1d2c08f02ca44da179c4bd09490bbe17983a505dd070e0e185b9210d4cbe3458272a65b0d3c7bc532b87b2166c0b68210a6474c8c915518b8b3a05b48c54f9f87c216743cb888f1f3d4ca6021818ea45b0fec9164f9fa0e23e7c39f53278f2e084283fc05320fd4c963cc87d706a14c7e009801b01491bfe37f8600a5e304946d952c182ce36727cec3d10579220e02088829c37386c7dd8f9ca50716942534f9d871e4a0c1cc8f9d023e0cbc957528398360e64941839b25e22d348a483fb186e484c3f8827f1506068c9608c5503d6155c624528387323e7498f8b991806)) (q (ReplayFast.packedGroup 6 0x283e0ba928e8c2b00ec30a487187b2475a351c11326311a7e351869e8f870a343e14771851a1dc242fc0651e451d7621388708b83165442f42eb87d649f49528368817302e411384d5216502e61c7822701720c6c36886cb0d861d141cd84d50e6249043ae80ed021604c47038fbd094616947fe9391154238a479790230742170424087ed1eca08ac5868b2305d62c0a3aec22709aa02e4361831b24821d141cd87310e3a1c9c36886cb0d524d440a180bf1bde1d748d9849f1e3a16ac7fe859514be0f5481183a10db63fbc3f68a0f1eca3cbc2408a9115ae26cc50c4a5f96d638a4797848114be153c6104aa19542307c2aa8a5e954315642a98a608173089c26a908901711b6e1e98e208173089c26a8745029602fc0a4810d071e1cbc8d080b905aa401483a40b9844e13543a28149021a0e3c8d0840b0e5e041c0a580bf0db602e483a900506ba0d647fe804b23d20f2c2c0849e941f283c2a78aa0a1670c84070814aa113042c0a4507596d62d6455290711f2620ba826ca730a9a29fa811c3f507e62f126f7c5bd021646ca6efcddf08ea37ba806c3df0e793c661ee82129dd3455c1134edd8b5e2bf2757c3d520c1388686b821282e705cc8614d978b5e16b45a54ceb8b2a171a5bbc797242d27f6078935293670fdc8fb42278e62089a35dc3f7201918de43984b686b703c4942422787361aec1ad8637063e0c5411386c30daa388c25b808b0da21b2c35483470e4e0e3c38e840b13fa26cc78e92f0936712dc18a808b1b2e0b246758f1d16ee26cc2788edc99d7388471449fd868e33ac92889fc9c47161c25c46378736089c77486c11c4618dc859871d1d5e3c6497846378736089c77486c11c461adc1ad8eaf13524bc42d28459094a035431b4ee98e5e39941ad4ee7907e1722758c5b90a793ab603f845c96df006400780ea8f431e842e449eb8ca218024e7ca470ab22eaa2e1c48313990d6e35487450e4e0e3c38e872f06b645244e786b70d821a8436191650eba3ab46e385c31d61273e266835b09e20e6c397871d071e1c9c11386a9068e12dc77390b90d961d7476e92f51e3a3ff497889b38982388451a854f16dd0d6e266835a935327ac4d9435b87361cbc38e838f0e4e089c354835b0d6e1a8436191650eba388c6e389cf0aaa26a21adc74507361cbc38e838f0e4e089c35484b726a242e477386cb064a0b8c3ae835b1e3a127c5bb91271e5e3884811475d868e27f476a8ee31b763ba477583611ffa120c370875c9c433cbc0928e209dcf12dc85c8e231b8e274267dc3870a751aee1138cfb0d8216f425a8727044e1aec67d86c307d21adc22686c10b7a10c47738f6d1c660ee403f82dd268a43ea81dccf9211211425bbcb7716da15245b74b778aa615345bb502b8c020a9c96d4feb8bd211727a6cfbb06493ade2a98c2e9d6327445b58b59154a1e745aa46bb8b7a089c97b8fbb064a089c7dd8cfb0d761b041c7873122ca388c7588db31b8e3abc24289cc99f7089c97948918b9619ce7f583a08c6f1c0435b86c307d21134360871d0e62169497a843f106a474c91192a5205516262bf849e889b091467d4227844e1b0c25886c10d761adc38e873111223abc7568eb11b663acc75c8eab1b8e120c302851f089912be2c384b285870fac92142278e8a1334398872f0e3a0e3c1138eb70c6e1b2c7a683e9062a468420585a525ea129421f8f5d05861624257867324ba194c0124f4d8e0245242d2883520a6129231bc72f0db61cc438e838f044e1c0435486368363139c0d84eb7899a0e3c08d91a1044e1d14398872f0e3a1c0408b81110b7a082427886a9068e47ec75b86cb064a0fa42d292f5106a129495282c906d227f40bd90551dba41446788c6b19a2120c14789169dbb3b6476d8db91dae3b7c76e860d090a33e4370903a9d6f1aa475b4dcd812207aa6e3cdb31d620a3474b49a588fa3d32113c22724be0c5436a86d10d961d141f486a9068e0e6c1c787270e6246844d28021248e4b0c83a81911b9a27f41b4807b077e4b5c93f8f07017e0e843f7879720e24e5a4d2c22724be0c541c791a10e621c9c38e839b0daa1b44365874507d203b435483470b7a044408b91fb2586165477392a520ea0da40ad8ff7032241340a983b90a7e49fc05f89fd1e0e0e841ea87ef0fe61e5c3c28211134a4e34094808f012628624fecdc713f941d689382c909453b9e0738ee70945408e24089b3a66e26ca772d27d082d382e1e9821299f7092416c422787361d1435484cd24be1b2c368822693fb3b546dd8ee309063b924e4d1270945089e935871d0e4e1cc4192811b0232044c17f82f705f61a7c9a78cfb044e176c259849f094a474c2c3804d24de414a1adced91dae3a7476d8db90c0a18bc242865b20463502113c38f272212bc21880ed068e38a4797848106b6089c19e8457139200542f88fd8939312041a3860108864a9401484eb0a7e3f241b483eb20a6382c0938a00844f12042e0845d1e0e17a41d08fd90fda01347b28e0b024e27244fe822686b70d6c24f84a320a615fc05f90750a7e3c1c1d087ef0f2e41c44d2808f14314d3e1a38ed51b763b8c6768e9f09063c241468ee4a4bf1d1426686a9071e1c74393872f0e623ade31b86da93d715642a989b48c6f19d47568db31d623abc241863713d6126c92f4eb580be) (ReplayFast.packedGroup 6 0x2bc901404b809633c4016806f0012161c30f9000809700b403785870012012c67886410975012e016801f0e721cdc12286010c3e34da016c04500120f1c1da80ab0152012c21785ef0bee09840168f17027e0b740b9928f23de35bc6b084611a9907d66a6845f1acd012e02280a901560f1c02581f503fe14c2016c1ff005907d678b81350179012e02280ab01520f0c2c582450052012c13e85311e2e07d488e81f302b114c602280ab001216042c5802d20fe0614893445b88fe119c6b0427d8b02116a016c02d04fa357422f8d6484fb11cc2308d58805b350c6a284671a9100262c0800904fa389c016845ba41e111e09f82f982721292016c00904fa389c267802c83eb0f1c1da825d04c6188c16e404b83ea42fc0ac402d801209f49cd804500ea02ac0ff8d3308fe34d2004c04b266e116c6a6907f005a1d640058d7b001218341b18d7e805b4cdc69b400b8b021d648d184a48013116c99b804b1a9a449c83f800906c635fc2c586ed06c2431a004c45b266e012c6a686290922325401692850c9235f42478d7b0cd23ff412289eb1a4608fc2c384310b021ce41e4864d1b02449c278862d20fe0d1c15784470a0e32cc6bf86e10df221d443f800910960be4048800a801321d443c884b0ef60024064445b8096120c242845b0a62196432b828d0bc635146a48d2f1a324c54391872b011642e44398d4f1aaa354c17182fd06d6146c3708d510e1e19a443688808bc710c439c83c90b0e160412280531ffa18a483f9285224e0abc4f5864d068e19242788d1d1a56349c89090ad1a52219c37086188a6309142988ffd0c524a1415789eb0c5a19242f185e51ae61cc46c745e5a50a18b42f291ed27321d646b887311b1117967fe82af10ae215443187b72236179434bc6690d5619fa2f2c5e51ad21d6469945e5891e327a2f1cd1d1a4e19a435590d923d914c66a28d490bc6354c34b8d19217221cc1b584ab0a3614c46a88d550c5e1794370885a8d2f18d42558d510bca21543db911b095a326a2f2d1ed1a9e4c54697445b8096116c6a48df30bc71c946ab445ba0fe449c3808d6a84fb012c99b8c8118ee41fc893827d0c0e1c04643427d809631dc9428649190a449c278907f068e3ff4157933719021a5c2f185e504fa31ec23f86af18fa141c64386f910f2219433f845a84fb1a5c2f2804b18ee449c278907f068e09f4433887b0df20d8c6434697848a012c63b862913d631cc11f92850c9232142c384310b021ce41e4864d191218b4029933719021a5c63d848f04fa320c432866910321b848908c868d2f08fc89384f1250a18b483f834708fe31f42838c870dc21be443a884b0cd2116e641875918e909f69428649190a3ff4157933719020f1c1da848f09220b7464193192159012e21887390e6e0914025860108b6091439b87390862012c30086490c5a161c2c083c90c9a27ac9cd847508f211f4304842704fa31f463d8c73191232142568c6305d231d411f9319262a320c334869710d62134370872b190d185e36a8c8a84fb091421883c70786162c0228e2704c209f40fa90bf02b200a406c917084fb359409f8d3480974e6c23a847908fa10d40258c7b25e2011403a817383fe02aa025c6270c46182421384ad0096015c03f808100ea319c6398c7d1906321c63186350956321433482e902e61c8c6444173847e1b841b985e70f7a09f2025c623086a16040b9804b094d05ce2f484ad0c4611746358431078e0ed41228e270c2e02ac09f80bd05ba00a40b9825ca73733c499bc2450c3e4cda64fc4ad193d27ae39c8737086227aa804c51f2011113e227809aa73334e42478d32a247013c891539788c603e29c6c48f19054d161e383b5268935ae30286071b0e123c6b55353833e1d429a7c7310dbd4d16248933b891e0b7299bc7390e6e10c499d53158d9a4c52692c02d024e026268ecd1d1a32123c69253158e724c5298cc7390d521aac641931585964c528f6c60523d94c1e6b7847118f94bc69788d4908ea3592978c47908fe351296dcced08fe33a2223c629088d4a9638a853aa5234a4423484751a854a466ac84631a894a3e947846308da3522947cd5d08f2350a824c1ef20914a1639c8737048a10bc3148600a4df183427984369be718243038d528a4b01cc6f944558a3e18f4387406980d2149422a52678d5a19a415c867ea0fb108c83e525f86c2418a653c635194d4976797828f051a3a0292dc167260e4b9a834c5a120d1490e1f2831f0849481626280f1240949061fb85af1fdd48fe1ef867b0b8148162d7859526ed47ee2d785c0a3d31fbc3fa8797111e1fac0cc8f78a3af059c37e8faf2185146603880430a31474e0189204a3470b247fe51878592499a819c63f206536fe15c8dbea2f3166437b916ca2d30f549485157a1ae3d82861c54923f142ce7c986fc9ba704fc0544dd19ba211846e9508982b6145283ad17923451dfe94c84ba8abb1dfc2ae4f238b4a143a774c1a307f63cca703c3e9077e48fa414c59d0b8a20a47bc470d8dfa1c341144defa2961c348fb4d4787aa19ec8b492129a1f4dbc1278e88844f45dc37b918681770f6410840b98172089c26a8d0f08460c6c361838f01be0fac0a1821f0216176c20580ba9a1f089c05c80df1dd12c8e1478d469607081c6874a5f87f6496a441c1391105)))) (q (q (q (ReplayFast.packedGroup 6 0x1616a8009005600b43268633000a0d9c6708ff91f962154803881f194a012c65c8387206a32aa025c63320110016016802b0a8e00242c0858b0a1e00146a9804b09ee32bc1b084368097151c2c585810a1e00245b640058c9a00b4015843b0a8e162c2c0850f0c66002400284f309ea321c65b804b1ff2332442a9007103d0016326802d001218cc00287b8805b00ac2a3873703ea12ec09d8d4d005a32040158d7f232e1fec80390571b021c746c1413b8c6600b40158009027631dc1468d191a5e10e498a8d511a9e33e442a900720ae207c6aa8387198904ee01585470e6e04ec0fac62706ce07be1b192ed0e0904ee015802d0a8e18cc2c0858b0a1e04ec33a8623262a013c13e8d3b195a34843b081e30d520e7441688fd1a7d04ee01585470b161604287802d0c6610a4004813b1a7634e4279897118ea182469091971a7e19dc3fd871d10961b8469e413b805618cc016813b1b0e1864641413b8056151c2c585810a1e00b4319813b03de195c64341ef8012160427981ef0cf6194c5d241ef89e634840f7413b8056151c2c585810a1e002421c813b190a321c98c84f303df185c61f413b8c66002409d903b1b1504ee31985471a421aa4355861f1b1e1c742f2402d815e12ec0168cf0809701c402283b50b0207bc63f8ff70276087a016c02b0a8e162c2c0850f008a00243198df3005a354c025881f19923c9c09f8d3a809700244028fb3211a32dc027836103ee188c0fa9132805b00b4025871d1a7e0024319802b103e20147d985470b161604287813f03ee1af2025c04b0056151c2c585810a1e0114015800908a2114c660806b198604fc0fb8ca50e9e1fe2229c0450ea511466628f27027e34ba016c04b0056151c2c585810a1e114401684f309ee331465781f3224500b602584510b0e112401585470b1614ec2c0850f008a00240168ccb1e4e04fc69e44518056151c2c586330b02143c004881f101220c422984f308a1114e6aa8d190dc20dcc22a404b805618cc2a3858b0b02143c00490ed0096207c404883108a213cc27b8d55195e1b8422a836b25a217a402744518a42161c22485470b1614ec0048c3a8097161c224802b0a8e162c2c0850f21da14ec0228009078e0ef42288ccb00963312228c0731e4e0e0c09a813f1002493221cc6c50c3d00ae0158d010e4600ac6bb871d1af110de5b686f716b507de022836103f24c7c0ca402b805610e4670872b0d5218f425d80090e0e437c0fb84530c1210dc278912309ba321c3608855200e1142360c6a90a2f002432d44518c7a114226ec6090d5218f427c865b10aa401c2288c64886f114c354863d0012182432d88571f6610da229c4bb0d521c1c0fb90df0e5618f421480090b02162c6bf8c810c261b843ac87fb200e114c28d877b09ba145c02785e90c463f6c6bd8d23047e212c3348d7d0d82360a26ecb6d14d615c404784dd13f51dee27884f9224632ca3acc613001203e47f08cb309e2448a383ccf1001218f4304865b10aa401c41d8cbe8873352401586a9097635bc3838c7d006618240048d3508724c543628fb31ae235cc42b8cf8805700ac3988cec8e0f01146a486090c7a00242c0858b015e143c6ba865b10ae21547d99007272e20ec6588cc706c24122329c2c9094d187e39c82fd25c509f613e8c828057187c25d8d831af2363c6ab8d3f00121ce401585e90d4e0b8c17e8d2d18e20a34320cc8b03fe1c3a015c609001200ac63687fb1f66401c42b883b20b63334320865325a634b2329c28d191604fc79346418e721cdc00b8045205e322c1468d2c805700ac01c82610592325a30fc64d0c82187c3558d3f262a362230fc61f0bd21934320863d0012194c6f9865b10ae3ecc02786bd9b22355c9cb8cba809f013c88b46538c9a190431e800906ce355c65d8609007a18b2320c64d0e0e1a4425d84490c3e194c31e80090b0e162c3988d490a7618243208d710d56196c42b88551f66401c41d8cc700fa0e0c3888cb101f21c9c6ba464d897633c230fc64d0d7a1cac12287370e72180400b8263097633c4004861f068e0d846799315195a34bc9408d3a8e4b4c5467946bd8c9a12ec31186bd19e61aac3988d828e1f04fc05646bd8012312a32bc28d1a51193631e84bb085200246b78d490c12193431186271ae235d435586690dc2196c42b8855109a401c11f883b1a3e3f6c663464d8e721cdc12286010c3e35c4320d3151a6918b670c84388c3f1aac4d14619a32e1fec80384508bcb00246a88d731b0a3634019860f20ae20147d99015211a362c1b38cb48bc7355c6bc90a11b2112ee25d872f1a7d09f698a8c7483eb0f1c1da81f4809713cc016c51f1875002602585e320fe449c016800904fa42f46728c6b08de33b22f1c02d00123394635846519c114c632086bc89770b542c09315230e129a16ac58109420b5424f427d8b02162c38087330a25012e6788009005a33942388c6a805b00241e383b5008a00b4998825d20fe098c311804b1ac24a4494781ff015a07d609d813f05b9012e016907f008a4cc40258ce108c634da025c009005a41fc022933103ea04fc025846319e1012e6a69093251d00b6016806f0b0e002402584b483eb4a440fa404b80120f1c1da827d015a04ec09f8ce50096118c670933b1ff909f602581ff001216042c5928f224e) (ReplayFast.packedGroup 6 0x161c2c5846d08f2121417082f9192e31e217cc0730e1e04fc0f98e8519324a3a170cd1b1a3231cc03a80471ba50b56393861e83ef07dc17c845b05aa2dd4002828d051e342a16acc6b08b60be46838c9103ee0b542c384b9000a0ed42c383bd00de0b8462f8cdb084632fc7ef8cd519d233d4668806721ce1abc305828b05c6329a170c2e118bf04cc66d44af82660b8222dcc9119e10be66838c91095e34dc39884231ace161c2c08d6f08e6120422d8d4d190201d402385d305f112be2578d06897704e484944af8e624b6a17cc74b01521b2c17c42d585aa34dc69984bb08fe12ba25dc2d51a6634dc0028d0d0c16345c14586350d221c9c38e86611a7634f442b88550f161edc30a9077195a330c28c885d0ee621543db88570f1634dc0028d0d0c16345c1458c5f18ea00c46a084bb106e095414d83df0f850b562c3858108461b0c16a461f800a182c3038d1083ef341c0fb8cdb0d86187a0fbc1f719b512be3988d3483ef12bc0fb808a992f3ec464b42d58e620b5264cc5870b1643b464bc53f10e520b600283c7076a0b5c24d882c8d6f1adc7d24c95800a3342648c72f1a0d322600b85a30b6a044464483bd076a3f7c4198f6f082d322600b84cb0b46081c2da858f191203948288c8b82a63e3c1d684169913168c10384a5094240e47904c8787ee0f4c2cb8e2098ff129481c84a081b713147f740cf802e033c06d44f5802e035c7cd44dd89ea1372636cf0718d931ee00b862323e131c6009907298db30ac618854b14c9319e5d98555148d319608491ca98c713144484c43898a172a61dc2a306260c2a5d2c3cf08252db62dd842e96bb3a9477d82e91c552d6e2019242953f037416b4a9b834610c2519c3dd25cd27ae6e78289051e3cd2329c6531d29268e048812e93034c2c41f48818e5a3c0a43fc10d061121ee8a7843a905b0f1c416487988d2120c6ed48778e86175a43ac59909c205a4113486d8266001a435c56f02e521a63a2845090cf042487e48639abe26ca42dc65710e110be084842e90b31e5c78c484d87ee484a41dc79724f120b600282d890033d446f145ef862217ba3dec3cf24411ee61e7932d24591ebe4d987a19ece479a3c8c5951dd11dfe2cb83d324811dee2ca83d524811d862388ddc8eb34b9c0b387908e9f0a2474447259f5e21c2391c3fd1bdd1c1e127833326a913fe995916309fd1be62ab86e1812a07b2367c6f71c911b1606f82c286c70d8c72246c1899e052a35ec5a901be088234bc5a9235119a67be91768caf3ebc2e546539b8a0a24753464d89420b44347463d907e223c8bb41738b4205ca313c3111f5517de20191248bdf100480e45d58b461752233c57d082d118679d84651e7d01a631e8068886316bc1fd87a0885f10247b6417389963fea00fc5b50b1d005e4c08431003e005c21784670bde05cc75e8ebf1d8611c46da80a9027e3aa20b9c98108ce17bc2fb846508c2118c7718dbd003e005c0b945f7930210c42338ecb0bde3b3c23e8db70862007c00b80a9027e3aaa2f7c5f70bde10c43268ecb0c4e3b4a326c64d08c2194c3998eec8ca7193423085f70bde1cb43138ed48c9b17dc2f7842f1d92189c75f4467930210c4217864d0ca61cb432b8ebd08ce3b0232bc47308be3b32329c431085e194c75e84691d85194e22f84751d9d1936218842f1d92117c769464188fa3792313c6cf0ccd178e2f186fc8c330904121876c8c2f0ff490245e58f32208c27e442587c610922f1cfa11ad9178605f8523a54235b221ec4f90879147e1bf90e88a2f215c43188770cfe178437c44f582d2059454f44dd96ba2a6c0b38a32898f01cc29c44bb80b20494241809881f71edc80380fb21a911563588b7288a7017c01887ae88a30f9c8c6443b87be19ec2ca873e88730f9c90c419d8c1e067204fc09f1dc63b542348ecc870f0e1c73585231da10e1e290851f1ce50d8e1b18e4109e639221b1c4f709ea3b1213ec14d202507be2b68514813f027c76b846d1d95027e23f84671d9d002e2cf85d28013117c04f803e800b001483f80090c52014c9704009800a0024314804f0b02162c289911e8013002413e8ce8801300140058739085e1cdc314902f0e62363c004800520fe0d8c2478731070e3ff41578d911b12181c0f74387800a4a14005864519e1002e13e80051ffa002c9a28d328017002c39886410e6234b43998cf100120a345ba436787c23e446b642d58ba61d2a005c00b000909f600284bd0016336a002c005097a0b520fbc2fb1c45012e9378fb3009507be67c88590d2d012e42b8c42800b012c00281ef1ac21cbc6b141efa66e33c4025c04b19d2001467284ab19e903e6146805d194d012e67481f7070e18bc0f786ab0cd21814004843910ae21547d987b710d2336c025843b04fa31dc643819d01f231841b38c64887742c4045427d80963ecc0f78605001209f488d8d191a52067407c8c9119560d9e164925e84fb07bc025800908a209f411f828d0875012e39b862706ce012a228c4ad194110ee7d9862f0cd21bb421d87230e3a178a21dc60508761b8448c884c887712b4651443983de181428b4387800a0e1c698813f008a1a442c3877e870f04ec66d427d895a32620fbc00519c907d642b8fb318d907be3928cda827704fc713404b8e5607ba016c0650246131a015c06521a1)) (q (ReplayFast.packedGroup 6 0x22b62d1917a915321ac2f88015004e17fc0c788a70e0a34644548d1b128d22a645481691157059447448a99c921bdc4c648a786c645f445a46cf8b460054013886b02e615ac0ca841707da15942a386cf1152229c396894e915300742fc845d0be200547ec8697116222ac05388a902d2135c68b472d8e862e32367c6cf124e24bc43a89308d9f19ec34b88a711561d04456436386c617c400a886b230215ac7ec8027032a17fc382811f003a029c3a182450d9e1cb4048906711851cb61228db51b3a41946e084f9128d1b3e00a8027032a17c42ff8705119225144b981690d9d0d8e1b1811f10d6091c00a801d004e09140b9856b0e5a06540538d2b1222245c45e80911a21118e19682da86c70d8c2da85a3228a081c4358015004e17fc89d819509de105c1da858e86c734c408f84631a4e009c4358015031e17c42ff87051a3226347ec836288c7009c4358015031e17e42f8801d0bfe15ac2b287051a3211740538fd9131a237c2318e490dee25121b1c8df06c534664358d19119934c62fc85f10cce047c4358015003a0294697c247048a34aa696c5a1094934ae92e8f2f1d420a247464d298bf217c412382451d2a3a9c1458ef520de3aea693c5b52275348e2d991729a4315bc2d0906c99471e5c4478ca29a3f0fdc48443898666462a0e7c2470496101c0e78717071134761fb91789a3723b49a589529a33230c9a588b891bf059c0b488de88c734640b4846301222292231cda31b42118c3998da89a33229c46f80912581345e68b8d191cbe11dc72d4d1988ca11ac72e4d179b46368422f8da49a231cac8324cd58122367a668c5570eb131ce1ec934898d722643fb8ba4917f16748b6484f802a008c73d80ea8e9f24242e6899a8723243c08f93591ee223c210bc391023e17e42f88247002a007412282171bf637f43a78d1705160a247048d931d223a148378e031c020024702474f8722085c08f8015003a0e5405288bd117e364a10bc11f002a008c075874f042e0fac42783951222047c00a801d048a029463590650e4e3712635c8bd117f024448b484f823e0e4c00e82451a2e0cbc45f8c6b109e36ba635c245048e3a041468e8d0da23a5245fc11f0726345c197824718d622fc1448ea10da23a9a635c247003a091432a925d109f0e5442748bf823e005400e83951a211d3e08f8015004603ac1c985a9040e17e42f88247003a17fc1258245082e248c68b8325080a31cc6688cd5051231ac0fc884e87230e4449146cd85723a0a1c8c11f1a2e24dc08f8247048a22fc1c8832f1a363464093874f0da61b3492e8eef05723a323a7c247048a1d3c74e4d1b823e005400e80a8917f047c00a801d014a346c1ff841f117e023c6358c691f3122fe05f8fad117d346e08f8015003a02941978d190126023c4644d19848e09147978daf0d9236fa688c0a51a22371268bc2471d2e09147418015003a0a240548db29a23091c1228db31e5e1b441974d0d921a031c46e48bf9172031c45f49ff9c3627fa185c30b262e043a685c5990fcd06fe2db81be99eb0fdc6af835a99e710247c34cf1899e1292676c54d19d313042e54ce5834a153c7994ce1821638ca666c409021208c2665d1bd025933262a785c68baf16d426585d6998f3db46fa8c60998b16b46444cc389d6071c29f4cc18a9e47e265fc3d522d531ee15183051f2e31ec16b4cbb8f2e223c99a4cb98a2647cc2874cb7879e16749a44cb5a61208a2659c797111e1bf47c4873c89ff166c0b684fe85a700c4144805d1ee64352162c2c505a60f2a457c297115d32c6167868e995f02dc0248016995b3db4655c3ad043d32a693190188cdf19bc3248600994f3b7c71581251b853296251903d1d1132262c985c691131bf444490708f53132c85282070b6a16842b2856f03ee32242c78f87096a38cc0ab84070f51328e8388d6d017e328633a9046837f16848ba41b5836a06fc0674c9f8c960bf428f8280802f005c7b74439802e10e264ec0171dc90bae00b82ea9937005c8db4c99802e40aa64bc01724f9325600b91428dff005c37f4c91802e4c42373c0170dcd321600b90f89907005c9b24c81802e4b7263ec017262531e600b922298ef005c95b4115802e045263ac01720a1043e00b810e98e7005c71a4c61802e4862341c0170d051a6e00b869a98bf005c8ea4c0b802e3efa340c0170d01200e00b8fc081b3005c06c4771802e4082300c0170c0100a600b802885ab01743b882d4826b04d494c461f80ea117467785428b17049440145878a123f922afc4e1044f1664113445b862602a217ccadd17ea4d2c62042e182664a620fbc1f708b50b5602e91d283ef336c68381f7192a0b5421187310daa1c74170828b05f2161c2af870f03e607e46808ced197e302c6544587851618d4242847108fa35746a484ab1ae6161c88d84ad1939161e3db885523da123c6b8455f851618d463e846d08f231e463b84ab190a157c3c5885723da4e322afc28b091e320c129849118c10be614586350cc2215c42a885d0f161edc3b982f91a0231ac83b870f03e632fa17cc28b00ba00c46a091d3106e0b8c08f8fe285c3341c21181f70daa1d2c2df871d0e62325416a8c9105c233546768b75051e31ac03984c70e1e04fc65481db1d0a157c67042e18b0e162c1708d1f05f24c1c64b8d5c85c3) (ReplayFast.packedGroup 6 0x478407c885710aa2174171878b0f6e1dcc41b825521aa026c15b82b306660fe43e7876d0f8612643ef87ef11160de42078ed1033607840d4807b046a3bac20d852918410b560768cfd05c2370c02e8483024e356c16a4d5180de04cc74242e1808e0b8475c4d4f895a3b426a6c7331dd5352e039804512b13526319828b1d26011490780af1e4e3bdc77f8e7309e6207c794880503be3ecc725819d06c2383c1648f1e9a8b01dc03d83869a87078c0f08e4b195e39ca6a0c4e51fa532ae11982310afa32aa2e7cfd9091a14042c745718b1e14a42e7857083af004c00781d68f63184412987b124cd34f61ef938b0e7d34ee5b08aa517022dfc51c86cf8d9e21c269cc2db1a6f41fc2514d3587a63fd2699c3d51abd34c61e987ed0fde3d943cb85cd03be0842696c3cf23b50b1600282c49a3f0f3c3d74d13800a420a21ec2091f0500f601e843c8c8311d43204cc3800a422a1f1c32107c532c62dd8cc2805711a40154c9d8d0a48ba637c00518dd32660028d1287af0f5c9a34271847e09c25b9c3d91f010afe1fa82be953f0fac64e498398f232624b6c00524a12566002910e830b15b40c2492d800a3c22457c4cf19de38bc106820b08b2033c014844120051eee2678f1c8e170d0437546e5898213145b9461f8b724c7224ac2a326b90f8e0708d4a85d3038416d42e787da2a7a09bc2471d4e091474a82e91d7638b41908133026204dc6e28e111dc20a2402e8d5b121a3bd415c86c91df108961fa840d05c61aa411282e7220e09246838d0504960f2c75d82451d2a10342fc85f10bfe0cac64d83ed06c6254c476889d115d0b9e3548d051a0e17f42fc8249049608941e582e70d4e3bf2180c2491a0e341412583cb083e0f8a173c2471d4e17f42f8801d00461aa41748ebb1c5a047409b8ee10d5a32c477c422592da091c75383010e9e0ba471682e705c6340c1f883d50c3e20bc3f68f650fc2125473a8225045a242224ac301048e3a9c31d806706da43543dd8831092a1b94385474f92da24b43a784959e060c0434883f1075a1c8477a92770d5e1aac24a836711d91d3e202840907aa091c75383f1003a009c4ac8373082639d43f681d11eca0e6c1b1874e92b310144ae492d921e187e18083f11a523b8475d86ad064e0d9c7b188ec86030c0477e83010e5e187c4914301925a0c04498c74b0e6205ca496c5fd0bf24102180cebb0bfa17e41804901a1f612d2470c3d307ee16bc3bf8415024649ea44fc4010622227a466c3d322ad20e61e780da8c9b2384063892a8867140421945678ace45440de91c9095a1502168c3ad0492091416880e105bd187e12382451d463a3c1458ef085a3240420e82d1097a134c09f8f6311ae245447888dd0efe2472168c2d1119a17f42fc8839077a0eec2f884b726a2050c30f864c923707cc0ff853e92030b4446685fd0bf220e4480813f11ae248a480ce330bf200740a184b708ba005400e81bd0155233620e83f1075a04cc09888cc91bf17443a548cd8492091416f8f6301da042c46688ec91af091c122872f1a55233633a8d6d0b3a22347b288cd048e091465f8969122a05cc3998d2a919b32fc9c388f8913b0f842ca9157069e45b2431c4231d4d1d6e1f084150fea1fac498823b1259179e37a86f10bcd1c16476859712a64d6c1ca88d68d9f1e5c150c83f198108ee2a691f880b717c42ff870511da218c02d8952839f0f4c1fb85af23d2105202dc027002a065c9a581cf048a016c83341cf8b2e1b3c4668f6118e61e5c1fb83f3107e24044ac8cc1039e260a02dd34b113a165c1e98203048e08ec122872f072a246c4ac83f324420ccc1b388df0db61fb43f787f30fc218343788797111e1efc15a80b30cda3d847c0803502be09bc8ed91dd05223c2c02d86310eb509be134826f0541218e2f885ff0e0a009c00a81970ba223b41238245129a261c37b816d1ca23954731891d05161cbc73045d190c6159443188ed06c60e3c68f87430b66174468fc59d049209144cf895d1a3e0fcc49b8cbf0db60fa433a92b49a3f4e2c7c24d1b87ee351a68ccd0d1149345e1258245217526563958368931b1364696486390c60e6c1b1486386c60e3c476886307d20d8c46b899512ba248c0d4898d226e02544be498d849609140ad816706d21c044c6486386c60e3c47683d3132a345c2e98d1f11ae218c4844d1792ba24dc45a8d1187e64c8a158c2030fda1fbc3f0879705623c622e9c5b709b216840df87310ba5266e3a185d092e7091c1229005129f1cbc75d494787aa48f439e49458d9a37fa1d1d17907463e8a497c3331f45249e2d78ff291d3165495f48dfa5f2104a464c3d321ae4ba2461c1a324b522f665187ee860b091c1248409060922c62aa8c88915716548b648a98bfa17c48fa46cf91521b3c46648a991be22ac4a348a7873222a4453840107fe0fc445882050b5e254c49b895d127a0f6c14d83330eda1e8c1ce8ff311ad22e62d7835a9163229c201890891530d8c4cd48a799b60f8e66c83e31f310c16084830487c70f8c1238015003a229c74b8289073a02ac6d948a7848a3a0a1f1c3e707c6244446e8015004e0e740c788bd02ca38fa3a4c74920d1227e124824b07ca33641e546cf8d9e230a2ebc5a10bad1b3e0b688b886c721ac00a80271152229c0ca869710d622a41b186cf113d))) (q (q (ReplayFast.packedGroup 6 0x3ffc2e14079890a078451a406f80a214242c3819106be1244246821e806f006c02e863500620194017850d1dfe181c2388a35006e3b7c0378e2b00ee39cc0f080fb1dd61eb4895858680df3ae403789cd02420ada037c11f027a114c70782b906f100de31a803104c500ae11e8065005e014426387530a7207e47528e7300ae01bc03a80ad1c563b4475c84290e1e04e476f8e0f08d200ac0588037146a20149a9909880cb00bc0278e93051e0a2c6e184c71d49013e314804e805f3ae40328ef3005e014e31980811da100be09a8eb900ca3bcc7258cff1a020264752822d1b86026c0178e9300a618a48868d1312b23ea41308ed100f201f470782c108e238ac7398c9f0242077404e409b81323a9409a822d1b860194779828f013508b602381ff21b9026e09a809b0e563bfa04dceb901323a9409a80651de6392c30a87ad0f1a08b404d84711da23ec485c8873215639ca116ce4b0c2a1e2c42b80651cf23bca04cc0651de6392c11f80991d260a2c11682351b860174133804d1c1e09e477f86150f5a1ed43b98d2521a63b7c71588071a9d09e6395813484cf026474980651de60a2c116860b1c96099c77f887d0c29099e09a86250a0e3f62131c0f9010638aa11ace4b007604d475c8047210243dc0ff90e1015612ec48c8eff1c5639cc02b8e0f0c2a02c413e422d81323a4c09a8eb900ca3bcc116809b9b86011c04d422d80ca3bcc02e847109063b4476f848f1dee08b415c82b6845b0194779828b1c9600ec13388370f5a1edc13c84ab095a2d7204cc1351d7201947798cff1a02014c04c91270a0a140404d8dc308e2120c76884a91dbd026e0ff80ab0e1e01d476f84691da102660298eb90bea18a4130813500ca3bcc04c828d1b86405c8ae909281333ae4029862904c233fc131896d0bea3bdc7d48e0f22423bfc09a80651de6392c04c8dc3212607fc387832108aa3b7a04cc60700ba00d4330827b10aa21741b587b70ee609e404d809921a60b8c0ed81dd023e38ac739822d24e904d675c80651de6392c67f8eeb026a370c24282351da2020420d8e9300a644846898eff1d4a181c14690ca883701947798eb9046a3b440408eeb026a370c2428e4b0c160a3c20d90cb1d49106e0328ef3026a370c14782351da2392c77581e3090a3ec41008a34810318d43178ea51df6020444d423580ca3bcc3198e4b1dd604d46e181e3090a00bc75c8cff046a3a4c02991211dfe181c27b886f1f4e0a347398ea500fa256211ac1e3164504d677581351d26106c76880651de618cc24d860b1d721494405885d0cc2196c1458ea51e363bec3578cf9046914960328ef30c66011c40f87531ce5145e76f802b1c55106e77581351d26392c0328ef31d72011c24d841b00ea02a409c8e0f026638ac05880ab0c1600ec11e87531ce60534030851705163a9478d92b910e638c448d451792320e543a890b910ae44b4752449b808e3ae40328ef308da11fc7688edf083701d46e941359dd63ae40328ef3026a11b423f8ed102763b7a09aceeb1d7204d4768813b083504d675c920f1dee18a40238263068e098415780651de618147258633026a3b7c35880af1dfe13dc28b8df888373ae490786291f5239b209ac0651de618cc3148eb91f52383c0238e4b027e04d429280a91c563a94038823f10be39ca1bcc48f1ded0ade2488e0e846b3bdc2478ede80cb019475c409da2023bea032c88100c9020e235858a80cb08d4715861d1c9633fc6808eeb0106370c6848047108a3b4477d842900ca18e404b849119c604fc7078ea5015200d4058823f00e239cc1c3814d1019025e6808cff1a12440a041ceeb046a392c01781e3010638ac30e80970da6124429891291c1e3bec768846f2209025e71580851dbe329c24080591da244a43688f0280b3016404b876f200e40d48808ea5212a3bea041ce4b1dd6078c01782351c56016404280831ce601fc03e8ed11d4a11bc15b8ca701390ade30e84910a62383c8828efa8107392c77581e3005e08d4042819b0402021477582b71d260b8475280830512190c51a921f09023b7a170ce2b00b202143228081243e3b441c38ca708de427a15bc00f010a3bac71591871c1e048415b80830a820e1c32289b7243e050a15bd1870bea190c90f8e6c846b392c11a800f00ee01bc03d80791ce6370c7688ea503ba00bc15b8e931d72428c99888811dd63514237841b203e40ca11acd4d1a0233fc11a8e9306f23b446618ea500a6392c1708dc3005e078c2378eb921464cc4888841ba30e383c02e8cff012e047c093896d1fa23b7a1bccfe719de449a11ace4b046a3a947e78eb8846b3ae46a88dc305120de476884b1095a3bec76f82350262383c3d891131ded0de675c8d511b8600ec1bc841b08de353220dc28921350de60f18d4c85ab18fc75c8d511b860a2411a846b225d0ade75c8d511b860a24018861d001e01dc03d8e731da21ffc77590bd211e3f647258eff09e207740a687b2846b03e47798eb91aa2370c14482350062017430e8cff1a02273448b81271c1e013405b84991fb200a4273858f0b723f9c76888070ede1eb404d8d431dd642f42838e4b0c2a3bfa11ac4811a9903e616a8e0f01f2370c0378eb90262013405440f985aa383c75c813109363bdc358828b0c6a182c0768cfd19fe340402e80310906) (ReplayFast.packedGroup 6 0x91c75385f90be217fc12588ed044a1d3c7cc82cd19360b3c70889531df2094c44e87ad07e61edc1d082770fe618d431d86b480cb3d8c02fc32f004b00942118300804b17fc2f885fd080617e4200802507fe107445a824712ba242449e892301e209a471b405387320d8a01cc3eb02fe213c8cd40378cea3ef2019c5b9263a00cc18a831b0d420bec0898119006e07dc00a824500721b4c36886c9015233bc6678cd3240e31a41448052807300541228cef040e333c07592111a32323201bc04b006e1bec01c86fe806f012c01b85fb00731a0434f40378226046401b803305fe0bdc18a83190ac2138c2dc80390e2e42140e48029261a01440c6850f07de16042c1837d079500e62b080331f76044c08c804b0b7200e484287130c02158427190c705fe0bdc18c8c0b03ee017c2878583215e0e7a02fd055088a47f201cc4e30ac200e486340539dfa384474a8ef90f623b8201ccc0b1f9100ce350804b0b7200cc08680388067138c2b0830900a642e4019915880a70c242b087171fb64212025c4e30ac216e422b92a4807300e438e8eba807300e42b086a109c616e4842853b038600cc256804b00a501664a78dc680970ef41e3926c8073012c2dc856100721c5c1c190848097158427180390e2e16e429d84050d420c1c64783c719dd00e635085b9009600e41de83c7060d00e62dc804b023203b401c856100ba3eec2718059097a12b40569367254a45640cd81d10416163c2c8805f0d8e199434f860080bf371c5c0925715f901762cf915e80b31a842dc804b00a716e46778c8f0965013e10392ea8097138c2b090b9254a499201cc6a1262e0eec1de8cee806f169c4018f6a806742e467d40318cb2024c244402d829a01843a6402b80c202c471e400180563bcc0008ec7005a11f46e184751dbe11e477581ff0e1e3ae2017c4671fbd00b60008ec700563bcc304802d1b8600cc0188eb9005e18b46808cff00563bcc75c828d1d4a0a3c74980391dee1aac7818efb006e0bf48b2800f20fa0dec1bf910d221100e631182cb0bea097c008800f06ba0d6414282f50be60ab428f8fdc80630004763802b1de618240188ed1007219840408eb880730004763802d1b8600cc01581f51de500c60008ec7005a370c0158eb51de500be01580531de500b60188ed1005e3a940158ef300023b1c75c8f1b11063bec70780391dd607fc87b870f005900e60178ea500563bcc2638e4b1d723c6c77d80311da218cc0008ec70ff21fec803881f214e39cc2578e2a805b38ac76f86af005900c675c802f1d4a21cc28d8651257201cc12380011d8e00ac779860911060a0c85c808b1c560dac35180311dd600e47258fb11ce601843ae403f867e469a01cc0430a3200a40a9853e8063022c1718651050638ac43990eb0a66392c739814d00c2220c70780b100023b1c01c842719fe352c8498e93023e08f471e402f80563bcc0008ec70c6a00bc74980451d7202bc9078eff1dee00c47688075027602ac76f81ff00963baa018c0011d8e00bc749802b1de63ae49078ef70062383c0ce87fb200e01143a98e730c6a207c775909321ee04fc28b4031805e3a4c0158ef300623ae40008ec7009e12ec09c8ed11a923baa018c02f1d2600c477b920f1d7100c60178e9300563bcc31a80011d8e1824018865f10ae3ecc0ce8e0f007e3b44027ce2702723ae201fc0011d8e00ac77986350c12221c018c02f1d2601140158ef300023b1c3588eb91dbe04ec09f870f1da202a40188fb3033a383c1648b6f1cfa0972018c06b100a4342017c02b1de60a2c017885700021e3c763402f9f66000401f8ec680571cbc7814001805e00ac77980011b863ae46a8809703f21c3a000c02f00563bcc00091191d250006017802b1de618740288cff1a0200047688fd90a16140c8648e2b00563bcc0008ed11d72190c018921f1dbd00c6017805100563bcc68080011da232f47528eb9051200c485e8eeb090240b49068efa800300c4017802b1de642f4775808508de00041448eb91d4a3f3c322909d1c56487c7398ca703c20b8402c4001805e00ac77990bd1dd611bc02f844900620004739838703c2113a000c0011d4a00ac84e8ef2800300bc0158ef3217a3bac23780310c3a014467f8d010ffe18fc739804f1dbe12442478e0f1fb23bdc82a861104a60ae400087ad05a6114c0ed87b706d6047c09091311c560b8c1179274809f00c4017802b1de642f477587ff0c7e39cc0418e2b00ee0b5201bc89b1d7100ae017802b009e3a4a015c0371d4a00ac6e1805d00ca1cc4781406580ca00bc0288eeb00f239cc7d881f11fb601f41c185e90e223f642dd8503254901760ed8b23072a42e476840378056370c0188065005e143477f860700ba00dc0ed81fd1dd6121483d912c806f3ae40158dc300ba00c4032802f0a1a3bfc3038655006e3bac242912d04f6215c1b587350f16108c7098254806f00dc0158dc3005e014467f8d010a123f642f4806f08e2120c7688edf0a5a1172037c02f00a214243108ef70056370c02e863500ca33fc6808a3500fe01bc248848d02a6383c2b882531da21eb407d81511ce501fe6e1805d0c6a00c4032802f0a1a3bfc3038edf01f21ac46538774806f00ac6e18065005e014400d80371da201ec03f8e7300f23bac284858700de06441af8edf194e)) (q (ReplayFast.packedGroup 6 0x451c40b427d885a10a40d2852684f716ec8ac4279811e07b213bcc5515de4d2c5ff426787f24642131c5a7040e07dc8484261885610b43f34255899640a2129c3e10b81092e2aa9177044e225c2bb87eb1161092603d8fe6848f06441d880bc848b16bc5a240178b7a16a40528245077a0ed47ef8017082d09161038c8b0b1d08f690b85550cad08d626584b4845f27fc5f8422d901220c42ef42258b6a132c2594217842e089450c816d14d508960b2816915a9085e55e8a4f02ce2fba0fed03104a907d62bf84a48013002445741f1801232ba0dac0090369074e004866e83870024663419d80121ea20c8c00909e9033e00480ce802f002400b418d801210e20bfc009153d054e00482ea82a300244c1413d8012325a09dc009192904de00486fe826b0024648411580121b9a087c009190903ee0048c8281f3002464040eb801231f206cc00918f102be0048c768153002408a40a5801231d204ec009021d026e0048c6081330024341409780121a6a041c00918bd02060048c0a80f3002434040778012200a029c00901b100a60048600802b00a4004c00912e6005201dc21904360eb401cc57d1fbd009e25f923e802b0024125803b00f2245402988a519b6005446e85d100ee24741f983f51226243c10b843d0e0900560048079122a014c4528cdb002a0fc41f980390105005600a8f631219005603c891507aa10543f68009048a3a0c75d8cd7007600541248027055e02043f0829b0566243c759840911520c2a040c053114a085c4898009048e3a5c75d836f0e3a0002029c079122a00ec0048249048a0c14029890f07ea020446e82e7121a0a6c9098cd70fde223c7ff80df07d6251439d8910810301e448a803b00120c1448783f500ef083c03c8915001209142ce85d10102247448692131d063dec3f782b910b1014e0048249048a0f441e9890d05ce237201dc8f1001209241228053123a165401d8915114e01dc1f280bf05b219d42918cdb11ba227c06e8391114900ee1028009048e09141fb83d50102243401d88dd1d063a5c65f8415128a0acc3f687ef0eda3d9406f85cd114a0db4041c217122500ee1fb8081121a0f541fb85af00120914741916d082a3fd48ab82b123d234c401d814f0f6502061ea8009048a32fc20a86750fde113494383ed11b9014e00485fd0be2014c48f8079122a17447b1890d0d1e491203cc00904920914453807707ca3d8c16c80bf11ba19d4291405380f2014c48a4079a30a174203bc0090492091485b88a680d70fac7ff40259bc620047ad847d1bd90026012807900ee01ac004891480b7037c2d485bd021632b2004c91f001217f42f88225121e0c4c02d4079804a01dc03580090bfa17c418e891f00b724343479226804b01dc0358009004a02041898915121e0fd402d867500f224541b388dc80b70384124824500fe457416f83e900b50206012807700d600242fe85f10d1e01fc46f891480ff133c06f9296804b01dc03580090bfa17c418b831d084210748c7891f121a243c347802511ba19ec1ef829b19e235b405f905c80ef01ac00485fd0be201dc03f813901020c74210841d0d1e00946784081801201fc09c80830102025a041c06b00ee01fc0418097801201fc0358077027217f42f8868f208e1d2a041c009026604fc2fe85f90be217fc12582d106261a9c3a58e2319360d8a040c249048a0ecc1e0407f91ae01da03cc73123321d2a03bc06b0bf217c43338247048a01ce74a8ef505163a9a035c009063624f403589230012091c1228ea71d2a04dc1458efd0d7e3bd2035c06b0012135436186cb26a2111c3688d2f124501ae035892280df27ac6e78f0d051a3caa035c0090266091c12286530da234aa032c5b30aca266a02fc5bd097100e610383ed1f3100962c085831f310076262923e8013009400e87450012248a011c3330ed90076011806b004a091c00a801d048a3a9c74a89150ca634a41458ef50d7e1b247488e850bb6127a011c0650b2a01ac012824507aa3a5401183151ec623b401c890f07ea45b444e91570dda254c0ad8d16807301ac004c2451d2a091c7538015003a194c6948ee11d223a1476980091d91008e03283d50b2a01ac45a8217064a008c01c83f3082a32fc02f87ee8073091474a8247002a0074489892b049e194c4a080390149017e33a82471d4e0f5400a8245126e017c1b68e751e4e194c4914023842e091c00a801d048a008c47680eb1c222384686864d018e23d432983f30eb610248e380a480cb01ac03288b500de24cc70d894d123a09149bc406f80ca25a40358025116a0c5449d83f51c3625341ea891d081e1fbc4478797048e005400e82451d2a194c8bc8b73014a261c7e288ec80d701940128247002a007412286d100d624740548d2a80d7009436a86cb0d861b443548247048a01ac76b8ed91db63a747448e290c6a182c34a865c80d722d4260897c80cb01942e891850049019603288b500e601ac47c88c7002a00740138565014e25844b381d301224b7a035c06f0b4600942db806b10ed01ce8c0802480df019401288b511ca231c00a801d004e460405389610ad602440c892c112c501ae268802480cb460c012c025133d017e6818e95227e3be2012c0251262017c01288b500ca175c14b84c51dc234a448a8ee11a52091474a8d071a0a) (q (ReplayFast.packedGroup 6 0x2f7450388b90f4e1f340788393177230641338b7e883b2c1c00e8b4880fb46847ee807d0c35106e7c28f7d24250ffe0ea8e6887df1d1c2eb43cda672225a1e3c03501910f062b5899a8777034c08743b187ce341c7c6424984921b5a1aec06101e60ac63cb82b085ff1fbc41742b180720f842ce86fd0426053401a90fe855b0c64130c7451d7501762b5805c80730d7401c82ad12de0f4c13082ff0562263c7dd8561127e0fd48ab815b09c60ab44b782ff11561bb486342b184c200e4156896f07a60bfc15888d9254624fc1fa915702da0e6c4aa426184c2242a156c2ad04c2242c90d835d932e0ec401c82ff0b2e080c216842b06ba1772156c2ff055a23642ac897e855b0eec01c88d9055a263a1ddc2ff0072165c216842b04061774130890b07620ed6104828284c30bfc2d780390b2e080c216842b07c215ec3f482610f3e225c41f82131ef21cfc2e480bf033219d425e8fe9131d0ece10980bf0e7e19d47f443b185fe16b44cb43a78e2a1c4c01442b185fe00e42aa82b0872302fc1c3c67519e10dfe2de810b099e12e21bdc3d325190b362b182278b4a0b3201cc227007226720f8c4030b7607c42fb437987da0374110436f98d64daa01cc03911dd0db622c835f81a6039400a403980720d7c1b688d90aaa263a1b6c8d90a9e098c4cb43638cf634f21afc03906be263c2a9897e86bf48744b7821d079a1654216842b06be08142d783f7102a1fb4207435f843a0eb41af91c712150d7e4cb835d8a9a25fa081c69701be16a48ca817102050c2e1f38403061320cc2de80171ed90c0633a8f7a816f02dc10092b10082005216ac5bb09c6169c1038f6d077a163a00bc111002d0a0e0fb8cee83e307c47ef41c38e8a0c7c70b40398072265c113899d11de070c45b828300b6242a0e1c2d50ac2138c2d48227133a165410381c312de0a0c48585bb23be257c1f9894718c63dec37689a10cea143c13981f72151070e180890b0b76070a180c2270506267216ac98f05aa1bdc4aa8301073225ba180d1bb07d6089c4ce8283121639f446c830706023ffc45b430789d6071c0bb90b48603089c4ce82831216109c21483010fe62044963897e860320bc7af893f12be027487e42d5931e089c4ce8595084e10b427d88231126089c4ce8595201a3d8c49c423599de0024106820b19be041c11a42838b5e0a0a01cc03911dd091e0248caa8207087c1d68049046206e4123810e8093040c07e8014807300e417f85ad00920a0e10283088093012490e82ff0b5a0a0c18088fa8507060410e9195060d012617f85ad06160a0c4818e7d232a25241ed804906522592024c59500910a0e17f830b0b5a3d8c73e919505aa109c1ae82830dee33747ba8cf686bb250c19488f685ab1654216842b19d60b542ee884912520e9c3fb92128653100c057430b85fe08142d68309885610b42ca85dc860f46ac1d780d3141e043c00a83ad0ada4ac41184305881202741184283884e10b421585990dee0a0a01cc03911b10bae16c84070b4e08c40e28191048e0bf216cc103238900e618281a50072236c0d488e3080e0ca201cc2ff0b5a0c1416c81a5035200e417583018b2a0f5402442eb833623ec4ab84071d0d06361808fd2809310b42158ff5074e177201cc3e7034a066c01c84170b4e0bac48140398336069401c918f031900e61f381890092240c10f8403007106360ad819b034a06a42d6818d0c36228c675884104fe09e4479418d83360c1c0c6937f12050c1e00d807b060e06541c5895a860f109c2148ebd0a123b32182c2ff085210b42d685270ec62104675430189ce029217fc22713390bf603b87fc85ef1d2c14b42cf82060b3a133c29b04cd070e1f3840303850bd603a8feb0a850bae201803917990b66113899d0b5a1664216842905aa33144aa883d104e149c0d4838f12bd089e2eb8747044e25ba169c56502e50b463a385d4859f03f403b8696859b4244271820d04160adc0e0845922b10ade04080150882144211ac4410029089e11a8d21046a089c46c82b70b4213648d8899712fe0b6448542b78b6e168426c903f04fa151c17a88ee84fb15ac0054227885a09f434b8fff02b60fac46282b70a8e15ac11388ce856f09f42d1811f056d09f62d19153115a168c26991b1059a26147ff827d075a441c48142cd80b6168c26991b11ffe0fac2cc82cd04fa0b5447b42cd920a34744a54235846a1d0c834423582e621ac46c854705a608d447f827d0aca25da11ac8b70a8e0b3c2da886b0986024416882cd102602fc3c3812d01da132c3d58235014e36e2169c2cf116e21ac0b982eb0b4208242da81f70b1e06742a3856b05a6130c17b88bb11820bee1e983f5117a1052169c2d312e90bde2a384cb0b42024416680bf0f56442c8128db885eb0ac44c742eb8b4208242da82390236485411a86a51d5a14dc0fb858e85c3485487d8234859f21ac4bc88d305c2241c0b9856b033a0b3a170c1730a8e159413e8990859f2624167855711a50b662a8827c85ab109c21691770dee406a169c8e70562232a168c4270852024424342cf91d6234c1588988859b02442138429025e121c4078782856f41b445040a7808e01d4053427d8b6209f471289b2856705c408a42b1884e10b42cd81670bca4ba2156c59d084e10b40b385e5242d0a1633a86268507) (ReplayFast.packedGroup 6 0x18aa24dc9a90a22391206ac49b01aa0052288c9bf138a26d40b289e28a1b16bc9bb450b8afe436a125c9bb140a27a40b489bb140a092c4f445078d1a1a14014449b8936005213dc56104f5141666585ca80ab02b402a45039eaa19043b08f48877f1d2c93f83bf24e513ee8bb8a7889eb029427590c91d6113be22b87150a81135e2ac855518811346274853e898f05a412544bb8b9646f409744af8aa6172a1d3c4e3026e0e9c254c43f1e45126e3b880bc892b13a437544919132123e3fb925886ef0f3c7f740e383820dda068c0d101c512262608ee0890f18f42e4442184d20dd21ddc4e30b4a06121bbc1b7002904568e383b7239206f408881150566469a1a4c5af0ed222e2168ca7f0aaa3142163ca7d0aaa313a133c7c7079e0fd414d834926bd038e0718014844b023c0f5402f836605c401742138ade0b42089c3d90425003e089886b001d044e0898c59044a0f54503859504ce365c02e84211fdd099e7dd8c59044a0f540078a070b2a119c16384391b2e3fbc13384c116710b1e50382c706ee005c1dd42c79ec60ddc575839b058d11f61f6933288cf1d2c91a43bb95d616543c08bb8858f0f5420a87ef0f2e41c405f8f7b0cea09cc628934b17f90926068857f022a043c0ac40178b7a46542d480171c660eec6564225986a044e1ce800e80730b0416383ca801f281c130846700722ee402e92130fde1e5c9158aeb011a0984007846700722ee42da8a0700ba484c3f7888f0226316c1e0822518a219d423e4225899616d498e86a10e860924112411380ba484c3f987650fde223c33d8d47201616643768c510ad6044c34886b30986311a089c4cb044a485403d811300ee431c28a8441033d11f62cc936a88cf02341308f6315d6328c161c7ef07410afe0ac801480bb0fdc5a540399f76003e130808d08ce00e45ee82c3105e0bec3f687cb17720a6c2da83f509ae168402e800f03ee2bac1708207017e3d742c782bf0d2219d4178849f01da3f6425a85ed21f6006c27742c385f616dc1fa84d70b4201740ce8adf0b3232fc33a849f094a2dbc02690531202485201cc46704c2023401c8bdd0872281c17d847d15d60b0c5dc447d940e20bc3f687cb1eca132c2da8439176e2d2414d80f106b60bc42b98691197e3d7465042c3905e1fbc3e3829b1a8e19ec42881c30b3210f4161403988ce281c046803917b62e1c914819d156911c633f8865089d119e5ee8261011a0bec01c808d04c2132c50384670cea4b0c5754467887a2d2a01cc261011a0bec046819d15d500b601c802c805700e4015426f807209ba22ec039111109c601c827088ab00e43aa400d80720032229c0390ebd114601c874c889f00e440c444d8072206a223c0391095111601c8750858702fc5a082c3163910f61ea80f1219910e61fb83f5162109861308c3487af024496a42e1a08e18843d5400f8b6a003c92382e08763059c386426187de02320fec7472579067e71884e7015102365038261033e02340fe92a705ed07f60468a7b033e30c45038e1b17f60f545ec83f5081e1fbc3cb81fd15ce0aa62ce914a83fb02340cf8a0717b2098417b85bd18620f5453d83f51c362fec20787ef04120e8c62685a727122ed414d84cd038619d47de849f01ca07dc21f90a91a82063406c8e308387223c9b5900b0aea0f5a046ca7f0386098415483b103fa0232214c315092907f62108a06811b281c21492a70b2a0f545ee83f5105e0a6c2d4916d1fde3dec3f687ef0fe61fd42bc86750cfa1f1c3c287eb0fc23ef42e586e3017e15548e8812f057602341a581fc885310a47e38bb888532f7441787f50fd610a2216c59506c50ec61548a0718b6109c631437787ea2f721aac0e9252a129c184c1f720a90aa60cf8c3484a30dcc148409d813a0aa20e1ca7f033e098450381c31f7630d45ee882f0fea316c3f584c50851070e53f819f140e098412881c2853b0fd4639425195d63eec1f0859504a22f741fa882f22ae3dec3f781670cea1e5c62892b31c1509468e6825120e2485c05f932f185109462ca8797107e10742e341c395d63eec2ca8bb917ba1e7461a419f98b2067c7dd8260834f3eb4419904301a604d4182419f84c229fc50383990612067c7b181a7098a130462241a795d62ff43928428833f0c24503839903860e4c01c859513262f745758bfd16fe306410183e110e2059404783f904d20ccc3ca879b0f3244dc9aa87e10fb61efc3eb81a7033e094414e829f06ee0a541aa875f0c62179a184ca0708060ec45dc842d07ce0c22216caeb2452316a1d8c4030e8a0ec4503839917ba2bac5dc8bfd07c248ac063829b0f361f2415d824f16fd10ae134808f052110a62e584278ab2311a212c745063e1092130cc59140e2d2c130877b08431304623426184c230d220ec5591841099e1ea8266855b2384643426797ba33d461a426198b229fc1308267055a281c1c9859518b630642628a9a84cf281c13085951b2e099c5a4841d098a0f947b183110b922a4c20ccf9f107d099e3a2914108a2109a130ca0704c210845a54261940e10641338260883328ac5888af7011e1d141c98dc527022c92130ca7f04c20c7c2138bdd15d62dfc5dc80f1011e1062213cd9714562a4c58391c10ab22ce21a0c0e90c4d0b167cb82d718f60d04162442197ba185c62d4267a712)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15a400080ad07320e4c2b080b91ec646d40c988631dea3714726828d09ba28e2198ca210aaa2b8a181cfb516c22a9442d938f1f69096626284c10dca29c45e892e5181d085e0008399073a02e47b18043015a064c7768dc51c9a4e44049821681731cc4000839d00020964200831107320a8c3a283e5015a12341c9871d0e5e3eec05c833100b20c0c85c92d6866307dc37285951dba0cc47e640b9895a16e405c858d0a750cc676a8ce71b723b5c1e5848506622d8c51a923115e9123674d85ef0c9611e61c9871d1fb64ab212cc001073a096216ec4c1189509660008745051e02b41c991b500b207dc16e80ad04b2082467793911b762dd40488a3885bb02b426284c10dca29c40478c691b7633bc2aa8c3e85af0e74000428f8846000212cc59515fa0d245ac4195947229cc0498a4b1b962972010c021248e06520aac2dd0c460b5a05cc5b9017207dc1e540b98dd214ec29f845902a901a624284791bb900062468043000202e4034825913e6123403489f71ec627044f884bf0aa608f47768569136109660348f6309e6151c2b484af0b9620fc3cb851e800301a44fc851700020cf424680690952133412c866509e615a40568ee11d2a3bd46e284c1051e2d9a279c48d00d200041cd84f28a3f30bc569921714d1145e246923489e72a84776448d80020e6c24644eb91623ebc90b448d91fa123400044af898a1304612449387d23e2a05cc00124020cf425440a98a4a02a2034c001092612bc05c8069067a15a425480ad04b219946e28e951dea0a3c4e840b9817215a405644af89263d8c03485610ad226ec4e38a05047a282c255c4bf140112a62dc81510933036422b8120892700041cd800100d2124c24c449ba42e2812249c1f7015a02e468284931dd9126603485bf0e9634147768d07092733bc4d4448f87e60fd44ed448d815a02e21d3c703095101a61d380010e0201a42b0833d09c63c8c21f804b02a101a603483a6877f1d2c02143a7877e000419e83a724020c5404b8c9d0052198c73243a79ec6123424782ad07a600041d3838f082a119e1f98b2a874f0e9c3fa87eb055a2d3c59f855318850efe246848f055a0f4c24984670fde1e5c3458001091e13341df4493a0222c5a246c4931f8e124c000838f2046000424783d30d16133486b83bf8b2e0fa42df8e0b1ec202fc0ad84a50946449c1df8e0706d212347ba44939f76119e2df8466891f123c7b1849315ba2a64260877a892721243fb8f631f7620bc55c448f9ec62b7457284c1095d12263f7901088db2fe49738a5488b7165c2c98aca874f2b941568b44844f15849be85610e2a0e9a073c44101ce128a0c7cc2f17da4cac5694121899a12ca000c0010b7204840c784e30b4a1a2c2668fbd093e07dc68290a8831f3d8c0128001024213347b1848905f1048600085b91ec6048427185610096169434584cd25ea07dc220843f044e14940c781510df6431a16dc48f109104860008f630242116c0128569099a0b6c23684c11d6e3b5216dc68b0ad216e4266859505f2130476a8553168a0b6c990938488b73d8c01280011ec6116a236cc1f1592118e9a58be688b7116c6178bed26962b4a22dc2f9098213343458fc705b6154c44842db85f213042ca8bf917ae2b941fa88cd22da0d3c36d8e89017e2722012c02514090486398812083832d1459084c7146106de0738d3882433d8c000849b099a048428b82f8832f073402241218326391476a84c1042d0006000806991fa010e0fb8d0519dd00964e3934b13d1000647e80010ad200947b18eed0086154c5024043938627ec9a589e0804b00042b4806911fa00040ed85b91ec613bc01293670a8214f428384eb1dda39d47698043032e393438d87211e023bd427b846d0c663ca2021c0e70a324aaa012c06909de23f400081db0b723d8c28d845903ee010c0128eed036e46b429287130a0e3be4090849309323b8476484c1098a183c2ae8bf326962b6a090ce11024238b4256802109463b84893812705b6116c6e2412182423aec6e2845b065906de0cb80d525320802012c00111fa01a402181f708b213bc0ed85b90a36011465885250e2606dc24984992392141c2588c9d00521c8438d86030c563c9416480251e823cf47a384f30ab906de2778459008a32c43898507254606dc25184ad239106de8938462808b029406a404389de039c0db87170e26141c0e08eed0a3238447168ec9094604842558dc51dfa1c84021804525a23bd47268e951d4e18bc1458fca8383141c07384ad0962128c64e8443005106de07385b90a1614fc28f84e90886141c01484a509563272034cf63000223f40348ed31dda06dc0f98dc4836f11bc17c4069838206dc294819701aa39342568ee1098201a2294c0e71c2207cc6e28121024e38b42568ee0891b1234023924f1dc1149610592ba8a3f142c29f84a709d2141a28cc04700a20802116cb450b9a30ba034cbf515ba05b462040019ec6064c2df8525073e0dac7b181930b7e146c294871700021d2c726821709823b8428c8e750a3e3b4c11680688a533d8c1cf91cf032616fc3a58eed1c9a2a8410b84c10aa615643bd8a288a4b14443a58e4c8a3f34140fb8529095a124c7168e1102424af228ccd0503ee14cc2958ed3091a3b2423292bc8a2f154c2ac8a788937064c24d425b84b6) (ReplayFast.packedGroup 6 0xfcc7bd84a10b4a11b456044a794aa16a4250c67513d23ef45fa80bf0ab2024426084ba889f136c070868b1a6e0f8a202c4db01be051a15bc59d26e20d9c9a086da836b169415b4175836a05d4067438789b64dba15fc0a303f20afa1aecf151f863c7c70e8f43270637620e1c1c317fd0d2e83184a68387070c18e8bbb0696070c8c78aef06ba22545c0435d83860c5c5ef434b83860c8c62e41c3838630da19ad15d0a76141a187c5a51fd2412c25042bd8356459c52f41c383862ffa155c3f7105e1fb43f78f6504560d74114429387ee106a0e1c2931ec60a4c18981c307ea2f7a0e1c3a10fde223c3cb81c305261d2c577836716e619d474a907f099e4312149c2931f76070c19342938fba0aac1e783130c621fbc8bc8f6301c2223c577829318a90aae3ee83cf082a1fbc447917703861d2c15e820701be16a41558af90c6a2d0c64c91ff19de133c59d864b094e3722155c1c3064e0af42d480df066a1014267810d00fe1284885904b0d1e12e425b82ab25720c3a19ac1c3064e0af42d480df099e043403f84a120963c7431542bd98ba1f741e784150fde223c8bb8797099e2bbc20d8d6d20e22ebc33a9288852716941c38d6c84db16a431d41c397fe30dc0e182090636136c190826d17120fd48bc8baf0b4a042c2de853b23661ae406c843f093d09b65c083d50636093c31887ef0f8e223c8bb865b05364bec15e80bf0cea09cc62a41c3986e0c6c19083d50fba09b45a98af9040a2d5c14d91790c622de43f687ef0b4a1f843e3888f03860e4433a834b00fe3de4551426d86422eec3ee917906360c841ea86310fe61efc3f787c70fda1f2c26d86a9023e093c32d829b25f6070c05f86750cf219f4652826d052609cc5a14293840a18649af833509922084227426d84da0bb431782928cb70c6c5ef465583861fba328c0690ca105661d7815880d31954034845c8cab11cc23f84811bc107867228e3b03c23672328cddf1bd118d631a8b088c9f2c2431a8b1e83af075c82f444580c6111407b45458b72038c2a2402d805a43ba326c7e508a90cfe18d86a110fd05d619f81750fb1192e78f886c8c7f101c16c82310c7e051a322cb5f06662d92075c10d0b7203aa321cbdf183609a45c0463f838a033a31dc61d0d7903ae3dd858f09d203aa31cc10b0b7a133c25c82d70969072e08490fd0b7a08e426784b90396240231ac24f15f118ce22084a0894f40f48c984a687233e741c882ba8c6340445ef462d867a074a315cc5917fe18963dc8c1a8c3b16e406f8207099e31fa0a0c61d01460502311c24f16c917ee18982a30bf5188608380148c3b441c67083b9036606e4087805322e10506670810b036606e402981408c230f4c30845fb98ca17ea152c0a10029090e15291708483090412187e08c371d145ad4615815a4cf227fc6f709fd184e1f08cb283230fac90581770322087a308d0d72655183e269810b028d11767a78f5908f637aa17eca1714c205b452642eb82020052011c3db0045061e0a6845c81fb16546724049830e012206bc0ed0589026e19983f880ef0b6417580fd01360bf403b83af01ae064409a87d88c171bdc8d746098b5a3322210c3f517490fe61fc84208c0f147c5d24479961611e459546058a9e3fd22fdc4090bf5180e1d18c5087530f3c1278f9d07520d42300cc070bfa2daa2ffc1a503d517f60d48224884b100c2124445888a1df22fdc109261e33322fccbcb166e17de1fe8ce48beb12fc2e545f38b2a351a2f8c5ef0fdd177e1e985970b5e0fdc2ef8ff48bdf223c21d45e787a2494a2f2c4c5237d170e2d7801c85cf0e4c08241899302172a0aac3ed054603740aa417985460b9a082c6a1063604342e140ff831205e407f810500290b16202820707da0a8c06e8313058a30ea2efc3d30aa2479a2eac84d154d17461e88a888b8713548ce45a7821a1a848ce458b87f2467a2c3c4c5079a10ea10bc2170b8d15e62ac8bd2842f16bc2ac82168aeb28c42ac8b3e8ae31a2492a456389ae29cc2a98a788abb2a142aa8c5686f70fec1bd42b382fa0aca018c4c3006115462cb8d3085af14bc16b428f851e193a29fc549198914ee39b8d408a73152c43a446787ee119a298c001001d00f6309803c8173047c05c426f848209ba296c3e1197514ae1fb928a8a530f848f444dd83b6137228fc3f507ee2c5a28bc5971a6914360b2870c8a0b036478e44f38f120032257c3690cea4892254c0910a09123613f86f888f30f44910446da29611b2123c16717d108ce1e89010819716ec183824701ae032c02480830465091e2dd8307030e091c04180490179061e1f58187043102f67b683b901790b5e82781d284970f6c0ec40598e3a1cc429f4001800201648a082d70496000402c84e30ac2012c1c985b908020c44151871d08f249b429d84b10bdd12162ac8a00859b16e40fb82cc80b300041ce80590086092e05c80010732092a147c08b070a0e0c2a040598172000414780ad13a20e4c8da805886071ce4848428d897e1432140c28122ca191436c42598f26373210bcff3182101c6038807522b107262dc82cc832b13a40ca403f839200fa0cac7190e1502e600080b92282085c3998195099a00040ca831f01721a2c36f4195851a085c2b48001015a0e641c9856101723d8c8da819504b24b24181428d842e)) (q (ReplayFast.packedGroup 6 0x7c410f40d5985a18ac61940898112006c06a812fa1c629a206ac0890036035202fc4db041216f429d805e81ab082409784db0732042c2de805f096a1a4429d8445185e035490b8795071e1f2c603858b16d504be10490e3021616f4267863900be12d482786490d4e19c4097833509264312097c4cf00be30e406a843b0cf6225c2918767017e485c1878c2e81ab438c5d140b5812213040974089803608fc212848d016a003c8fc883f0f2e022424d89ba8113165c8fc883f0f2e223c420827f0c9621242d682030c7629a446a8a7907c241c437e873d0e7e138468580350182058437986ef0cee0e2c3e8848b14ba28e4226845304e2022407781ad08961d5a05ac425091a165c00791f9107e210c4208797111e204413f864b016a26ec1f090710e7e02fc33a928314e610d40188a38816b165c212848d001e47e441f8797111e210413f85f50c96210c40887850b5a16942de820304120f8483886fd0e7a1cfc05f803502ba1bb433a8677250612940fb8435088210fc2e78fd3031a055c26f85dd016a1f8c24587770192195c06a805708a625ec01889208caf24d45d5845301de0f5a325ca851872282c1c58635983a17f45c145f5a38610ec505448d88e2003a212c209050600042128bbd1766275c52384c5047910962128a85245226ea212c4251416281421d8fa1146510969148c5705ba08f211fc597003608fc246800f07c217d48fc883f0f2e223c838873f017e19d413986350c761094534463ba3f2210413f91d7185e28145bd838b0bfa305231aca4723ae2eca2fac5bf0a9e153451f85f5084a31b22fac68b099a16f410482a78a76039c15391b2891b003c2d68037091a470450291d7137512362a7854914f100de1ee85970b4a11c48fc883f0f2e223c78c873f017e00da238c54f0a9a29ca153c1f7031908fe00d82090506000411f8a4713ae2eac5d984c1047908fe10482830ac608fc4dd8a732386130432b423f847e28045028a3302ce1e6424689d0847f470c3cb883f096e0e64613417b8c1a11c200dc01b02f62f0202fc10b00bd006e00d81b9047e05ec00d805b158108fe0bd801b054e08fc52a8bf923ae2ff211fc5bd0216133c25a84b90c920f4c1048335047d17ce41f83e38ab2171a153c17b081a473c1cf41b181c21a2c4e483e282f7006c0dc801b054e05ec0358ab882f70a9c2f985f482af06c40bd8157218d17d61c78a4b178a18145ee453b8d3a14ec06c8079087e4bd22f9c2a70412473c81181f719de292c4648bd687f3492c1fc45718aa617d22a1c5590be913de19884f71a8e284227bc3310aaa351c55542ed87a6165c1fa82ed22da23347fa84f71482351c53b42ed8b2e0fd427585170a9e0b1c6a38bac854f0bb400d80e10412042c2de84cf097212d43248335088a18e482786a709460a9c249c4931fb11116070868b0642128c2b8854302890bb600d82ed0373042c2de929319c206e426784b521f612e2176c01b00d6006c176844515620fd42f98af0888b042c9798ab10d2220bc3f687cb071e2b1c2c58aa485db0f5411fc5bd02160fd408f82230412133c25c869105da165c1fa829b105e23343f687ef0f9618d43cb90591c1602c401a823e85e307dc00442ed882a23343fa87eb148e33040b38bb305062ee211fc2ed05e208fc22246358406053c3f0461987e6165c1e980da83b30cac2df92ae8037076400d839b178107660ec85310c3227a41fa8ff109822fd20ecc1d90c3227a20ecc61903b2005c00d41d9881a076480887ef0f2e2b048e18b948c330e6c00d448f89822b7200dc48f1376006c2478a4b07ea131430c86319fe214c230cc3f50be6291a247c01b0c3218c44ec848f13a614c4302838f13b5123e2ca8d47071e123a318c59507ea20bc6a387f50fd6182429889d68c3318c431a85310c0a18645e246358c62006c2168b8a8c63006c262842d0d52103410483f5105e3fc43fa800f0a621fac1958c430b7e1d2c6338d3f19dd11b694a827f1efd0db6380930c83a71334052836d236612d434381d28037006c236838f14a911b6236801b0c330e3c5e044a78ce61822236c01b0b2a16fc41787f50fd618248e7808c8037006c542801b183a006c5f085bf081a1d2c30285310656282c9668b828037006c52e9023003611b41ea85950b7e3dec20986750fde1fd43cb87eb0c12023430485311736129c4f746058b5a0fcc1ea85950c09006e236801b14960fcc2ca85bf1ebe3dec3f787f50cea1e5c3f58609011a18242988b8b13be129e30c91bb060e13341b6401b88da129c1f983d50b2a48844a387ef0fea1bb43cb87c70fd63dec33a85951376006c51191c30db6291c05f853104e6430c53c401b80364e24523401b93760f542df829b099a46ec2d48fbd017e034c15d824d02a6006c1b6808d1fe218be2608a72894f16547af87f50fd6182429884a713ae2eac4e78ce8894f16fc2ca8f5f0fea1fac304808d0fde1e5c1f984a70c32271c4648a050c5716942964619a03212ee56e84b78ab233a2253c5bf0b2a3d7c3fa87eb0c1202341f98f7b0cea46ec0c58307096e26a425344b78b7e16547af87f50fd618240468307031646ec1f98f7b0cea12842aa84a78b9612f41b6c5a90b7602947de836d096912862b18ce9188111b65f28c0107e63dec25383d52442165452a87ef0f2e) (ReplayFast.packedGroup 6 0x13ac2ca80cf0876223444b8f650ece1fac37e85c702b6077c1b6822c842f085c5428217019e0b445a7859518b6153c774838f18390b4610b80cf169e16bc578859509d6315c2d2852d0be6312a10bc217148e033c51885af004e29ca10bc14b042e0b445dc854f0b2a3ba41c78b9a85a3085c0a585af0b2a10ec44b87eb0c120b442e34217829616bc10b8ab10b2a13ac5d985a509c6158430989cf201d085e0a5838b0b5e10941b682a502b6165c19e87950f2e3d9441f8216884b16bc21d888d112e3d943f58927116230520a5c0cf0b2a02e46cb8b0b0876009c44b87eb0c122ce205cc0cf0b2a052c05c441d8b5e177c1fb8c1d0bce2aba1dfc46724250eee1fb83fb14ad0e9e141800e815316e40544345a64e20fa19ec3dd0b2e0842067c3471f760cc200ac5a5020e0404067863300290cc61cc838f00e20cc419e8345003615342d68a5906bb0f540d5c1ab0a550d16198801114610cf6534833180e2058c00885950c1221243fb882f05d62cda17fca27245a295a175c5950bed0b462138a7e858f463c00742a59562009c56e423d8b2e164c5724235899a16e40908f5d08ae061603c8fbc82af028c1524071873201c20a5cb4f14622a642ba814b046a2d120a5d21702ce13ac11e87990f3e15dc25e8823113213f421d8d6d086a2c2c33a90c481732d3c4e58a9924522c2a038c0b902c601c40a58c35001e136c16387010b4a1b1400d8547106a055c16890c1030a163429d84b3236601ec17542d185a20bb613682fe85a328742ac8ad6858f006c1cd82d084db1e5c447907125fe35b20ccc5b9067a138c2b085a500960e9c03c802901b2214a0bfc5a900fe037c8b7414b8172058c038817f073606640a5856283330ff42d7939282ff02e4038817f0b2a052c1cd81988297133419e82350506012c000814a833313342d782ed1542171c41f8797185e2e8c5698a3314d105fe0b183fd03161654266839b0b7216a455091eb160605fc07691a480e302e40b1801100e2003c59883d50b2a0fd44178cbf22da1fbc3fa86750f2e1fac03f8a931c1602fc1398b411b2e06620d8c4db036101c605c833d04da1c042b0883502ae01c42668283046a012c0a5c07924d501c61f485310d16453407083210ee2136c94f8071029509b60088163166e09b4163882e85db06c429842c78fde1e5c54c8b451ec2059c1cd8a3084db07dc136882f0fea1fac15d839b0ac50aee2e589cb030f130459f415d9fea145c2e840b9802202e4007815d18662d240c38ae90bbe0e6c53e418787aa16543628e7d058e41820aec0b9001e058c0088b4b186a05741cd859507fa006c2d7811f030e0abc15d85df11a20aaa15dca1d0aaa3dec0778ade830f0ff41ea84150fda3d942e685af04561fbc3cb801b057613c417685df11a2061a176cd4715590aee17684f682bb0ff40ae4271883a298a0aec15d1ef502e60088163017230e45a7827105750bbe2d787f50fd6157467542bb85760eec2d7882f15e214a462b42bb8b7e0efc2d783f5272620bc19885510a5229da138c25d00020cac66d83448173058c00882ef07360d742d785bf077e0aec29880b904ba109413884bf0ef510962d7882f003614a49ca441f8aa6286215dc3f506ba16bc20f81f7068a16541ea82bb248212fc138c27115a9107e2c993930aaa154c6a38a3e868b16fc136874b06890d761ae83bb168a20bc3fa87eb0ae22cfa1aec5bf0e960d1412e8235168a20bc3f78a3116ee2a621a2c00124910bbe1a282ee846b1c0427185610b4a143c0fb843504690d1626785bf0e963b84183c4bf184d09761f5825d0d7909b61f5826c85df00440b18b370b2a27e415dc4c50691097e2cb83fd0b5e3ccc8f585c700c203cc41f888f04bd09c64b882930555097e7c282b084bb16a40fb861c82c7058c5e042539a561cbc329412b898a04aa11fcd332459058e1cd8162843f12fc8a7418780c2061c1084163978200445258b170af21654774838f1789057633a807e825706ac21840ef8cea4572039c4bf1619006e2ca8eae8023004400d83991781006e008801b1795004600890e300e5022613a82ee80fb165c095401180220e74039c08900362fb2008c089002201cc7b18531041216f42d681f717ea01f42a685cb107e1e5c60089511582165437e82530cee2954101807d0b9627a4421878504ba3f4c26f821f047e058c0ae80c101de19342ee425d958208f45fc423f80fa268a039c08900362fb4008830b00e616f497b80ed17ea087e2ac807d095227a203ec4bf0982279a039c9ad14a628ec9148a128023006c0448bed0c36006c0448bed07261d14201820900fa087c5b0801100e5087e3a28fc3015a194c5b04011849a097412f835d0022004c2f6841f068a00142f5825e8257131409541f18b2a131412985c90cea20fc41d92aa81130e6c04441ad8a9a1712046c5490a9a307a044c01b01120234871806b15a50236044801b073202345344153814a4bca046c3990b7e2b4c8dd81ad02a6023419e830703a716ec0e9415393f24e242ca8609107e223c5d1829b07be403439f86ed0cea210c408883f0f8e16a48dd85bd099a127c7de8435017e034c15d824d02a6045c25a8449258e309a0d6c9f9187206b4000818b174630bc2aa8586835b27e42ca800f0a9e1824420827f071e18020b0c5a9179a))) (q (q (ReplayFast.packedGroup 6 0x169a016c0f3005905be0c7816f01fa16fc3a58043186a1534613418f81fa063c17885970b5e171c41f888f0f2e02e42d2824b1faa02fc8ad8cf0827716142c6813a85e305bc569418f819e2cdc0b7c0fd02de063c1df82f118b5063e0c782ff083a2eac25f877e883b063c14982fe877f153462542ff88622ac20c7c16f01fa033c0c781f7167a15340e48b48831f05bc07e80cf0b7e0d7415b818f0e96010c59f854d00b90ade0678b0a831f165c6a3416f81fa063c2ca84f10b5e171c42487f7107e1e5c1fb8f332372076c42682ff00c202e42ea89251ec2382c01a814d02de02c4279418f831e033c59f418f819e224425f8b4e81fb03f4617818f01fa154c613418f81fa116c05c80cf031d073e554841d157503f61df8427039e109c07e934b07ee081415b839518290ade1e982b681fb109c05c80fd17f1109e5588ae5084e02e456042b786660ada218c5f11099109e334884c877f033c1df8182884b147c466816d168910766878a9c87c72c649a58b2e831f3d5c2e3883f0f2e063a1dfc0cf06ba4d2c5a2435d819e2a6217fc3f70b5e0f3c7fa418381722c82067c0cf03720bfc10483a682b315b42d282090b7606f4271853d210e089c39c8534819f005c0ac82ff03060d741df80cf09820e2c1ce83d9173a4a9c13684891709033e1ce83bf0b2e16b40c185c9107e223c3cb883d04060d7417f85a502b21aa405c856d04963f540608d6d0e7a184c30684df019d0efe558835d873a060c1ae84c115ba309c1ddc59719510e2e953801086bb060c2d691bf15a616b419ec595067319cc2e44183873a06e417f80b903050c16116823a83b309b43f741838b2a16944e389e9030606ce11d8a00830715b441f81830c2627bc2c28f76830721243fb87bd13f105660dc8fbb073a0762087c183088207ba04ec3f50a2d00ee5b68bfc8027004c0be80b7007500be8ca802f03660274087402f88120c147ef8171005e16140ac42ff802e0bfc19c85970716486c7dd833d06ba30ba1c5c33905fe0cf46288bb30b5a46fc1b6c4c118810d765d9879d17ad0cf617f81b914090ce657282ff85fe3eec9a5801085ff0bfc19c921b15a50ce67dd801115d60c5631e853e85ff3eec008917905df0fd455c42d1a39e003a163c4c510f50aee61a823f8a92157a116c26d107d085e1ea89d701b62ef20e7c1cf176508461f08797111e4b3c10841999f76272a0c5c43b169d04ae3f7921281fb16bc294884c819f2054335867f0fc6218205cc39b006f033c01b83e9068e0cc4151914d006e0d1c19880b9019f0e3c0678037073214c405480fd229229e42a4853f107a3d9417f801b146103f61cc80a9019e28c40958a1501fa26ba095c0a9006e04ac1a38331019e14c41f48399062a066451885ad06b904ae01b83990a6216b405480cf1ec616540c583bb042e295c4d8812b14cd085e2ca85ad042e0ab41638a20842f08fc4d7419985fe285c7cf87a2831728bc51389a7144a186450640fd855a29a2054c03707d20d1c19882a3019e0e640c58315229a10a494e85310a9e0664054846701f9066601b834706620a8c1f4818b229a14c418a929d0732033c0cc418b806e0d1c19883990b7e1d2c19c85bf07321d2c06782170316146c0d281d51ce9085e1cc80cf031606662d6854f166e119c9c9418b806e14c41a38331006e02e618985bf07324aba054c5950b5e3ba42e38419158500de0548037209a02e40cc8563015300dc1cc80cf1462006c5344037806e15542ac80a90316452410b85af07ee0f54929838f1811085e2aa80cf1689062e05480370ab215542a780b90316177c56a819915ad062e067857481530e6401b8559184d00de01b85af0152052e1fb9392815300dc1cc85951dd20e3c6034037868e0cc406780b907322cdc01b91bb0b5216540a5860916961a8494d81f70151052e06788490fee0e3c23c4037873202e406783470662052c54c8b0b006600dc5a5414b819e0d1c1988b3715322d1497484eb0f2e16ac41f9189057502e611680b9031645240a5821714ce2914177884c842f052c05c9149045a01ac10b422d8172062c8a4814b071e16541168c1d124e3ba47b285550fda3d7c616422d8172052c8a4838f00d608b2163c3d501b5062e0c58a850172052c0c5918f0b5e291c00e89ba842f16bc1638217247e291a163c5af19d620fc447843b148d062e0a580b903160b1c2a782d10b2a3ba41c58c1c85a302e40c582c70a9e052c2ca86091dd220fc447843b07162e6a0c5c0b9231e052c0c5838f045a165460e855d1dd108b62ca822d173616bc00e89ee845b068c7748431042f13144d4414b8296033c51880b907324524067838f161610ec44b88990fd61fdc1df8b2f1eae22c206ac2b9052102e605c8a850172085c06a822d0b2a0b445748ad107ee3392168c5950bbe30cc2a78ee9071e3012116c0cf042e035405c8b35169218141c78b2881ab02e410b814b01aa2b441c7841c81ab16542d7851b0bbe13ac06a883f07c630920a5c0cf169d02e605c8595042e033c518814b142e346c508414b948e0a4c53440b9842e02e40a5822d05a22aa4556827187ee34cc4d9422d8b2a033c6cb85df045a2e7c2a78ee9071e2e5a116c5950876225c3f5860904e2171a05cc217017208b455882d1887622643fb884d15a508b62d785df1746) (ReplayFast.packedGroup 6 0x2b7469d81a5012a07aa046c7330dbd01ce87185950056153c2d685c710921fdc36792a715a60bbc5d2402b800600dc52a80030056463c18a8a2314f211c411691f88057000c534802b0b5a000c5188471029500ae02d802a80c30c6c08484048057000c01b84db00560c6c084842f0292051c2be804101c2291c51182650b2e05fc3f783a114d100b60018a4a805716b40018a691496288c238809c80070e7403e82f100fa06c4015800300e616bc17f8597042e047c01685c90b8e02340308071097e118c60f402d87c216bc101883d107e3d943cb824b0dfa41c41fe8035048208a4016822a80c330b42a98c24805701f400182ff00e6047c0fb81c90362309c61a8bcb12d630e42a6825e800701cc1fb82ff07a616bc2cb8203042e047c69985cd045601844668415029a1fb43f782410f2e0aac1588e0b000600aa0a0c16326962f5a039c1b900e62cda04bc0ef0e7d01ce17f83d3037201f403983130a3e10543fa87eb0282109404b414180e601f418981b90a3e0c048ae4097831e01c429f8b4480e701f4178807d02820bfc039809707360f8a04bc2ff00fa050403983e119b2165c8ae8283165a06c433a8b31012e2cd439f854d043d01ce267807d028201cc19e82ff039e0d14417852907362c6a1a2c3f500fa0bfc1a3882f1ef61fbc33a928720fe43120e7c1cf02c501ce17f807d19b205042cb915d050606c433a80730b5a10e465f40738b2e4dac44b88990fd61fdc2e4882f00e62c5219ec5ad00e20bfc03e818f26960912198c3d91fd9063e0c78b20857b0ccc15e42ff80fa0bfc0d8c68b0362038426d8fe8860b033431042ff873a01f47b182ff15e20cc419e8595060a0f3c920433d83722a62198c39b15810bc607084cf05e10c1625f8adc85ff01f47b18ad285e30c4c87942118b3a084215ec3fb05790bb6266853a831b16f40c640698a8e01a201cc00500710b362278386856f1664305428d87ee0b320b0c3e702c1090e2d7933e82ab0c4c0aa4179862605e211fc163177d085e157807c8153076c05441ef868e0cc2038c34700e103360668242833f082427a418d841206320c7c5fb002105fe1ee8797111e3c64366873e82bb0f640ae416f9d062fe41278b7a82bb164c0b6813b8b5e0d142e341259582254412f8c0080fb0e7403e410f82da08fa04bc5ad0b5e2cc203ec07d02762e8a03ec0b9019e01f4092813b1eae05744fc8097184e165426085c8812f20fc447883d1eca27e47ab85a9166e2fb41ad859522ee40345e58c2f0dda06042b685130a2a043c272843f012e13340cf415d827630e40ae80cf02763d5c00e415d827604944fc413b83de057403e817f030204ec2d483d5056e16bc67a818f0b5e15b42ca849111d2172437684bd0982144c087816f1709063e09d82b707ee16bc092818e83df21243fb813b019e4964585417f819e049409d815d02fe2c2c1fb83d51abe16bc1ea8cf507ee08ac07684150fde223c0f7821722ee2eca10bc0b9171e058c29f861f001d07be1fb85af031f165410b417f8276033c42487f724b220fc44780b915fe45dc582415d827604944eb413b82ba16bc1fb817f109a1fb47b2822b01da0f4467a81250276003c00e877b098216e4625931d17a504ee0ae85af07ee05fc42687ed1eca08ac07683d119ea01f42d4818f030215b47f888ab097a130437681ef0a2607dc5e9843f0275063e0ae817f109a1fd43f5853f07ee0db47f8417f82ba0f44092807d040e16540bf8a050506003c500854d20c105fe09280b913d205741fb86f7115505760bf807d040e033c0ae8283168905760ae80cf1b2e061c19e417f82fe05740678187167e45dc2a983cc82ff033c0c1415d824a05720b7c6a1033d049603e80fda32a47fc267817e80fb01f407e8125031e05ba11dc26d0f4505be05c80f3985e4d2c5f6407d81fa30e409280fd01e603b417685af051a01f44ea84c5047501f603e816e851b0bb407980fd024a165c076810d059a0a3461342ed819e03f459b4015899e0052166c3fd1795092e0b1932b178d08ee91f8ba2824b2b4c07ec0fd024a16bc11d80f2824b033c58580cf024a03f41dd89ca824b03f407981250b5e08ee07683f704560f4c3d041cfa6962c3a092c0fd01e6033c585810d0b2e033c05c851f24261fbc3cb8e0b017e2c8421285a5060233c207ec35d0b5e03cc07683f704563d943f680b9174a1752079c0fd1746033c07e8f57024a03cc8df84c1184d03ce07980fd13f105be91f84bf13e1049606780fd151e02e407989c102de049455983251ee104962668aa915762704350861f26a22a741a581cf049e387c00381251b5d05be06780fd151e16bc55480f31382007456840fd81fa05bc15680cf07762c2a0b7c16f01fa03cc11d80b913d20fdc1e988cd082a05b43f7826d140908ee07980fd02de282c255877e82df03cc0aec0cf139503f6558859506ba03f41e8848f248103f64e380f382ba03f40b780f3031f0b340bacc27060a30d20aecad301e705bc07e80f302ba05d417682cd17a62f7416d823a82eb03f40ae82cd15ba2bac2a6801a82bb033c07980fd02de05d428f82cd1b2e165c0ae818f0a9a0bb4588418f85da2c320aec0cf02b905d62d280cf01722a345448a8b079e0a6c41787ef0f8e0e441278a8681e705bc07e831b09b605240a380a102ea)) (q (ReplayFast.packedGroup 6 0x2334838816b02be0d34060812702461f8414f867f10c2114422387e304ea112c2bd851d00d901fe004801104120f6c03f8171013a047403982cf05aa29fa08ec595137640443fa87eb0506003c0d68a72813b0c2c534407f8012004407f8a79062a45dc53f889902c21fdc4178a6880e30fd41bb4009801201c400181ef164228c42ca84c7168a00545a586cf013a463c54c40098012058c0388003149616541ed807f157205942bc813a80ff00240388003149616bc8c7828d179615e49c94043802a2872004c3fd00e2000c0f7811d000e01fc0c185af09d6177c1f080070b2a000c0c4800917fa2fb43a2804283132fe40b285630275060e0018a5514fe4d2c00a8a78824b0054575411d80e2000c0f7807f0b2a04742fb820f07fa000c08f8183001204940c3c55917e900261f085950b5e21c40b2879502763d942ac822b01da07dc0048c46830716bc275898b18ae158c12f411d8006047c52a8a8511aa4d2c12f84cf14f211c453f8a7319260a0a03fc59507fa01c400181ef023a17dc03f8ac115d6131c00a8ae480ff1654103918f00fe19d40c3836f03060a0c61a41878b2a32fc5f641838b2a131c1b78c2e823b16541fe80031446463c03f8a690cea32fa00ac28304160f2400a800880f70a0c62d8543188d01c60388b1700e2060c03d811d03de061c0c48225939628c459088710f2e20fc108c4b7167d06264de84cd0e8a3b842608a90830f165408e8071030e07bc5188b21166e147c639418780f601c454c411d80fa14c403889cb0566147c0c38ff080f701ec1038071030604740f78a311642131c5a283a7098e2d141ed85950c1220fc421888f0f0a1cfc59f8675256602d208ec071023a05c45a2411d80fa14c4038853f10921fdc41782b280f7272c038c18300e208440c4811d041a003c2988283099a01ec68286b724d508360b18ab90d9e292a08ec22504220624132807080f70a0c266929b25ae083403d811c84cb22e47b2883d0f461694132800f09c616544fe82ab0a8e184a112c211031216540f789bb138e27a41ed8165090a04ea0c4c211044a09e41ce818884f3089403e8531042201c40c188b91eca20f467687a304da2b72112c21100e2060c03e8531138e09b441f81b2842301c4103821102e2277c1d385af1496153c0d285950b8e210413f822516b108461038071074e3d8c03e821104cb22e47b2883d19da0bac53942119ec601f417589ba83132ae41568bca80e3062403881c182822ae2038c1c10312165445c89fd06921e8c2608c41111e15242aa80710a6201f41089177142507060c480b9004906260e08188846b16e40fb9369046907060e0816317ae0c54263853100fa292a0e0c8b91eca20f407f81c10941092e25b8c40838316bc2b18c888313281407f81ef1376131c4f4418384962d3c0c1853100fa0704132824b16962c2c13184c51532165c2ba81888307092c0c1824b04ca13141588a310d9e153c54c85cb107e2104447827f03162c2c94a815b04f22bf2158c24b0b5a070413281711532165c15882b3873a2cda0e0c2b30a6201f4038824b03810ace132824b056600dc2d684c5168a14fc2a4883f10861e5c4088e7d153220a437e84f915fa00c459f42b384962d1418a8b208563147c41c42659396092e05c82b104ca16bc5f082b317ae092c2988bdd171617941318ab884970ac41328be1098a165412585af0b9220f47b2922d07262f12159c4c502c616bc2c98486809f013c00742b184ca22e47b2883d05620acc2cb859315e2315c0b88a85096e312a159c2dd06910ac630b8264855712ec511426593be16bc4f48a0b04ca14c44eb8027140109962ca88b3062a17dc50289bb00fa3f144e3825f04b31534500424b82c616bc1468839179509261f98330848f16542628338847316541e785af07ee479c1b787f50cea1fac17985c882fb16542534019803201f20b8cfc500f903fe7b1807c81a30de407f82c4817b14c403e40af8a9e17fa00cc0af02e20acc05e801901a102be23e80af076e0fb410c8249082d02f62de817d02e20acc05280bc822b153c12c81ac8027472408a81bd0025088683191330441089e80c932b176506b62d684c1035904de14d913c809708242d283030096138c2b08227026e32e2116c79904fe09e210fc3d9068e093483f9089043d08a619286dc8437418c899821a843f4c9405d410d821a187a0f5c3330536093c1a941cf84d23c120c7c2fd048e05fe0b281691595052e27084fe82930cfc08686a10c6d051e1fa9392828b001c08480110d9e2bc2084c00300e602e452a407380b60824003800321c6133c08585bd06fe12d4324831500e6285c5338a61066a28f4187867b0bc101ce267837f0b7a042c25a86490a3601cc756823880e716b40018a4b07ea288c198847119d500ae08483170c7d001e0158073028e02a4003918f02922fb2003c02b00e6051c2a785ad0b2a171c41f888f0f2e20f47b280a909b6146c0a48bed15822c8419184eb20e235b484b844f17f202fc33a80ed172a4bd40a282b9000d05262a785ad0b2a171c41e8f65015226cc590414780e60e2a003d03d000d01ce1ed802b0b2a153c2d685c7107e223c39f867500fe01ca04ec54f0b5a171c42487f70c0e17e2039c5950056153c2d685c7108209fc36783470a36000c2df80731532) (q (ReplayFast.packedGroup 6 0x745a78b4b07421fd43f591e3097e2cfa03fc071040e0a0c007801902fa007203dc4c7168901c600e807118ae3d8c2ca8363176501c62638018804f009c06f801d0b5208e2013c01d003200040138d1f006f004400740278032009c00e83cf23ce1fd43f58d1f040e01ea013c0190b5e00741e791e70fea1fac4588d1f081a16a401380df0471009e00c85a9015214c4197821b02de2eca008c2070d42004200ec001003a21a40008019003a131c617802703b6081c05a80010032007401389f90b2a1824420827f184e024405792a7166d009e003810d1869007600c84c703b6081c013918f006e01c403f83db003216542d6854f0c1220fc420888f04fe1cfc33a80bd003a18d205ec00100320d04304884104fe153c5cd85fd16a901c601b8027231e0064263859503b6081c50289ef016a463c00c80010a9e3ba40cc4037804e463c00c84c703b6081c038803700ff098429881610506315c5d98245003900de00c84c70b2a00042d6854f0c123d8c41f888f00fe00dc05e801d0316069408a8c4a817b2c2c0d28115175501fe2ca8c57058e2eca038d18f0032076c1038a05141602d48c78595003218247b1883f0bde275a013c019098e076c1038c39185e009c603807113f202d42ca80190b5a153c30481a9058e21042368ba280e30c1c2ca8019000201c461a8b6d15362cda038c5ad247e01c2013c019098e30bc0ed8207004e01fc05ac28304c101fe61c89f90b2a00642d6854f058e01c67b18ba2804f00642638c2f187216a4000807701a23d5c5d18027184d00de1f381a6803303fc00c8a3100633eec000401981fe00640188a690c5e1dea018c01901fe16bc2d4803714aa00041f38031148e007454283190e8a28e41109356806303fc01b8a5507b6006400082a308520c4491b8a850cea13148fd402d985e0aec5f640198032000c8c7800114d200b453f8b6d14620fdc2ca8031148e351c0868a84806300042d4820702f2055400280ea805b0064001803714aa463c53483cf000216b4084800714622a140d583f714ba16546998d472472035c523401981fe26ea008c5b92536046403f400980fa000c2984001802202d400482090002017c1d34001803200040e040118022076c00c80010419004600880b5001216f40008209149601c403e401180220004004802d023e14c40678a4a805b000401680bc80230064000800900222f5c0878ab8803302d400485bd041213342d48031003200040048011098e2f5a00cc0090032000452540bd800202f44d540b5801200041048be1016a2ae4062820d17ba0a0c0a040c58002002405a8ab90b7a0044104807d000614c44ef85ad021e2f5c0fb8fd303e2091c2208329179502d6104805b0032277c525830b1796318c2a7855517ba0a0c5eb409d899a16f410490cf08b201fa022c49f0882011203fc1210b5207dc29284570b1e0d7c274818480e3133434582a6808b07dc0c6403185da4bcc0fb818d01ca18ca000c0450062047c00480110002131c1a3820900e214c4007828315ca2ecc43880c70f361e1405a82f880e3000400485bd00e2100c022803100220f6c263859504121b3c3048ae5107e210c44787850e7e19d456e81f71fa6139c03f8af1099a0bb413992f5009a054a03fc5bd24660f5a038c0450062047c00480110002131c2ca820900e20e9c2d686cf0a9e051c569404580120c2c022807f0062047c004801107b6165400082090b7a0bb414192f3001e182441f888f0e7e07dc33a818d01ca09ca03fc0310012004400084c7185e10843fa87eb0495011600080090022131c01880450b52047c1ed8595041216f4141800f0b5a153c3048147107e30e4447801d0e7e2e8c33a8354808b047c6178c5707ea10b42628631176500c601880450012004400084c700fe10340ed820921c60a0c13086cf138d01fe8718a048063011400480110002131c2ca803100e2017c0048011000216542638071001200442de810b06fe18e42678015096a45743248ead04620fc403f8aeb18e630d203fc009002216b436782a5028901c6617829d15c90116004830b008a0004004820900b60a0c4fc806d82fa003a022c00900220004263805b140900c62ca89c7053a27e2000c0090022082403f800114464d2c53c806d000201fc511804500e226ec2d68031148e11c48e040318a36000403f804500e226ec0048a6900220d1c2df80310e8a0c7c345839314e6297469d82810c2900c62d6851b000201fc511804500e226ec0048011269629e41ed8595068e16fc54284c50b82172433a883f10861e5c4089071017e4a0c53984350a9a00c469d4071825e0022036c28314fd01160008009002201fc511934b14f216941fa8331008a29fc23891f8808b002400883db0a5a4aa2000c39d000601f429885ad001200441ed859500fe00041fa8045202201c406d87ef098201b456e826d189501b61fa88ab0dea1bc41ed90110fde1e5c001807d0a6216b42ca8ff5197e1fdc3f680db00e20c5410b898b00da2b92022c00300fa14c44e38331036500060048011000601f42988315000201fc5698c2f02ea0024008800300fa14c418a8c2f0b4a15b4569820312d627e42d683db0b2a30e426285c90b8220fc33b87970c2641c437e84df03e2139c06280c102be1f9c22080450fca015c22a406d8406) (ReplayFast.packedGroup 6 0x15a41038011046a07dc03090450a4a13a406c866522160d7c22c809e80ff00045ff917718a901f68ca8201204e034c071407b800227944fa8a0324d245e2034c65100d201ec22e84771ea501ee24189a480ef00045d0931b17d501ce000864e80e316cc109406d800227944ee89f5074a280a030c0011891000e73e886b0005012e2cc8d46800700040018bfe808700045dd4003873a000a017c0011701000e0008003005e2d34000802d072a1892001c86b000500ee0008e1a8007000c015c001002e386c00d401780022ffa001c017005646140008b4d007615b400191810002010c5ef4003807615b40b980010086000c20682f713b9010e01d856d0006010c8c0803b0006010c7e2840d0656060479080bf07b600641fb82051c7e10543f7826713ad010e2d883db19ea006a01dc86b0002000c01d8d1d17a900ee001803b0b620f6c67a403b90d600040018a03074a277201bc20507b60ccc1d58a5e8007000c018d1850055000e0168393000500260008008805b000461b402b90d6006c013c39d003900960008c54803b000417b401b8002282200cc5b119e900263118b98800f00043e24003800228245a68bdf0c86306c07882bc800302e40048003000e0b9c00040078012000400c8003000e006c01d4003804a009c0048003003600046008a5500562db400e82a117f900ae00d8009000200945f6800300562ff4433839e8057000c52a860503962f92012c019004e0024001801b1802295459085af09d62fe400e883f198200545fe401d804e006c0008797111e41c421d8d6d017e0a145ca4019804e0024001801b17da29542ef8b2080130074004801b003227a45608a55172a470c3cb883f096e2fd200ec01d0012006c2988027006e00942a68a4e80130e740138009000201f400d89e917da0ab47e38b20804f006c00c8ac08013002400e801b003227a45608c0114aa48a45ca80258a62153c01b4009801216b400e800100fa0c441f28595003600644f48ac118023e7c2628ee6803b006400d800113d22b045f682ad1f762c8200dc01d003600942a78559004e00546234027804a135c00d4025803a006c012801500064132012c025269600740018a78804b006c00e80250ab215542a78019004e005456b402780322b52012c01b003a006400180251432153402140258006006420f8a1a803b007400d8001004a009c2388531001e00ac01985628057273c9148a850ab2312a013c01b003a12144dd40258032288c2ac8adc803b0e74012801d003600242a685ad000201f461382ad048e2cfc7e38c4a804b006c12c8008803b006c004854d00322b7200dc01d003600040128597004e21c43cb883f0b8e16ac2178d97002a01ea013c01b003a000c0008a3100e62db453f401d8b5e007400d8003003200ac2cb83d902ba04ec2e38165107e29e401385a50a5a29fa015ca230f222b1a00ec01b000200942cb801d0062000c02580278b2e000c000800723f20424542883f14621e5c44782db022635b47c28a69017e19d43138a46803b00941ec85970036000c000801d004e059442d813b097a01ec01588670c0600b2018c8710f2e20fc2e380150061012e00a8a7e8063072c6cb4027800629e453f815d10ce28c2012c01b003201dc09283db0b2a000c00c8a23000e1824578883f111e1cfc21d867522ba2ac200dc01b004e01b400c803100c2165c01b8025001e138c2b085a50c2620fc2e385af00960892030c06d003200045118ac7138e0184298800f156215842c38af106321d147a040618b2a00640d4811515b900c600d802700da01842cb80710a62003c01884e30ac2169430982c280e31b3c8fc8a5d049229a2030c01907b62b4c2ca806080db01b42cb800923f220fc3cb80bb111e2dcc7bc86ed069a15b410f8e8a80db00242d68019158e16542e388490fee1ef41ce8ad2806f000403f8530804f0e4c01b8395004e01b4298800f0062473c156822480db1b3c8fc867314d1009e4dd89f9004e1b3c168403780320f6c5698595072a288c01b91cf00d9009e4dd85df139500962d686cf13764704523401b80e200640128077003600740138797107e172c26082f8803701dc00480a9003603ca038c07700e2002405491f90ce603ca038c077000200740078071004e16bc3cf889909f64db403d40a980ee000403e800900ff0c441f2841923f101de00c8ae5098e0c540048a2280e314c400480190b2e171c41f879710e202ec995851123822902030c01900023eec01b401b879e006411e85ad00360fcc7fa4037a0c22a6200ec6cf003900c600c8ad313f22e8c8e080011f763d5a013c5310012006411e8871044e26ea00ec10f14f1006e00c8ac7021e305200cc019015200740c38027003a0064054800100623004030801a80630064054801d1ec62e54216803080370064054801d0062006c5904031804e463c00e801901522fb2013c031003a00640548b2100020064013801d015201c42148b95109a1fb47b289b3006d01c600e801901522fb40c3801d003202a42ca8ee907262f92013c01d003202a40138b211802170c7b18b94804f007400c80a913d10076000807700e2000400e84db021a052200ec019004e00744e583a10fea1fac1084077a54e01c600e840d00e201fc03b8207050602ba03bc07723ca1a5a057c019004e))))) (q (q (q (ReplayFast.packedGroup 6 0x9a41b380a30d5a3a72045c3131ec6014c000831d00ea08f40e581f106ce232433a915d035901d639885d680c709a43988ea680a7018c02985650001014e88383b9075a0c4c67080cd0642070c03181cd038e020c02982570c720b7a031c10b0b7a133c07084b50972050c03a90fa800b03bc0a1400182e600140998139010a0c84189831d055e047c005800104463edc670924d0e96066c0458e111d4e38b41d0806301621fc407b827f0efa07943bc83c681174934071811925b2072a000c31d000a04fc09c8133038603bc00583130116038c07280010b3a32fc464867522ba069a01cc31d0626046407f80390002167465f81670cea4574084408b863a0014045818307fa0c7409f81390266070c07781150b3a0f8400580ab031a1f4c13a87a30356223c04b40ab863a04fc09c8133038603bc08a83e10016021400a81ab19a205f2045c2a1000a04fc09c8133038603bc00583130002022c0838075027a3c74055804709461a34316413d83320d9c464867522ba0842083c4b50b72062a077c3e9019a44d410c813d00ea43c2045c31300023d8c1d087ed0fde3d9444787d3031223246b680ef0365002e150815c800b0a84189831d000a05cc26780e11ec6054c0c0821d0276050c2ce83f5020e32fc33a90c522ba33c4893800b04a500160b9800480df0fdc8b4400b8116226c2ed4005800a002c1908313063a0d841b2874b03a200bc03783850e6907463a5838f22720a8a01cc11901fe00048b4400583ba002c1f48313063a00e400282c90582095c1ac84cf0286042c182820b07960e042054039899e0a8418980390bb20e3c96282a480730fa4150838f0e4e0da41db833b220e4bf442381d108b24392005c2a1063a070c41285b509a641b42ec800b0b06064c0ee839f0e5e1c9c1be8381070600e412984dd1c92391c7218d9d090610da0eec1e103be07740f18e6e83bf36ec0ef8dac854b39346e28eed1d4e078c10e813b04d20582151c3610ca600ba150c0a102e615bc050429f8a060a7c23b845f1bcd0a7e6f0846b1e9508f611e80e307fa060a14ec67b0bc50a5e14b8dd11bad0a5e230847b08de3cda146c5d300c10a2e1fb8d5f24750a1633a898c818b010c1428bbd156203148c085470aca15ac583814b160903163a180c50ad645fa062cab1068e076c0c98bb302ca166c99587950f32209c13f8823051639142b28bab0dc22d442d881a509c20314293428b8e86151c8bf4285808616dc14285b705160a345d8855717510a362a3899a85172ac4145828d008615ac0b2872b1c921bdc5d9428d85160d1c0ed81930ad6010a116c165045a1bf2145cab102ca0d1c0ed8e450326010c2db8285a2761d0c5de427784ee02e2140c0ff0616048a13bc31908460e64003425580d6070a038d31f2651000e0018071001d072626585b504aa0b5c25c4157841a24bc11f40fb81f609a46d840fb83ce155c0d640d1872600b2059c1d504be39c41458e66814706b408481a704d20fe204cc0fb09a2026204fc09f01a1028606680b302ae028c27680a106860a32051c27901c2133c0518507253e09da051c0b3014609e407080fd0bd20a04186882d1fb20724142428d83e60afa140c0cd099e02cc051857f050203f4142c39d015d0a0622b85450c8e4b5a059c279016509de66c84cf066a141c0708277094509e61cd81c284ef449c17442758b6206941d8400180022c4a139c0012699099e000864484cb000432141c38002070a130c00104ed08be000822e84bf00045a3425980020a5a125c0010fb909260009360848f00049a1424580024bba11ec00124d108e60009260846b000460b4231800228b2115c0011485089e00089ec844b00045c4421d8002292210bc0011331084e000855a84230004626420d80022f0a0f8c001158907be0008be283cf000460641cb8002300a0e0c001183506e60008c3c836b000450141b380022d0a0d8c00114e906b60008c128357000461541a780022f520ccc00115cd06360008c308317000462c418980022a520c3c001164d06160008b1e830700045994181800229920bec001184505e60008b9282eb00044f24171800229420b7c00117ed058e0008bea82c3000452d415d80022a0a0aac0011501054e0008a1e82930004537414780022c220a2c001174105060008bae8277000451b412f80022df2093c00116bd04960008b528247000457c411d80022d9208cc00116d104560008ace8227000456c410f80022afa086c00115c104260008b7881ff000455140f580022dc2079c001099103ae00089b881cb000455b40e380022f2206dc00115d9035e0008c5281a7000462e40d180022fc2067c001179d03260008ba6818b13f423281e6817b014417040bb80022bbc60d8bff0712315205cc00117bd02ce07086c0815f02bc01640898b3a0f5435d86db117e0d9c3f687ef0de21bd433b87cb04821e5c37e815f02d60d343f080b301921ddc22887c1088e03d43498088815f21ac0dc8395015202bc05ac001169902be0008c5906f6306a054c00115dd027e0008ad9269630f203ec00103862ffc5c081b1059a4dcc5dd407b8062000c0078569002601f41ca807a80fb15a40c0906b09c608748d5807d075e034c0f991a7036a1c6c03a8e38806300c4001800f0ad2004c00085a905ee1334001800f0b72) (ReplayFast.packedGroup 6 0x1840238add00f2067459f4079813a29cc62380791a3e309a03cc09d14e6311c0d285b100c2011c56e83db0b462f341c9815b18220fec199922d260a1e8c3d287d50fbe2dd41a8828906e9014e04e8a73188e3104029853917e9014e623809d14e6011c56e8c4100a6309c1c783eb07aa152c03085a3182206a420b815b03d209fc3f8922080a7311c04e8a73008e2b742a580610b460c2c5e68393167e056c608871f0b620fec65a4047813a29cc6238047184e014c1cc8bf480a701843a382a90f32208c15b8d271881011e04e8c47013e28042ce8a7301462cfc0238bf5014e01e43c08bab00a60292053ca73008e0e3c5fa40a594020fa41d087ef0fe60e3c9438f9f0f7e30441268bd308562dd2029c2c314e616749ad8bf500c216dc104840d0f2e0e3c97490710dfa01e462080bf02b60f04029832d0582102449640a387c21eba04fc3e1013a29cc623828d0f5e2cfa04ec86b00c1023e00b802502da02a2046c08d02a605c40b681b0811b09cc059810e806700ec00b808d023e347c1d1800f00660092046c0830172047c1e787af001e16e41fb8ba50fe61e143f68f6501e20d6c2b98c730152081c0308091025204b405f84bd204e16a48ec8c7e810700ec00b407987e63042036c0a1003501661ea83df0289015602a816307a6043a02ac3cf07b20452004c00903dd01360628178808f16749ad401f8b42007a014c18f02fe2aea009c02d07ea02e2005c013099a002c2d485bb041207dc04e85250b1e1a6434e84e900f200a403681d28027002c185801d0145002e8e780cd0196028c04f80130412002c0238259050606c413984230191011e9a58153125e07c2020c21d02ae069a005c0cd254e0ed4020800b01ca08341c481a68083027c26680cb080616ec18f868b036e02da005c0cb080616ec7ef8055076a133406592a7019a028c04f80130b76088c0e38047017e029c09084b5050e02940268041093e1644122819307b6020c02c86bf0a8e002c0a48113045a03d2041c083011e1d14046408f852e023c08940a7808e0734051811f0196033404f8013076a033c12292a7044608247dc85370a6637c4822859100b1023e101816d042a395c6cf8e590f2a12040584083836206e41398cd480b3064c1ed8058808f01540658245076a133495380cd0146027c00982231f7a128c2c8808f013e133402a84a3207a3ef42c881c700260ed40c980cd014616ec09084b5014a110c02380d901ae1bdc041872b26cd023e0c983db023e3ee4053853300b3035c37b808f024a0a041338058811f023c0a981610456080c0f5408f84e6023c07d8da681af06c40868141035a1c1c08440839c1a40dc83240558146047c0658013076a033c26685bb0412035c2749045092e127402a929b0d7202b46ca4055813e004c0658403014616ec0888fdf0326047c041919300a9033e2dd8737019e035e343849900f1033e2c084030b763ef49b1804d20a63db2066c09f002d032e00991cf013e0e7a064c28326e902de7ef81c7032d02ce0b3816e8163033c064813703cd028e051805b0166028c871802d021643f404f80130162018c05b815302c2055402f8333231606c205bc063196e036c0f8892f00be0432059c0a321c600b408590fd048d02c6031810f03de05c460083f300be23240b740a3802603ac04f81750412473c1138283125e06d204fc0990196438c016810b21fa004c12380630152057406988c900be009204cc03b003501b6221858880b30f64101829b018e1f843ca8214802706f42b492932546486c2dd839b00b2421c285856700da486c9519293072a0e6c0de85bb00b2421c2b4850b0ace004c04f91ad01f214648e383f10a824724256828f016600b40518081013202c4134823e81670e5407281f1022609a4058ce9f1d3a11cc74c40a38c22020404c8ba5034e024c3f982690f7e3a7c74e847f0529027e08c811d01fe049c084932b1f261ef204cc22f022618440dc408183e207bc30881ac80b31c742b481bd239201648aa85d90afe12b47584059a3921c749498081095a12c402c808b84b2006a02cc56900261c8438e839b25264a8c90d805904510206951839b252606f490d827b00da0964051930080b316ec2b481bd09de026405091c9238e0edc1d683b90116472408b81110142020483a91c9238e0edc2dd8569037a13bc04c80a3095a12c402c86650e421ca424a815080b3472408881170102471c1de8569037a16ec36b8059013e15fc0348519033d028e8e383bd239216ec2b481bd09de026471c8eb126ce1c8438d857f02a2067c28c825a811708048d38f25016e0b7a031c06321c600b2031c0a307ea022c20d80630085022e054806b011502ae03580e481473eec05c409787ea0a6c32a82328117070c8718fbb00c61aa43a586391e8a01d633d804280c7438c354874b00023aea029c3e922da32fc37684ae80170a7c281864110f10006000800b00730e3c0e140059baa0fa406e821902ee0c14002400b8002002c7b1805300c600e4000c0750001018e000807501160c4c26792c51ec6038402980010a8e0a84190831d03860fa4031809722ba169416583c5061a1424280899507861ccc398904501663a52031c06301c9025e11e8097030606ac1f088c2812f0f4c20787ed0fde1f2c3ed879725d206cc0d380d70346)) (q (ReplayFast.packedGroup 6 0x4ba43cf8899029630047c28afe8103015c01a803700022cd45809271163100fe01c856b007d015e01c80570ade007a03cc0390b6a13642eb86cb0d86411c09884b880af05cc01c403f8b3e41b401c403da33200e201ac5d3007100360228081001a02641258043016a062c9b88f6513660e3400c400d813200e401d808104960d1c05483d3006a106c9b880d3001a04aa01ac0450085003626a8203048216741b58797111e1bf48388f790e7e056c01a80c305720ad4376803f1d061f840ca814f0dc60cdc3b587fb103a003401e80f300ae3ce47eb862902021412022c079008a02067db809880f73edc00d40459f6e006c00e84cd0d162214022826080f302a4125838f00f2006c050859d003e31cc00b4079871e01e4125801d01520f4c20a806f0fde09b40474079849602a41e98185014a4d2c0508b450036007403bc26d255101960b2808280a3438c00d404f84be0ffa026cf791ada48ac0bd401f803e0044518811b1496013403d8a22809b0044518819d02b9007e027815d003e1d0c542401f802228c40ae85b71eda0ef4679911504121aa426584b9003e07240b981fb0a5e10ca00cc051150a00445188fbb149601345348019148e0f440ae90110fde223c03282371ffe3e1451140658022042c5184051802228c40ae8743037d00660088a3102ba0004070860e802301345348011148e05741ea91e70fde16d42658ca31446081c961929501d21a3402887aa802301dc54280111496013453483d102ba02045118079137600640328a7e81030044525807b809a29a417d815c80f30134534815d01be01ac52a8285012d01de0088a4b009a29a433d8293087a288c4dd806b012e2952008c04d14d20fdc0ae807713760044542867b1a8e484c2b987f31ed21d942da84cb01da12e434880c50d6500460268a6907a205748f387ef0b6a328c98e8a2301da00441458a7e80ef05740268a6907ee01dc511829300f22a1203bc04d14d228e4157815d0b42037c0359027043629540ad824f1d060c6c542867b174a1fbc3e387d50751013e2eb815c809b0fbc0ae403787de00e2015c3df049e05a437b8357056d008619180210e92006a010c74900130e7402685a9179a09dc026830b001208c4078813b00560c7c115824f05360f9c1a385a904420c6419180ad00ea31bc6cc8021009e00dc1c98160801301d419180ad02b60c7c02683e700560d1c2d4822106160d1c13b8393016a0ff40789303034600246d7404d8e8a00ac18f804d01fe049409d8071818e01c2026c07700560d1c127831f04561aa4026407780560d1c18f8323015a01d46d7937b226602346d540758126024409d402b864600aa02cc09d00c21d6201cc07501a60c8c016800100ea034c1918059038600e418d827900ee0fd420a87ef0f2e095405492e902b901de071821d0156498c9744075800201d403b82550002012401c85990e7e01ec0e18397112e1d9c05492e702b901ee17186a9013d01de000803904aa09dc03b8063030606240a38f85112e1d9c9748279046101de0008255009200e42cc81c300ee0fdc8f38d470fde2ac43cb92e9073608aa03bc277005901ce092811902460a4c07f404987c20f7c558403980720054012403980ee070c0008059073601dc01c804901a6018c12f81d500e6034c73a872f008e39c2039c11900e604ea03bc399038501260e18323063601ec0248fb7002601dc0d5818d030604541cd8181047647da03bc3d50026105401281d9015101260e1800122920e3402481b100b201da03dc1c300f64524012407b83860e6c03d802f00020c8c02c831b047210443f987bf0fde223c3cb804304ca02a40ae859d1ada3c6403080d480f70c8c0164077835606cc3d7821080e704bc3d781228093101c16c81910afa3f7c7b681c50262012202ac1ff02e60e541ce80550036028402a801b07363c7c0e1807300ee3a0a039c39b002e07e40f9802f00aa006c03d839b00e6081412381c31e3e4dcc08280d301121a5c558407383863c7c7dd8085030e01cc0c28e770f7a3c543f9871d0f7e0944789407b80aa006c01781f303fe07e40ed839b249a021478f81c300f6091c0408009041a07bc7888e4f1cee3c140a6826b0192146c0d7878d105645e410940c99e2208d429081a120f23c3a040c3d5010205e411282691ca63c141a78f2d0e4e3cc2040c2470102093c11f8269053639fc68a841125961fb438e8370810339dc782837314d901ee0e580e300ee073a02ac39d023e00b400d807b00aa00ec0f883d3048e103c3f7808100361034136801c80f7006c01d807a80ab006c206803b00aa02a41018017005e006c042833307421fcc3df87ef111e1e5c3f683f306ce344437e907116e61f84336816b02be03041378290808f196402340938126011a062c4c3008d02de23a8046816711a402340b18906011a022c5a5008900de1fd803680f7103403d4031823e00c2028c05106123f62053cc7120bd02960c28231196e0622051c5990b3a043204fc32700020cb204ec557008d02460488046812b0254569406980d2011a04ac167185d01c60238091055e00ec10781db023e05940388d9d21ea364a038cd9b00e237da014c1db005101e62da918880c3025402340538b3a0f843cb888f0765011e02382d300c1011e0238add00a601e48a48bf480f3) (ReplayFast.packedGroup 5 0xe010811f000500867b18020807b0e741f780748043000413b80211c2900d61c98034807302a465b8082806b00e4953803f006a010400d83d5002610543f7803d0f2e48ac02140358072017c01a4041807200d4015804102c6017c04c4041807e00e401a839500be02a40a2818100e2006a01fc039006a101c34585bd110a13347ef811101ce04d201bc04501a100d601b80350073034c031874b011500de01a80d300c602641858260806b01ec08f83930023006c0418039006a00dc008802b035602a48e7800f18da052a01cc039004900f601580a8807300d41d1815c806f004404c8035005a3eec02083a5004900d601a8099003600c405d4035807a026400d8031015200d42cd803902c608fc3ce8036806b02a40d581a701461e7401a4039803600c401c403d8376004604c801104c100e69a580a8802300b400d8031016a006c0198010806f01140bc4035808a0502015c05b1ec6067401a830b015a006c03a802a806b0c2c0818031003500ae7a68db2805301940544001807216d4269827d005200ac01b8c35009200d40008b45005600a401a805d005600a401a917900d62c72000c04900d6012c02c8001007a00fc600403d80ae0e8c025400180960fdc02b803d0a8e00ac0148001172205a45d287f104fe07b40308b5080b300e43968048809700ac0148c508093012c02483d5005600a402b803500de2d1402c8af680df012c03c8049005600a402b83f700de2324627406f80920fdc025800100ae00a4015841b00de059c5d6404b80f2012401a8029005600045588a9315be2ba41fb804a809300a40158037186900f60148049005600dc0008057007a2e7c6148acd146601e4619879f113200a4000802b006e3e145cf40498072458401a8029005600f40008049175a2d14627829315bd0126015803500520174000803d00ae0f5420a87ef0f2e4b9c558804b15d100fe2cc8362805700e46918565007100a603c803f005201ac02b8037000200ac5698c391746025414e402b810209c402b4029807200a45c68731233100a6000803700ae0204024803f0f5e00a45588abb153a00ac5654029806e015c01486fd0f32021441182b7185d021601b8bec810302140408057006a000401c8089152e2ac4546867b0e8245f45a240898d2e037c0448039017a1eaa044c8ad00710216040803500d62a62040c057006a00e40408085011202340ad8167168a167c904838f08ce0e843f78797007216748388cbf017e19d426c81f4811b42cc1d0408980ae00041f08035007215ac5a2816700b22bec14e8af2810b00d401b8b36810300d401f8b4500ae152c01a80010102))) (q (q (ReplayFast.packedGroup 4 0xb420987ef0032232402980248017000c00d80011d750026015800300360024007800b015d003e0048035073d00260288003801e0e7408f80ad0006003c004803d1b65003e0168003023e0044354802907aa103c3f687ef0f2e223c041800f040a00cc120801f0ada00c4054859d0dfa41c4915816b02be03046b68f7916e61834376834d0eda087c336867f00aa21846d7808708a1003e041802700061aa41ea8029081e1fbc44787970fda1f6c08f8011042e02d40e0802b015200e410186fd20e248ac6b68f79003e0564011816b01821834378800f0cda0074384804c804f00bc01880a90052009a017c0350006007c01980b48053092c01a8246804f0f54001811f00ee004200ec7970dfa080c0af80231a5a3e5433680670cfe219422a40038006009c00f4003803a00fc0018041005e02d401d81db005238fc01a840303ae3a1a017c2770082000c04180a9023e00fc00782a90f2a1f6c05a8035038206a404d802e808300ec0018083005202a408f803f001e076c11181a5008209dc2ce8722808339a40538e3e800700fc0ed830b00060e4c027403f801602d401f8393003900fe00e803b002e070419981a30492081449783db004a00fc17287e1017209dc14c8401246100fe3ca82a90043098c05440038042000c08f803d03f9) (ReplayFast.packedGroup 3 0xe64008401d800a1d2a009c00b000b0074001801b089e004c00880030036004c00e84d5000a00da00ec013003a0e3c008401d802600441ca8021003a004c001801b09aa00040a2816326e640f48c98f1f1f864d3c03440218026003200ec013023200340098395002100668c780a8802f002405a801704861432009c399000601f400d400d801202d40ae92590fde223c1ea87af031600a4006801700fe32dc010400d8022000c00d825d00190046001801b0002002c26a8105258a099474b400b8e96002a007c00300d90026001801b0012438c007400987360022007c003003600ac05483e11f76004c03180d309aa)) (q (ReplayFast.packedGroup 2 0x6c8c782610006006c00a800103b6001c206800c800f00b41c980070002076c004801104be092400280010006006c00b8018800b00141cc800a800f002405a4001803e000400180fd0035000600f839d003a003c003800501a60024001801b000201cc0238f42800f004c1c980050022008439780068043) (q (ReplayFast.packedGroup 1 0x40048ee11dea02dc0588ec905ea3712004c0050e621ccc7708ef501663b4a000c56b0001001e2b28000800b132c000400382e6000600980050006) (ReplayFast.packedGroup 0 0x600143988733000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29041 : (runProg 6 (evenMask 217) (s29041,get4 s29041 0) p29041).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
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
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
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
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h16 h24 h62 h63 h64 h80 h84 h92 h100 h102 h103 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s29041 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3639,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z613 u80 80),(R (R (R Z4867 u63 63) u100 100) u127 127),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1581 93),(R (R Z5649 u63 63) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2521 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3853,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z984 u84 84),Z5047,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1836,Z6008,Z1836,Z1836⟩,⟨(R u102 Z2763 102),(R (R Z7398 u16 16) u80 80),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R u103 Z330 103),Z4226,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1183,Z5211,Z1183,Z1183⟩,⟨Z2164,(R (R Z6344 u16 16) u80 80),Z2164,Z2164⟩,⟨(R u124 Z2988 124),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z498,(R (R (R Z4588 u63 63) u100 100) u127 127),Z498,Z498⟩,⟨(R u92 Z1392 92),(R (R (R Z5411 u63 63) u84 84) u127 127),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u109 Z2316 109),Z6668,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3691,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z722,Z4917,Z722,Z722⟩,⟨Z1647,(R Z5711 u100 100),Z1647,Z1647⟩,⟨(R u113 Z2554 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z172,Z3975,Z172,Z172⟩,⟨Z1065,(R Z5082 u84 84),Z1065,Z1065⟩,⟨(R u102 (R Z1972 u101 101) 102),Z6160,(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨(R u103 Z2823 103),(R (R Z7417 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z354,(R (R (R Z4309 u63 63) u84 84) u127 127),Z354,Z354⟩,⟨Z1243,(R (R Z5246 u63 63) u127 127),Z1243,Z1243⟩,⟨Z2198,Z6426,Z2198,Z2198⟩,⟨(R u124 (R u92 Z3087 92) 124),Z7532,(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨Z516,(R (R Z4719 u63 63) u127 127),Z516,Z516⟩,⟨(R u29 Z1468 29),Z5459,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6754,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3760,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4959,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u102 Z1756 102),(R (R (R Z5773 u63 63) u100 100) u127 127),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2602 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z249,Z4067,Z249,Z249⟩,⟨Z1122,(R (R Z5126 u63 63) u127 127),Z1122,Z1122⟩,⟨Z2048,Z6244,Z2048,Z2048⟩,⟨Z2874,(R (R Z7446 u16 16) u80 80),Z2874,Z2874⟩⟩,⟨⟨(R Z400 u80 80),Z4422,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u93 Z1293 93),Z5292,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2239,Z6534,Z2239,Z2239⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7672 u24 24) u64 64),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z547,Z4757,Z547,Z547⟩,⟨(R u93 Z1494 93),(R (R Z5520 u63 63) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2440,(R (R Z6790 u16 16) u80 80),Z2440,Z2440⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3810,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z932 u84 84),Z5005,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1820,Z5956,Z1820,Z1820⟩,⟨(R Z2652 u60 60),Z7280,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u102 Z289 102),Z4142,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1147,Z5173,Z1147,Z1147⟩,⟨(R u45 Z2084 45),(R (R Z6312 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u49 Z2895 49),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z466,(R Z4514 u100 100),Z466,Z466⟩,⟨(R u92 Z1347 92),(R (R (R Z5351 u63 63) u84 84) u127 127),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u124 Z2271 124),Z6580,(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3328⟩,⟨⟨Z574,(R Z4828 u100 100),Z574,Z574⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5583 u63 63) u127 127),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2499 49),Z6842,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3647,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4897 u63 63) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1593 93),(R Z5665 u100 100),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2525 49),(R (R Z6940 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z147,Z3866,Z147,Z147⟩,⟨Z992,Z5058,Z992,Z992⟩,⟨Z1844,Z6024,Z1844,Z1844⟩,⟨Z2773,(R (R Z7403 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z334,(R (R Z4250 u63 63) u127 127),Z334,Z334⟩,⟨Z1197,Z5217,Z1197,Z1197⟩,⟨Z2177,Z6350,Z2177,Z2177⟩,⟨Z3019,Z7494,Z3019,Z3019⟩⟩,⟨⟨Z503,Z4659,Z503,Z503⟩,⟨Z1412,Z5426,Z1412,Z1412⟩,⟨(R u109 Z2321 109),(R Z6688 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z747 u16 16),Z4930,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5732,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2558 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z4010 u100 100),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u93 Z1082 93),Z5091,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2008 103),(R (R Z6176 u16 16) u80 80),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2840,(R (R (R Z7424 u16 16) u24 24) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4319,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R Z1250 u84 84),Z5254,(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨Z2217,Z6440,Z2217,Z2217⟩,⟨(R u124 (R u92 Z3093 92) 124),Z7555,(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨Z522,(R Z4735 u84 84),Z522,Z522⟩,⟨(R u29 Z1477 29),(R Z5469 u100 100),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z6758,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3764,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4974,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1765,(R (R (R Z5782 u63 63) u100 100) u127 127),Z1765,Z1765⟩,⟨(R u113 Z2613 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4082 u100 100),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1133,(R Z5138 u100 100),Z1133,Z1133⟩,⟨(R (R Z2054 u38 38) u39 39),Z6284,(R (R Z2054 u38 38) u39 39),(R (R Z2054 u38 38) u39 39)⟩,⟨Z2879,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2879,Z2879⟩⟩,⟨⟨(R Z404 u80 80),Z4443,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1315,Z5299,Z1315,Z1315⟩,⟨Z2243,Z6544,Z2243,Z2243⟩,⟨Z3310,Z7733,Z3310,Z3310⟩⟩,⟨⟨Z554,Z4777,Z554,Z554⟩,⟨(R u93 Z1498 93),Z5537,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6805 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3818,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z941,(R (R Z5011 u63 63) u127 127),Z941,Z941⟩,⟨Z1824,(R (R Z5970 u16 16) u80 80),Z1824,Z1824⟩,⟨(R u49 Z2682 49),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u102 Z293 102),Z4162,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1167,Z5179,Z1167,Z1167⟩,⟨(R u109 Z2121 109),(R (R Z6320 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2939 113),(R (R Z7471 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z475,Z4534,Z475,Z475⟩,⟨Z1358,(R Z5368 u84 84),Z1358,Z1358⟩,⟨(R u124 Z2278 124),Z6612,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3339⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z4837 u63 63) u127 127),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u93 Z1531 93),Z5601,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2506 113),Z6856,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3656,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z694 u16 16),Z4906,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z5671 u63 63) u100 100) u127 127),(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2529 49),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z159,Z3875,Z159,Z159⟩,⟨(R (R Z1010 u24 24) u28 28),(R Z5063 u100 100),(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨(R u102 Z1963 102),Z6052,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2787,(R (R Z7408 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u103 Z341 103),(R Z4262 u84 84),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1229,Z5229,Z1229,Z1229⟩,⟨Z2184,Z6392,Z2184,Z2184⟩,⟨(R (R Z3024 u60 60) u63 63),(R Z7505 u24 24),(R (R Z3024 u60 60) u63 63),(R (R Z3024 u60 60) u63 63)⟩⟩,⟨⟨Z507,Z4679,Z507,Z507⟩,⟨(R u92 Z1445 92),Z5437,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨Z2329,(R Z6708 u64 64),Z2329,Z2329⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3733,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z771 u80 80),(R (R Z4936 u63 63) u127 127),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5738,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2577 49),Z7085,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4034,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1101,(R (R Z5101 u63 63) u127 127),Z1101,Z1101⟩,⟨(R u103 Z2022 103),Z6208,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2852,(R (R (R Z7428 u16 16) u24 24) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z382,Z4346,Z382,Z382⟩,⟨Z1254,Z5262,Z1254,Z1254⟩,⟨Z2223,(R Z6460 u24 24),Z2223,Z2223⟩,⟨(R u124 (R u92 Z3097 92) 124),(R (R Z7577 u24 24) u64 64),(R u124 (R u92 Z3097 92) 124),(R u124 (R u92 Z3097 92) 124)⟩⟩,⟨⟨Z538,Z4740,Z538,Z538⟩,⟨(R u93 Z1486 93),Z5490,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2395 45),(R (R Z6780 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3773,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z897,Z4986,Z897,Z897⟩,⟨(R Z1788 u39 39),(R (R Z5842 u63 63) u127 127),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2617 113),Z7212,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z281,Z4097,Z281,Z281⟩,⟨Z1137,Z5144,Z1137,Z1137⟩,⟨(R u103 Z2064 103),(R (R Z6296 u16 16) u80 80),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2884,(R (R Z7459 u16 16) u80 80),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4465 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1328 u28 28),(R Z5321 u84 84),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2251,Z6556,Z2251,Z2251⟩,⟨Z3319,(R Z7747 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z559,(R (R (R Z4798 u63 63) u84 84) u127 127),Z559,Z559⟩,⟨(R u29 Z1502 29),(R Z5547 u100 100),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2482,(R Z6819 u24 24),Z2482,Z2482⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3829,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z953,(R Z5017 u100 100),Z953,Z953⟩,⟨Z1828,Z5978,Z1828,Z1828⟩,⟨(R u113 Z2720 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z308,(R Z4190 u84 84),Z308,Z308⟩,⟨(R Z1172 u24 24),(R (R Z5189 u63 63) u127 127),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2136,(R (R Z6328 u16 16) u80 80),Z2136,Z2136⟩,⟨(R u62 Z2953 62),(R (R Z7475 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z486,(R Z4561 u100 100),Z486,Z486⟩,⟨Z1376,(R (R Z5377 u84 84) u100 100),Z1376,Z1376⟩,⟨(R Z2290 u100 100),Z6636,(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3352⟩,⟨⟨(R u92 Z594 92),(R Z4849 u100 100),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1553,(R Z5612 u100 100),Z1553,Z1553⟩,⟨(R u113 Z2510 113),(R Z6873 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3668,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z718 u80 80),(R Z4911 u100 100),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R Z5697 u63 63) u127 127),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2549 113),Z6957,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z164,Z3879,Z164,Z164⟩,⟨Z1042,(R (R Z5072 u63 63) u127 127),Z1042,Z1042⟩,⟨(R u102 Z1968 102),Z6120,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u103 Z2816 103),(R (R Z7413 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4275 u84 84) u100 100),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1236,Z5236,Z1236,Z1236⟩,⟨Z2188,Z6412,Z2188,Z2188⟩,⟨Z3041,Z7524,Z3041,Z3041⟩⟩,⟨⟨Z511,(R (R Z4705 u63 63) u127 127),Z511,Z511⟩,⟨(R u124 (R u92 Z1452 92) 124),Z5449,(R u124 (R u92 Z1452 92) 124),(R u124 (R u92 Z1452 92) 124)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6734,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3741,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z776,(R (R (R Z4951 u63 63) u84 84) u127 127),Z776,Z776⟩,⟨(R Z1735 u38 38),(R (R Z5749 u63 63) u127 127),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2587 49),(R Z7110 u24 24),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4050,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1114,(R (R Z5114 u63 63) u127 127),Z1114,Z1114⟩,⟨(R u103 (R Z2027 u101 101) 103),Z6228,(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨Z2870,(R (R (R Z7432 u16 16) u24 24) u80 80),Z2870,Z2870⟩⟩,⟨⟨Z391,(R (R Z4367 u63 63) u127 127),Z391,Z391⟩,⟨(R u93 Z1281 93),(R Z5271 u100 100),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2232,(R Z6476 u24 24),Z2232,Z2232⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7644 u24 24),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z543,Z4746,Z543,Z543⟩,⟨(R u93 Z1490 93),(R (R Z5498 u63 63) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6785 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3795,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z927,(R Z4992 u100 100),Z927,Z927⟩,⟨(R u103 Z1809 103),(R (R Z5856 u63 63) u127 127),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2647,(R Z7231 u24 24),Z2647,Z2647⟩⟩,⟨⟨Z285,(R (R Z4119 u63 63) u127 127),Z285,Z285⟩,⟨Z1143,(R Z5152 u100 100),Z1143,Z1143⟩,⟨(R u102 Z2071 102),(R (R (R Z6302 u16 16) u24 24) u80 80),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2888,(R (R Z7463 u16 16) u80 80),Z2888,Z2888⟩⟩,⟨⟨Z455,Z4486,Z455,Z455⟩,⟨(R u92 Z1335 92),(R (R (R Z5339 u63 63) u84 84) u127 127),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2260,Z6572,Z2260,Z2260⟩,⟨Z3324,Z7797,Z3324,Z3324⟩⟩,⟨⟨Z563,Z4813,Z563,Z563⟩,⟨(R u29 Z1506 29),Z5572,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2486 u80 80),(R (R Z6828 u24 24) u64 64),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3845,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z959,(R (R Z5041 u63 63) u127 127),Z959,Z959⟩,⟨Z1832,Z5996,Z1832,Z1832⟩,⟨(R u62 Z2743 62),Z7310,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R Z323 u39 39),Z4210,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1179,(R Z5203 u84 84),Z1179,Z1179⟩,⟨Z2156,(R (R Z6338 u16 16) u80 80),Z2156,Z2156⟩,⟨(R Z2970 u60 60),(R (R (R Z7482 u16 16) u64 64) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z492,(R Z4575 u100 100),Z492,Z492⟩,⟨(R Z1383 u28 28),(R Z5398 u84 84),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2305 45),(R Z6652 u64 64),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3373⟩,⟨⟨(R u92 Z605 92),(R (R Z4858 u63 63) u127 127),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u29 Z1564 29),(R (R Z5637 u63 63) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2514 113),Z6918,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3642,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4884,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1582 93),Z5658,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2522,(R (R Z6937 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z139,Z3854,Z139,Z139⟩,⟨(R Z985 u84 84),(R (R Z5050 u63 63) u127 127),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1837,Z6012,Z1837,Z1837⟩,⟨Z2764,(R (R (R Z7399 u16 16) u24 24) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z331,Z4227,Z331,Z331⟩,⟨Z1193,(R Z5212 u100 100),Z1193,Z1193⟩,⟨Z2171,(R (R (R Z6345 u16 16) u64 64) u80 80),Z2171,Z2171⟩,⟨Z2992,(R (R (R Z7488 u16 16) u64 64) u80 80),Z2992,Z2992⟩⟩,⟨⟨Z500,Z4650,Z500,Z500⟩,⟨(R u92 Z1394 92),(R (R (R Z5414 u63 63) u84 84) u127 127),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u109 Z2317 109),(R Z6672 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3710,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z724,(R (R Z4920 u63 63) u127 127),Z724,Z724⟩,⟨(R u92 Z1650 92),(R Z5712 u100 100),(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨(R u113 Z2555 113),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z178,Z3983,Z178,Z178⟩,⟨(R u93 Z1070 93),(R Z5083 u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u102 (R Z1973 u101 101) 102),Z6164,(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨(R u103 Z2829 103),(R (R Z7419 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z357,(R (R (R Z4310 u63 63) u84 84) u127 127),Z357,Z357⟩,⟨Z1247,(R Z5248 u100 100),Z1247,Z1247⟩,⟨Z2199,Z6428,Z2199,Z2199⟩,⟨(R u124 (R u92 Z3088 92) 124),Z7533,(R u124 (R u92 Z3088 92) 124),(R u124 (R u92 Z3088 92) 124)⟩⟩,⟨⟨Z518,(R (R Z4720 u63 63) u127 127),Z518,Z518⟩,⟨(R u29 Z1473 29),(R (R Z5463 u63 63) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2359 109),Z6755,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3761,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4961,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u102 Z1757 102),(R Z5774 u100 100),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2604 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z255,Z4070,Z255,Z255⟩,⟨Z1124,Z5127,Z1124,Z1124⟩,⟨Z2049,(R Z6248 u24 24),Z2049,Z2049⟩,⟨Z2875,(R (R Z7447 u16 16) u80 80),Z2875,Z2875⟩⟩,⟨⟨(R Z401 u80 80),Z4427,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u93 Z1299 93),Z5293,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2240,Z6536,Z2240,Z2240⟩,⟨(R u124 Z3307 124),(R (R Z7677 u24 24) u64 64),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨Z548,(R Z4758 u100 100),Z548,Z548⟩,⟨(R u93 Z1495 93),Z5527,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2446,(R (R Z6791 u16 16) u80 80),Z2446,Z2446⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3811,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z933 u84 84),Z5006,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1821,Z5960,Z1821,Z1821⟩,⟨(R u124 Z2659 124),(R Z7291 u64 64),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z290,Z4143,Z290,Z290⟩,⟨Z1148,Z5174,Z1148,Z1148⟩,⟨(R u109 Z2110 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u49 Z2902 49),(R (R Z7468 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z470,Z4526,Z470,Z470⟩,⟨(R u92 Z1348 92),(R (R Z5353 u84 84) u100 100),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2272,(R Z6600 u64 64),Z2272,Z2272⟩,Z3333⟩,⟨⟨Z580,Z4831,Z580,Z580⟩,⟨(R u93 Z1527 93),Z5593,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2500 49),(R Z6847 u64 64),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3649,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4900 u63 63) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1604 u127 127),(R Z5666 u100 100),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2526 49),(R (R Z6941 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z148,Z3868,Z148,Z148⟩,⟨Z993,Z5059,Z993,Z993⟩,⟨(R (R Z1894 u38 38) u39 39),(R Z6028 u64 64),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u102 Z2776 102),(R (R Z7404 u16 16) u80 80),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z4251 u63 63) u127 127),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1198,(R (R Z5221 u63 63) u127 127),Z1198,Z1198⟩,⟨Z2180,Z6352,Z2180,Z2180⟩,⟨(R (R Z3021 u60 60) u63 63),Z7495,(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩,⟨⟨Z504,(R (R Z4669 u63 63) u127 127),Z504,Z504⟩,⟨(R u92 Z1440 92),(R (R Z5430 u63 63) u127 127),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u109 Z2323 109),Z6692,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3420⟩⟩,⟨⟨⟨Z35,Z3725,Z35,Z35⟩,⟨(R Z748 u16 16),Z4931,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5733,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2574,(R (R Z7080 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z4022,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u93 Z1083 93),Z5095,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2009 103),Z6184,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2841,(R (R (R Z7425 u16 16) u24 24) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4322,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1251,(R (R Z5257 u63 63) u127 127),Z1251,Z1251⟩,⟨Z2219,Z6444,Z2219,Z2219⟩,⟨(R u124 (R u92 Z3094 92) 124),(R Z7556 u64 64),(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩,⟨⟨Z531,Z4737,Z531,Z531⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R (R Z5472 u63 63) u100 100) u127 127),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2382,(R Z6763 u64 64),Z2382,Z2382⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3765,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4978 u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1785,(R (R (R Z5785 u63 63) u100 100) u127 127),Z1785,Z1785⟩,⟨(R u113 Z2614 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z275,(R Z4083 u100 100),Z275,Z275⟩,⟨Z1134,Z5141,Z1134,Z1134⟩,⟨(R u103 (R u102 Z2058 102) 103),Z6288,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨Z2881,(R (R Z7453 u16 16) u80 80),Z2881,Z2881⟩⟩,⟨⟨(R Z405 u80 80),Z4447,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1316,(R (R Z5302 u63 63) u127 127),Z1316,Z1316⟩,⟨Z2246,Z6546,Z2246,Z2246⟩,⟨(R (R Z3314 u126 126) u127 127),Z7735,(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨Z555,(R (R Z4783 u63 63) u127 127),Z555,Z555⟩,⟨(R u93 Z1499 93),(R (R Z5541 u63 63) u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6806 u24 24),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3820,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z942,(R Z5014 u100 100),Z942,Z942⟩,⟨Z1825,(R (R Z5972 u16 16) u80 80),Z1825,Z1825⟩,⟨(R u49 Z2687 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z294,Z4175,Z294,Z294⟩,⟨(R Z1169 u24 24),(R (R Z5182 u63 63) u127 127),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 Z2122 109),(R (R Z6322 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2942,(R (R Z7472 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z476,(R (R Z4549 u63 63) u127 127),Z476,Z476⟩,⟨Z1360,(R (R (R Z5372 u63 63) u84 84) u127 127),Z1360,Z1360⟩,⟨(R u124 Z2280 124),Z6620,(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3340⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4839 u100 100),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u93 Z1532 93),Z5603,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2507 113),Z6857,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3660,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z695 u16 16),Z4908,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5688,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2530 49),Z6949,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z160,Z3876,Z160,Z160⟩,⟨(R (R Z1011 u24 24) u28 28),Z5067,(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨(R u102 Z1965 102),Z6062,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2794,(R (R Z7409 u16 16) u80 80),Z2794,Z2794⟩⟩,⟨⟨(R u103 Z342 103),(R Z4266 u84 84),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1230,Z5230,Z1230,Z1230⟩,⟨Z2185,(R Z6400 u64 64),Z2185,Z2185⟩,⟨(R u124 Z3028 124),(R Z7510 u24 24),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z508,(R (R Z4689 u63 63) u127 127),Z508,Z508⟩,⟨(R u124 (R u92 Z1446 92) 124),Z5438,(R u124 (R u92 Z1446 92) 124),(R u124 (R u92 Z1446 92) 124)⟩,⟨(R u45 Z2330 45),(R (R Z6716 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3735,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z772 u80 80),(R Z4939 u84 84),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5739,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2578 49),Z7086,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4045 u63 63) u127 127),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1102,Z5104,Z1102,Z1102⟩,⟨(R u103 (R Z2024 u101 101) 103),Z6212,(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R (R Z7429 u16 16) u24 24) u80 80),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z385,Z4350,Z385,Z385⟩,⟨(R u29 Z1255 29),Z5263,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2224,(R Z6464 u24 24),Z2224,Z2224⟩,⟨(R u124 (R u92 Z3098 92) 124),Z7612,(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩,⟨⟨Z539,(R Z4741 u100 100),Z539,Z539⟩,⟨(R u93 Z1487 93),(R (R Z5493 u63 63) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2409 109),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3774,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z906,Z4987,Z906,Z906⟩,⟨Z1789,Z5843,Z1789,Z1789⟩,⟨Z2626,(R Z7215 u24 24),Z2626,Z2626⟩⟩,⟨⟨(R u102 Z282 102),Z4107,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1139,(R (R Z5147 u63 63) u127 127),Z1139,Z1139⟩,⟨(R u103 Z2065 103),(R (R Z6298 u16 16) u80 80),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2885,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4466 u63 63) u127 127),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1329 u28 28),(R Z5322 u84 84),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2253,Z6560,Z2253,Z2253⟩,⟨Z3320,Z7748,Z3320,Z3320⟩⟩,⟨⟨Z560,Z4799,Z560,Z560⟩,⟨(R u29 Z1503 29),(R (R (R Z5550 u63 63) u100 100) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2483 u80 80),(R Z6820 u24 24),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3830,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z954,(R (R (R Z5020 u63 63) u100 100) u127 127),Z954,Z954⟩,⟨Z1829,Z5980,Z1829,Z1829⟩,⟨(R Z2731 u101 101),(R (R Z7305 u16 16) u80 80),(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨Z314,(R Z4191 u84 84),Z314,Z314⟩,⟨(R Z1173 u24 24),(R Z5193 u84 84),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2150,(R (R Z6332 u16 16) u80 80),Z2150,Z2150⟩,⟨(R u62 Z2963 62),(R (R Z7477 u16 16) u80 80),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z488,(R Z4562 u100 100),Z488,Z488⟩,⟨Z1380,(R (R Z5378 u84 84) u100 100),Z1380,Z1380⟩,⟨(R u45 Z2297 45),Z6640,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3357⟩,⟨⟨(R u92 Z599 92),Z4852,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u29 Z1554 29),(R Z5613 u100 100),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2511 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3670,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z719 u80 80),Z4914,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u92 Z1637 92),(R (R Z5701 u63 63) u127 127),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R u113 Z2550 113),(R Z6974 u24 24),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z165,Z3881,Z165,Z165⟩,⟨(R u29 Z1044 29),(R Z5075 u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u102 Z1969 102),Z6132,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2817,(R (R Z7414 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨(R u103 Z346 103),(R Z4286 u84 84),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1237,Z5240,Z1237,Z1237⟩,⟨Z2189,Z6416,Z2189,Z2189⟩,⟨(R u124 (R u92 Z3082 92) 124),Z7525,(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨Z512,(R (R Z4706 u63 63) u127 127),Z512,Z512⟩,⟨(R u124 (R u92 Z1455 92) 124),(R (R Z5453 u63 63) u127 127),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u45 Z2336 45),(R Z6736 u24 24),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z830,Z4953,Z830,Z830⟩,⟨Z1736,(R Z5768 u100 100),Z1736,Z1736⟩,⟨(R u49 Z2588 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4051,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1116 u24 24),Z5116,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u103 (R Z2029 u101 101) 103),(R Z6232 u64 64),(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨Z2871,(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),Z2871,Z2871⟩⟩,⟨⟨Z392,Z4402,Z392,Z392⟩,⟨(R u93 Z1286 93),(R Z5272 u100 100),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2236,(R Z6484 u24 24),Z2236,Z2236⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7645 u24 24),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z544,(R (R Z4750 u63 63) u127 127),Z544,Z544⟩,⟨(R u93 Z1491 93),(R (R Z5502 u63 63) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2421 109),(R (R Z6786 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3797,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z928,Z4997,Z928,Z928⟩,⟨(R u103 Z1810 103),(R (R Z5859 u63 63) u127 127),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R Z2649 u60 60),Z7248,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u102 Z286 102),Z4123,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1144,(R Z5153 u100 100),Z1144,Z1144⟩,⟨(R u102 Z2072 102),(R (R (R Z6304 u16 16) u24 24) u80 80),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2889,(R (R Z7464 u16 16) u80 80),Z2889,Z2889⟩⟩,⟨⟨Z459,Z4487,Z459,Z459⟩,⟨(R u92 Z1336 92),(R (R Z5342 u84 84) u100 100),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R Z2265 u60 60),Z6574,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3325,(R Z7807 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z565,Z4814,Z565,Z565⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5573,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R Z2487 u80 80),Z6839,(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3847,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z960,Z5042,Z960,Z960⟩,⟨Z1833,Z6000,Z1833,Z1833⟩,⟨(R u62 Z2749 62),Z7314,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R Z325 u39 39),Z4211,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1180,(R Z5204 u84 84),Z1180,Z1180⟩,⟨Z2157,(R (R Z6340 u16 16) u80 80),Z2157,Z2157⟩,⟨(R u124 Z2975 124),(R (R Z7484 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z495,(R (R (R Z4585 u63 63) u100 100) u127 127),Z495,Z495⟩,⟨(R u92 Z1388 92),(R (R (R Z5402 u63 63) u84 84) u127 127),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6656,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3375⟩,⟨⟨Z606,(R Z4861 u100 100),Z606,Z606⟩,⟨(R u29 Z1565 29),Z5638,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2515 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3644,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z4888 u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1590 93),Z5659,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2523 49),(R (R Z6938 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z141,Z3855,Z141,Z141⟩,⟨(R Z986 u84 84),(R (R Z5053 u63 63) u127 127),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1838,Z6016,Z1838,Z1838⟩,⟨(R u102 Z2770 102),(R (R Z7401 u16 16) u80 80),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z332,Z4231,Z332,Z332⟩,⟨Z1195,Z5215,Z1195,Z1195⟩,⟨Z2173,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2173,Z2173⟩,⟨(R Z2997 u126 126),(R Z7489 u24 24),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z501,Z4651,Z501,Z501⟩,⟨(R u92 Z1395 92),(R Z5421 u100 100),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 Z2318 109),Z6676,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3715,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z745 u16 16),Z4925,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1656 u80 80),(R Z5713 u100 100),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2556 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z188 u84 84),(R Z3986 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u93 Z1076 93),(R (R (R Z5087 u63 63) u84 84) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u102 (R Z1974 u101 101) 102),Z6172,(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨(R u103 Z2832 103),(R (R Z7421 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z360,Z4317,Z360,Z360⟩,⟨(R Z1248 u84 84),Z5252,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z2209,Z6432,Z2209,Z2209⟩,⟨(R u124 Z3090 124),Z7546,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z519,Z4733,Z519,Z519⟩,⟨(R u29 Z1474 29),(R Z5466 u100 100),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6756,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3762,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4962,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1758,(R Z5775 u100 100),Z1758,Z1758⟩,⟨(R u113 Z2605 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z258,Z4071,Z258,Z258⟩,⟨Z1128,Z5133,Z1128,Z1128⟩,⟨Z2050,Z6256,Z2050,Z2050⟩,⟨Z2876,(R (R Z7450 u16 16) u80 80),Z2876,Z2876⟩⟩,⟨⟨Z402,(R Z4430 u100 100),Z402,Z402⟩,⟨Z1304,(R (R Z5297 u63 63) u127 127),Z1304,Z1304⟩,⟨Z2241,Z6540,Z2241,Z2241⟩,⟨(R u124 Z3308 124),(R (R Z7681 u24 24) u64 64),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨Z550,Z4761,Z550,Z550⟩,⟨(R u93 Z1496 93),(R (R Z5531 u63 63) u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2456 u64 64),(R (R (R Z6792 u16 16) u64 64) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3813,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z934,Z5007,Z934,Z934⟩,⟨Z1822,Z5964,Z1822,Z1822⟩,⟨(R u124 Z2665 124),(R (R Z7293 u16 16) u80 80),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u102 Z291 102),Z4146,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1160,(R (R Z5177 u63 63) u127 127),Z1160,Z1160⟩,⟨(R u109 Z2115 109),(R (R Z6316 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u49 Z2908 49),(R (R Z7469 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z471,Z4527,Z471,Z471⟩,⟨(R u92 Z1349 92),(R Z5358 u84 84),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u124 Z2274 124),Z6604,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3335⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4833,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u93 Z1528 93),(R (R Z5597 u63 63) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2502 49),Z6848,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4904,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1606,(R Z5667 u100 100),Z1606,Z1606⟩,⟨(R u49 Z2527 49),(R (R Z6943 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z152,Z3873,Z152,Z152⟩,⟨Z999,Z5060,Z999,Z999⟩,⟨(R u102 Z1961 102),(R (R Z6042 u16 16) u80 80),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u102 Z2779 102),(R (R Z7405 u16 16) u80 80),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u103 Z336 103),(R Z4254 u84 84),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1199,(R Z5225 u100 100),Z1199,Z1199⟩,⟨Z2182,(R Z6356 u24 24),Z2182,Z2182⟩,⟨(R (R Z3022 u60 60) u63 63),(R Z7500 u64 64),(R (R Z3022 u60 60) u63 63),(R (R Z3022 u60 60) u63 63)⟩⟩,⟨⟨Z505,(R (R Z4670 u63 63) u127 127),Z505,Z505⟩,⟨(R u92 Z1442 92),Z5432,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u109 Z2324 109),Z6696,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3726,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z767,Z4932,Z767,Z767⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5734,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2575,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z4026,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1091,Z5096,Z1091,Z1091⟩,⟨(R u103 Z2010 103),(R Z6188 u24 24),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2843,(R (R (R Z7426 u16 16) u24 24) u80 80),Z2843,Z2843⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4330 u100 100),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R Z1252 u84 84),(R Z5258 u100 100),(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨Z2220,(R Z6448 u64 64),Z2220,Z2220⟩,⟨(R u124 Z3095 124),(R Z7575 u24 24),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z532,Z4738,Z532,Z532⟩,⟨(R u93 Z1484 93),Z5488,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2383 45),(R (R Z6764 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3767,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z883,Z4980,Z883,Z883⟩,⟨(R Z1786 u39 39),Z5838,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2615 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z276,Z4094,Z276,Z276⟩,⟨Z1135,Z5142,Z1135,Z1135⟩,⟨(R u103 (R u102 Z2059 102) 103),(R Z6292 u64 64),(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,⟨Z2882,(R (R Z7454 u16 16) u80 80),Z2882,Z2882⟩⟩,⟨⟨(R u1 Z408 1),Z4450,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1317,(R (R Z5306 u63 63) u127 127),Z1317,Z1317⟩,⟨Z2247,Z6548,Z2247,Z2247⟩,⟨Z3317,Z7741,Z3317,Z3317⟩⟩,⟨⟨Z556,(R (R Z4789 u84 84) u100 100),Z556,Z556⟩,⟨Z1500,(R Z5545 u100 100),Z1500,Z1500⟩,⟨(R (R Z2461 u16 16) u64 64),Z6811,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3540⟩⟩,⟨⟨⟨Z113,Z3821,Z113,Z113⟩,⟨Z943,(R Z5015 u100 100),Z943,Z943⟩,⟨Z1826,Z5974,Z1826,Z1826⟩,⟨(R u49 Z2688 49),(R (R Z7299 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z300,(R (R Z4186 u63 63) u127 127),Z300,Z300⟩,⟨(R Z1170 u24 24),Z5183,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u109 Z2128 109),(R (R Z6324 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2946,(R (R (R Z7473 u16 16) u64 64) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z478,(R (R Z4550 u63 63) u127 127),Z478,Z478⟩,⟨Z1374,(R (R Z5375 u84 84) u100 100),Z1374,Z1374⟩,⟨(R u124 Z2284 124),Z6630,(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3349⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4844,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u93 Z1534 93),(R (R Z5607 u63 63) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2508 113),(R Z6862 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3661,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z696,Z4909,Z696,Z696⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5692 u63 63) u127 127),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2531 49),Z6952,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z161,Z3877,Z161,Z161⟩,⟨(R (R Z1014 u24 24) u28 28),Z5068,(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨(R u102 Z1966 102),Z6080,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R (R Z2808 u39 39) u63 63),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨Z343,(R Z4270 u84 84),Z343,Z343⟩,⟨Z1231,Z5231,Z1231,Z1231⟩,⟨Z2186,(R Z6401 u24 24),Z2186,Z2186⟩,⟨(R u124 Z3033 124),(R (R Z7511 u24 24) u64 64),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z509,(R (R Z4690 u63 63) u127 127),Z509,Z509⟩,⟨(R u124 (R u92 Z1449 92) 124),(R (R Z5442 u63 63) u127 127),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6719 u24 24),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3737,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z773 u80 80),(R (R Z4942 u84 84) u100 100),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1712,(R (R Z5742 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u49 Z2579 49),Z7089,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4046 u63 63) u127 127),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1105,Z5109,Z1105,Z1105⟩,⟨(R u103 (R Z2025 u101 101) 103),Z6220,(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R (R Z7430 u16 16) u24 24) u80 80),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z386,(R (R Z4365 u63 63) u127 127),Z386,Z386⟩,⟨(R u29 Z1261 29),Z5264,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2229,(R Z6468 u24 24),Z2229,Z2229⟩,⟨(R u124 Z3099 124),(R Z7622 u64 64),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z541,Z4744,Z541,Z541⟩,⟨(R u93 Z1488 93),Z5494,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6783 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3495⟩⟩,⟨⟨⟨Z87,Z3793,Z87,Z87⟩,⟨Z907,(R (R Z4990 u63 63) u127 127),Z907,Z907⟩,⟨(R Z1791 u39 39),(R (R Z5846 u63 63) u127 127),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2628,Z7224,Z2628,Z2628⟩⟩,⟨⟨(R u102 Z283 102),(R (R Z4117 u63 63) u127 127),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1140,(R Z5150 u100 100),Z1140,Z1140⟩,⟨(R u103 Z2066 103),(R (R Z6300 u16 16) u80 80),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2886,(R (R Z7461 u16 16) u80 80),Z2886,Z2886⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4467 u63 63) u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1330 u28 28),(R (R (R Z5326 u63 63) u84 84) u127 127),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2255,Z6564,Z2255,Z2255⟩,⟨Z3321,(R Z7758 u64 64),Z3321,Z3321⟩⟩,⟨⟨Z561,Z4802,Z561,Z561⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5567,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R Z2484 u80 80),(R Z6821 u24 24),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3842,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z955,Z5037,Z955,Z955⟩,⟨Z1830,(R Z5984 u24 24),Z1830,Z1830⟩,⟨Z2734,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z317,Z4194,Z317,Z317⟩,⟨Z1175,(R (R Z5198 u84 84) u100 100),Z1175,Z1175⟩,⟨Z2151,(R (R Z6336 u16 16) u80 80),Z2151,Z2151⟩,⟨(R u62 Z2964 62),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z489,(R Z4563 u100 100),Z489,Z489⟩,⟨(R Z1381 u28 28),(R (R (R (R Z5381 u63 63) u84 84) u100 100) u127 127),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2301 45),Z6644,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3359⟩,⟨⟨Z600,Z4854,Z600,Z600⟩,⟨(R u29 Z1555 29),(R (R (R Z5616 u63 63) u100 100) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2512 113),(R Z6889 u24 24),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3689,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z720 u80 80),Z4915,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1641,(R (R Z5704 u63 63) u127 127),Z1641,Z1641⟩,⟨(R u113 Z2551 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z166,Z3947,Z166,Z166⟩,⟨(R u29 Z1056 29),(R Z5077 u84 84),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u102 Z1970 102),Z6144,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u103 Z2819 103),(R (R Z7415 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z347,(R Z4294 u84 84),Z347,Z347⟩,⟨Z1241,Z5241,Z1241,Z1241⟩,⟨Z2193,Z6420,Z2193,Z2193⟩,⟨(R u124 (R u92 Z3085 92) 124),Z7527,(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩,⟨⟨Z513,(R (R Z4707 u63 63) u127 127),Z513,Z513⟩,⟨(R u124 (R u92 Z1458 92) 124),(R Z5454 u100 100),(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z6749 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4955,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1737 u38 38),(R Z5769 u100 100),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2589 49),(R (R Z7188 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z244 u101 101),(R Z4058 u84 84),(R Z244 u101 101),(R Z244 u101 101)⟩,⟨(R Z1117 u24 24),(R Z5117 u100 100),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2030,(R (R Z6234 u16 16) u80 80),Z2030,Z2030⟩,⟨Z2872,(R (R Z7444 u16 16) u80 80),Z2872,Z2872⟩⟩,⟨⟨Z395,(R (R Z4418 u63 63) u127 127),Z395,Z395⟩,⟨(R u93 Z1287 93),(R Z5273 u100 100),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2237,(R Z6488 u24 24),Z2237,Z2237⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z7651 u24 24) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z545,Z4751,Z545,Z545⟩,⟨(R u93 Z1492 93),(R (R Z5505 u63 63) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6787 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3799,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z930 u84 84),(R (R Z5001 u63 63) u127 127),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1815 u100 100),(R (R Z5865 u63 63) u127 127),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2650 u60 60),Z7249,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z287,(R Z4126 u84 84),Z287,Z287⟩,⟨Z1145,(R (R (R Z5156 u63 63) u100 100) u127 127),Z1145,Z1145⟩,⟨Z2076,(R (R Z6309 u16 16) u80 80),Z2076,Z2076⟩,⟨Z2891,(R (R Z7465 u16 16) u80 80),Z2891,Z2891⟩⟩,⟨⟨Z460,(R (R Z4510 u63 63) u127 127),Z460,Z460⟩,⟨(R u92 Z1344 92),(R Z5345 u84 84),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R Z2266 u60 60),Z6576,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3326⟩,⟨⟨Z567,Z4821,Z567,Z567⟩,⟨(R u29 Z1508 29),(R (R Z5576 u63 63) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2490 49),Z6840,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3848,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z962,Z5043,Z962,Z962⟩,⟨Z1834,Z6004,Z1834,Z1834⟩,⟨(R u62 Z2752 62),Z7316,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z328,(R Z4213 u100 100),Z328,Z328⟩,⟨Z1181,(R (R (R Z5207 u63 63) u84 84) u127 127),Z1181,Z1181⟩,⟨Z2158,(R (R Z6341 u16 16) u80 80),Z2158,Z2158⟩,⟨(R u124 Z2976 124),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z496,(R (R (R Z4586 u63 63) u100 100) u127 127),Z496,Z496⟩,⟨(R u92 Z1389 92),(R Z5403 u84 84),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u109 Z2313 109),Z6660,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3384⟩,⟨⟨(R u92 Z607 92),(R Z4862 u100 100),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u29 Z1567 29),(R (R Z5642 u63 63) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2517 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3645,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z4893 u63 63) u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1591 93),(R (R Z5662 u63 63) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2524 49),(R (R Z6939 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z146,Z3861,Z146,Z146⟩,⟨Z988,(R Z5057 u84 84),Z988,Z988⟩,⟨Z1840,Z6020,Z1840,Z1840⟩,⟨(R u102 Z2772 102),(R (R Z7402 u16 16) u80 80),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u103 Z333 103),Z4239,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1196,Z5216,Z1196,Z1196⟩,⟨Z2176,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2176,Z2176⟩,⟨Z2999,Z7491,Z2999,Z2999⟩⟩,⟨⟨Z502,Z4654,Z502,Z502⟩,⟨Z1406,Z5425,Z1406,Z1406⟩,⟨(R u109 Z2320 109),Z6680,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3716,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z746 u16 16),Z4926,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5716 u63 63) u100 100) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2557 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z189 u100 100),Z3998,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u93 Z1077 93),Z5089,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u102 (R Z1975 u101 101) 102),(R (R Z6174 u16 16) u80 80),(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R Z2835 u127 127),(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z366,Z4318,Z366,Z366⟩,⟨(R Z1249 u84 84),Z5253,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z2211,Z6436,Z2211,Z2211⟩,⟨(R u124 (R u92 Z3091 92) 124),Z7553,(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩,⟨⟨Z520,Z4734,Z520,Z520⟩,⟨(R u29 Z1475 29),(R Z5468 u100 100),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2362 109),Z6757,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4965 u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1762 u100 100),(R (R (R Z5778 u63 63) u100 100) u127 127),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2612 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z261,Z4078,Z261,Z261⟩,⟨Z1132,(R (R Z5137 u63 63) u127 127),Z1132,Z1132⟩,⟨(R (R Z2053 u38 38) u39 39),Z6268,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨Z2878,(R (R Z7451 u16 16) u80 80),Z2878,Z2878⟩⟩,⟨⟨(R Z403 u80 80),Z4442,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1307,Z5298,Z1307,Z1307⟩,⟨Z2242,Z6542,Z2242,Z2242⟩,⟨(R u124 Z3309 124),(R (R Z7686 u24 24) u64 64),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z551,(R (R Z4767 u63 63) u127 127),Z551,Z551⟩,⟨(R u93 Z1497 93),Z5535,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6799,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3814,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z936,Z5008,Z936,Z936⟩,⟨Z1823,Z5968,Z1823,Z1823⟩,⟨(R (R Z2677 u84 84) u100 100),(R (R Z7294 u16 16) u80 80),(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4151 u100 100),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1161,Z5178,Z1161,Z1161⟩,⟨(R u109 Z2116 109),(R (R Z6318 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2933 113),(R (R Z7470 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z472,Z4530,Z472,Z472⟩,⟨Z1353,(R (R Z5363 u84 84) u100 100),Z1353,Z1353⟩,⟨Z2275,Z6608,Z2275,Z2275⟩,Z3337⟩,⟨⟨(R Z587 u16 16),Z4834,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1529 93),(R Z5598 u100 100),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2505 49),Z6850,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3654,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z671,(R Z4905 u84 84),Z671,Z671⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),(R Z5668 u100 100),(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u49 Z2528 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z158,Z3874,Z158,Z158⟩,⟨Z1005,Z5062,Z1005,Z1005⟩,⟨(R u102 Z1962 102),Z6046,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R Z2782 u126 126),(R (R Z7407 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z340,(R Z4258 u84 84),Z340,Z340⟩,⟨Z1200,Z5228,Z1200,Z1200⟩,⟨Z2183,Z6378,Z2183,Z2183⟩,⟨(R Z3023 u60 60),(R Z7503 u24 24),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z506,(R (R Z4671 u63 63) u127 127),Z506,Z506⟩,⟨(R u124 (R u92 Z1443 92) 124),Z5436,(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u109 (R Z2328 u101 101) 109),(R Z6700 u64 64),(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3729,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z768,Z4933,Z768,Z768⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5737 u63 63) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2576 49),(R Z7083 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z4030,(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨Z1095,Z5098,Z1095,Z1095⟩,⟨(R u103 Z2021 103),Z6196,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2846,(R (R (R Z7427 u16 16) u24 24) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4342,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R Z1253 u84 84),Z5261,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z2222,(R Z6456 u24 24),Z2222,Z2222⟩,⟨(R u124 (R u92 Z3096 92) 124),(R Z7576 u24 24),(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩,⟨⟨Z536,Z4739,Z536,Z536⟩,⟨(R u93 Z1485 93),Z5489,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2386 45),(R (R Z6779 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3769,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z894,(R Z4981 u100 100),Z894,Z894⟩,⟨(R Z1787 u39 39),Z5839,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2616 113),(R Z7203 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u102 Z277 102),Z4095,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1136,Z5143,Z1136,Z1136⟩,⟨(R u103 (R u102 Z2060 102) 103),(R (R Z6294 u16 16) u80 80),(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,⟨Z2883,(R (R Z7455 u16 16) u80 80),Z2883,Z2883⟩⟩,⟨⟨(R u1 Z414 1),Z4454,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1327,(R (R Z5309 u63 63) u127 127),Z1327,Z1327⟩,⟨Z2249,Z6552,Z2249,Z2249⟩,⟨Z3318,Z7742,Z3318,Z3318⟩⟩,⟨⟨Z557,(R Z4792 u84 84),Z557,Z557⟩,⟨(R u29 Z1501 29),(R Z5546 u100 100),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2466,(R Z6817 u64 64),Z2466,Z2466⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3823,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z944,(R Z5016 u100 100),Z944,Z944⟩,⟨Z1827,Z5976,Z1827,Z1827⟩,⟨(R u113 Z2708 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z306,(R (R Z4187 u63 63) u127 127),Z306,Z306⟩,⟨(R Z1171 u24 24),(R (R Z5186 u63 63) u127 127),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2133,(R (R Z6326 u16 16) u80 80),Z2133,Z2133⟩,⟨(R u62 Z2952 62),(R (R Z7474 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z483,(R (R Z4551 u63 63) u127 127),Z483,Z483⟩,⟨Z1375,(R (R Z5376 u84 84) u100 100),Z1375,Z1375⟩,⟨(R u124 Z2287 124),Z6632,(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3351⟩,⟨⟨Z593,(R (R Z4848 u63 63) u127 127),Z593,Z593⟩,⟨(R Z1552 u126 126),(R Z5610 u100 100),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2509 113),Z6863,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3665,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z714,Z4910,Z714,Z714⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z5693,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2532 49),Z6953,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z163,Z3878,Z163,Z163⟩,⟨(R (R Z1015 u24 24) u28 28),Z5069,(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨(R u102 Z1967 102),(R Z6100 u64 64),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2810 u39 39),(R (R (R Z7411 u16 16) u24 24) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4274 u84 84) u100 100),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1235,(R (R Z5234 u63 63) u127 127),Z1235,Z1235⟩,⟨Z2187,(R Z6404 u24 24),Z2187,Z2187⟩,⟨(R u124 Z3035 124),Z7522,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z510,(R (R Z4691 u63 63) u127 127),Z510,Z510⟩,⟨(R u92 Z1451 92),Z5443,(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u45 Z2333 45),(R (R Z6733 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3739,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z774 u80 80),(R Z4947 u84 84),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1733 u38 38),(R (R Z5746 u63 63) u127 127),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2586 49),(R Z7106 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4047 u63 63) u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1113,Z5110,Z1113,Z1113⟩,⟨(R u103 (R Z2026 u101 101) 103),Z6224,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨Z2868,(R (R (R Z7431 u16 16) u24 24) u80 80),Z2868,Z2868⟩⟩,⟨⟨Z389,(R (R Z4366 u63 63) u127 127),Z389,Z389⟩,⟨Z1278,(R (R Z5267 u63 63) u127 127),Z1278,Z1278⟩,⟨Z2230,(R Z6472 u24 24),Z2230,Z2230⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7643 u24 24),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z542,Z4745,Z542,Z542⟩,⟨(R u93 Z1489 93),Z5495,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2412 109),(R (R Z6784 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3498⟩⟩,⟨⟨⟨Z88,Z3794,Z88,Z88⟩,⟨Z926,Z4991,Z926,Z926⟩,⟨(R u103 Z1808 103),(R (R Z5849 u63 63) u127 127),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2638,(R Z7230 u24 24),Z2638,Z2638⟩⟩,⟨⟨Z284,(R (R Z4118 u63 63) u127 127),Z284,Z284⟩,⟨Z1142,(R Z5151 u100 100),Z1142,Z1142⟩,⟨(R u102 Z2070 102),(R (R (R Z6301 u16 16) u24 24) u80 80),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2887,(R (R Z7462 u16 16) u80 80),Z2887,Z2887⟩⟩,⟨⟨(R u65 Z447 65),Z4471,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1333 u28 28),(R Z5335 u84 84),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2257,(R Z6568 u64 64),Z2257,Z2257⟩,⟨Z3323,Z7770,Z3323,Z3323⟩⟩,⟨⟨Z562,(R (R Z4812 u63 63) u127 127),Z562,Z562⟩,⟨(R u29 Z1505 29),(R (R Z5571 u63 63) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2485 u80 80),(R Z6822 u24 24),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3843,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z958,Z5038,Z958,Z958⟩,⟨Z1831,Z5992,Z1831,Z1831⟩,⟨(R u62 Z2736 62),(R Z7308 u24 24),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R Z322 u39 39),Z4203,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1177,(R Z5202 u84 84),Z1177,Z1177⟩,⟨Z2152,(R (R Z6337 u16 16) u80 80),Z2152,Z2152⟩,⟨(R u62 Z2965 62),(R (R Z7481 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z491,(R Z4567 u100 100),Z491,Z491⟩,⟨(R Z1382 u28 28),(R Z5397 u84 84),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2302 45),Z6648,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3372⟩,⟨⟨(R u92 Z601 92),Z4855,(R u92 Z601 92),(R u92 Z601 92)⟩,⟨(R u29 Z1556 29),Z5633,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2513 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3690,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z721 u80 80),Z4916,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u92 Z1643 92),(R Z5710 u100 100),(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R u113 Z2552 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z167,Z3974,Z167,Z167⟩,⟨(R u29 Z1057 29),(R Z5081 u84 84),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u102 (R Z1971 u101 101) 102),Z6152,(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨Z2820,(R (R Z7416 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨Z353,(R Z4298 u84 84),Z353,Z353⟩,⟨Z1242,Z5242,Z1242,Z1242⟩,⟨Z2197,Z6424,Z2197,Z2197⟩,⟨(R u124 Z3086 124),Z7529,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z515,(R (R Z4718 u63 63) u127 127),Z515,Z515⟩,⟨(R u92 (R Z1460 u84 84) 92),Z5458,(R u92 (R Z1460 u84 84) 92),(R u92 (R Z1460 u84 84) 92)⟩,⟨(R u109 Z2356 109),(R Z6752 u24 24),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4956 u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u102 Z1755 102),(R Z5770 u100 100),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2591 49),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z247,Z4062,Z247,Z247⟩,⟨(R Z1119 u24 24),Z5122,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2047,(R (R Z6236 u16 16) u80 80),Z2047,Z2047⟩,⟨Z2873,(R (R Z7445 u16 16) u80 80),Z2873,Z2873⟩⟩,⟨⟨Z398,(R (R Z4419 u63 63) u127 127),Z398,Z398⟩,⟨(R u93 Z1292 93),(R (R (R Z5276 u63 63) u100 100) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2238,(R (R Z6492 u24 24) u64 64),Z2238,Z2238⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z7653 u24 24),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z546,Z4755,Z546,Z546⟩,⟨(R u93 Z1493 93),Z5516,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2435,(R (R Z6788 u16 16) u80 80),Z2435,Z2435⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3800,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z931 u84 84),(R Z5002 u100 100),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1819,(R Z5906 u24 24),Z1819,Z1819⟩,⟨Z2651,Z7257,Z2651,Z2651⟩⟩,⟨⟨(R u102 Z288 102),Z4138,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1146,Z5172,Z1146,Z1146⟩,⟨Z2083,(R (R Z6310 u16 16) u80 80),Z2083,Z2083⟩,⟨Z2892,(R (R Z7466 u16 16) u80 80),Z2892,Z2892⟩⟩,⟨⟨Z465,(R (R Z4511 u63 63) u127 127),Z465,Z465⟩,⟨(R u92 Z1345 92),(R Z5347 u84 84),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R Z2268 u60 60),Z6578,(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3327⟩,⟨⟨Z569,(R (R Z4825 u63 63) u127 127),Z569,Z569⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5580 u63 63) u127 127),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2496 49),Z6841,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3849,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z983 u84 84),(R (R Z5046 u63 63) u127 127),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1835,Z6006,Z1835,Z1835⟩,⟨(R Z2757 u38 38),(R Z7320 u24 24),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z329,(R Z4215 u100 100),Z329,Z329⟩,⟨Z1182,Z5209,Z1182,Z1182⟩,⟨Z2159,(R (R Z6342 u16 16) u80 80),Z2159,Z2159⟩,⟨(R u124 Z2986 124),(R (R Z7486 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z497,(R (R (R Z4587 u63 63) u100 100) u127 127),Z497,Z497⟩,⟨(R u92 Z1391 92),(R (R (R Z5407 u63 63) u84 84) u127 127),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u109 Z2314 109),Z6664,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3385⟩,⟨⟨(R u92 Z611 92),(R Z4863 u100 100),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u93 Z1580 93),(R (R Z5646 u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2519 113),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3637⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29041 ok29041)
