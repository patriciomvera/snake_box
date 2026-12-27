import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s40158 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359067) (lf 882783596853985294) (lf 57349)) (node (lf 26941055131685) (lf 1135024766928781398) (lf 9076770962947600744504) (lf 26941055131685)) (node (lf 5167996939) (lf 9372026949020989390894) (lf 5167996939) (lf 5167996939)) (node (lf 139104396091627) (lf 972868789379727398) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1006739467) (lf 900827138327379996) (lf 6125057705276382412822) (lf 1006739467)) (node (lf 31339638464533) (lf 900805692213346332) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308438262711091220) (lf 1144052852273938486) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 16175186156) (lf 1130534361642156102) (lf 16175186156) (lf 16175186156))) (node (node (lf 98966516703364) (lf 1008900885470511148) (lf 7231871364596804927524) (lf 98966516703364)) (node (lf 1548443) (lf 900806791724974110) (lf 1548443) (lf 1548443)) (node (lf 9224371956932425629850) (lf 85221278351368) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 139104664527069) (lf 9002749773083725561864) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 15101075615) (lf 131954482479158) (lf 8560118003799113007142) (lf 15101075615)) (node (lf 1630403) (lf 9298023798844391161900) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 747682760227078164) (lf 7315726437) (lf 7315726437)) (node (lf 3326247) (lf 6051207673089068548108) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335443) (lf 3309929) (lf 675621313334919188) (lf 1335443)) (node (lf 1062952877763674276) (lf 1144046257687216240) (lf 9002983993249698086980) (lf 1062952877763674276)) (node (lf 100344827885064449117683724) (lf 9371810779537410097204) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9298240007368016167116) (lf 108862053597232) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 112711552835717) (lf 1144000075715338268) (lf 8781397859094644441110) (lf 112711552835717)) (node (lf 134702591025301) (lf 8265042150715703230492) (lf 134702591025301) (lf 134702591025301)) (node (lf 118211661586583) (lf 8855446067257749012544) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549875) (lf 1130534362850115672) (lf 16980549875) (lf 16980549875))) (node (node (lf 117657878806662) (lf 918829986596020270) (lf 1107975676205858852) (lf 117657878806662)) (node (lf 4362575901) (lf 8265042151815214858270) (lf 4362575901) (lf 4362575901)) (node (lf 14832738461) (lf 1071941932593037320) (lf 14832738461) (lf 14832738461)) (node (lf 8523849825) (lf 1062924286098276360) (lf 8523849825) (lf 8523849825))) (node (node (lf 99517413499013) (lf 963877535526600768) (lf 8707908129171172032550) (lf 99517413499013)) (node (lf 12027736542807803314182) (lf 9371909854331165917228) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16443547813) (lf 1130522263658627092) (lf 16443547813) (lf 16443547813)) (node (lf 3359031) (lf 747674509326467084) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221601413) (lf 3219847) (lf 747678905225494548) (lf 13221601413)) (node (lf 91276186993368266130636814) (lf 8855148809891132719132) (lf 9076861042636729712710) (lf 91276186993368266130636814)) (node (lf 14966907023) (lf 9298167918430513791028) (lf 14966907023) (lf 14966907023)) (node (lf 16175194287) (lf 882806692436803640) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745353871) (lf 900806791725080606) (lf 8560117995003019984918) (lf 11745353871)) (node (lf 93694038668630720082395158) (lf 9298239962830412316700) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 794713) (lf 9371954905720602493000) (lf 794713) (lf 794713)) (node (lf 16577880279) (lf 8559928836122088685576) (lf 16577880279) (lf 16577880279))) (node (node (lf 1261056277933637640) (lf 918833290969448500) (lf 891802891542118436) (lf 1261056277933637640)) (node (lf 16980091053) (lf 9298239963929923944478) (lf 16980091053) (lf 16980091053)) (node (lf 2089183) (lf 828747552983023628) (lf 2089183) (lf 2089183)) (node (lf 3318163) (lf 891787498379329544) (lf 3318163) (lf 3318163))) (node (node (lf 3288653861) (lf 963880277192015907) (lf 1098986069003108400) (lf 3288653861)) (node (lf 44535120453641) (lf 918829986595913774) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257831) (lf 972862741730230294) (lf 15638257831) (lf 15638257831)) (node (lf 3506497) (lf 7969876222341210996748) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10134560903) (lf 711654507528044572) (lf 7969822183543728963604) (lf 10134560903)) (node (lf 4362477615) (lf 7379481341585722294300) (lf 9076861061328427384936) (lf 4362477615)) (node (lf 1513271053890756680) (lf 1135017065582231606) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 7584211025) (lf 972885282054144068) (lf 7584211025) (lf 7584211025))) (node (node (lf 12013723795) (lf 1135014319085289502) (lf 8781541974282720559126) (lf 12013723795)) (node (lf 532537) (lf 7527055295275178770462) (lf 532537) (lf 532537)) (node (lf 679963) (lf 9298239994716249522262) (lf 679963) (lf 679963)) (node (lf 15638143161) (lf 7231799291609604079624) (lf 15638143161) (lf 15638143161))) (node (node (lf 8117414155484147122316) (lf 105557613084726) (lf 9076843009546522525732) (lf 8117414155484147122316)) (node (lf 12819226783) (lf 8264952087519248678956) (lf 12819226783) (lf 12819226783)) (node (lf 1892581) (lf 747682759824424974) (lf 1892581) (lf 1892581)) (node (lf 3375389) (lf 8707908112678497615880) (lf 3375389) (lf 3375389))) (node (node (lf 3825606665) (lf 1008918479804039244) (lf 1071986461069115440) (lf 3825606665)) (node (lf 128106595147973) (lf 8855337970971087274030) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175145161) (lf 1062939682415673380) (lf 16175145161) (lf 16175145161)) (node (lf 3440973) (lf 666610815545278478) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 8560172033800502018062) (lf 1106053)) (node (lf 59926672416781) (lf 1080987066810892384) (lf 7969885260326791331908) (lf 59926672416781)) (node (lf 1925323) (lf 918833285130797108) (lf 1925323) (lf 1925323)) (node (lf 139104127639725) (lf 1062940781927301158) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 42334217805837) (lf 963856087936163868) (lf 7305649325995941199894) (lf 42334217805837)) (node (lf 93089501971846011145191444) (lf 1080949679992520732) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426915254295) (lf 8855337980866691924032) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986913395) (lf 138003205521488) (lf 7986913395) (lf 7986913395))) (node (node (lf 5838659603) (lf 1080971124496269356) (lf 8560036937906308562980) (lf 5838659603)) (node (lf 1564827) (lf 1080950779504148510) (lf 1564827) (lf 1564827)) (node (lf 8389402717) (lf 882790748243132424) (lf 8389402717) (lf 8389402717)) (node (lf 1139548160517701820) (lf 7305658325498614562824) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1843393) (lf 139648916504630) (lf 7969876236634862157862) (lf 1843393)) (node (lf 5167980613) (lf 8265042159511796252716) (lf 5167980613) (lf 5167980613)) (node (lf 7315693605) (lf 828743699054944276) (lf 7315693605) (lf 7315693605)) (node (lf 3391789) (lf 8559964867118130970636) (lf 3391789) (lf 3391789)))) (node (node (node (lf 872488965) (lf 3342701) (lf 9002686729286012026900) (lf 872488965)) (node (lf 1062952877763625100) (lf 1144052854756982908) (lf 9076861041537218084932) (lf 1062952877763625100)) (node (lf 130305886871749) (lf 9298059832039456702516) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298226494919463764140) (lf 118757658394672) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 25840603750411) (lf 783715955963707422) (lf 891795194289455126) (lf 25840603750411)) (node (lf 9002857885867424759972) (lf 7896125283639350624284) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8191327264458147414166) (lf 9372026958916594040896) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980549813) (lf 1130534363923857512) (lf 16980549813) (lf 16980549813))) (node (node (lf 3825393685) (lf 1008913530592428078) (lf 7969822192339821985828) (lf 3825393685)) (node (lf 8389107765) (lf 7896125284738862252062) (lf 8389107765) (lf 8389107765)) (node (lf 8523620447) (lf 1107970729612066824) (lf 8523620447) (lf 8523620447)) (node (lf 8523620417) (lf 828737103596027912) (lf 8523620417) (lf 8523620417))) (node (node (lf 1026915284114751620) (lf 1080969471201902627) (lf 882806686598234160) (lf 1026915284114751620)) (node (lf 15503794375) (lf 9298239971626505338924) (lf 15503794375) (lf 15503794375)) (node (lf 7449944167) (lf 1071941933398343700) (lf 7449944167) (lf 7449944167)) (node (lf 3506487) (lf 882782497342357516) (lf 3506487) (lf 3506487)))) (node (node (node (lf 7231862348606289805445) (lf 3441021) (lf 7969741118750436147220) (lf 7231862348606289805445)) (node (lf 91277957943850287122137102) (lf 6641602571436743295004) (lf 1098997064119550032) (lf 91277957943850287122137102)) (node (lf 122059348295822) (lf 9372080995515052818484) (lf 122059348295822) (lf 122059348295822)) (node (lf 17114718439) (lf 138001057972280) (lf 17114718439) (lf 17114718439))) (node (node (lf 96217938911367) (lf 918841536971112478) (lf 7305793441184017317910) (lf 96217938911367)) (node (lf 93696104730989123407757334) (lf 6641602572536254922782) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101272279) (lf 8855401037858544992332) (lf 15101272279) (lf 15101272279)) (node (lf 140204310421719) (lf 666607514862911496) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1286299) (lf 963877534721294388) (lf 9076689887159191650340) (lf 1286299)) (node (lf 4362592303) (lf 783720896786710572) (lf 4362592303) (lf 4362592303)) (node (lf 6510338137) (lf 1130512367516958732) (lf 6510338137) (lf 6510338137)) (node (lf 3514795) (lf 9002902895471056437256) (lf 3514795) (lf 3514795))) (node (node (lf 3825606695) (lf 1008916274136809539) (lf 1062958370958917680) (lf 3825606695)) (node (lf 48933703852101) (lf 1135002771930923054) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577781959) (lf 1071941933532561430) (lf 16577781959) (lf 16577781959)) (node (lf 3195205) (lf 972854491232206860) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208351879) (lf 783715955829489692) (lf 9076626827968315326484) (lf 11208351879)) (node (lf 7583703085) (lf 9297942725255005323292) (lf 7583703085) (lf 7583703085)) (node (lf 14430134419) (lf 1080976068271767606) (lf 14430134419) (lf 14430134419)) (node (lf 62129722695761) (lf 1130533261996294212) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 172051) (lf 783720904101576748) (lf 1044917583902015510) (lf 172051)) (node (lf 499763) (lf 9297942726354516951070) (lf 499763) (lf 499763)) (node (lf 1810635) (lf 9372026976508780085344) (lf 1810635) (lf 1810635)) (node (lf 1108019664322756792) (lf 8559964864919107715080) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 10551960982613777399822) (lf 112161125400630) (lf 882796790993518630) (lf 10551960982613777399822)) (node (lf 1581121) (lf 864785690750533676) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 1130511268139532302) (lf 1876131) (lf 1876131)) (node (lf 3490077) (lf 9076861008551869251592) (lf 3490077) (lf 3490077))) (node (node (lf 10920940896786177097736) (lf 1135019264605519939) (lf 7969876246530466807864) (lf 10920940896786177097736)) (node (lf 128106595147913) (lf 8265060175009817395246) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040960235) (lf 1107975678689460260) (lf 16040960235) (lf 16040960235)) (node (lf 3244369) (lf 675618012652552206) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 8560262105793049591822) (lf 1597573)) (node (lf 90673421184014633310388236) (lf 1135030259721961539) (lf 9076689904751377694788) (lf 90673421184014633310388236)) (node (lf 44535388921869) (lf 1135006070465806388) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507057823917) (lf 1098969578946330662) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13758472331) (lf 1008913529384468508) (lf 9002749780780306956310) (lf 13758472331)) (node (lf 101716973740197) (lf 7527136358968959959068) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038939215151126) (lf 8265060184905422045248) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880275) (lf 138004547862608) (lf 16577880275) (lf 16577880275))) (node (node (lf 3691175943) (lf 1144008871808360492) (lf 882795691481890852) (lf 3691175943)) (node (lf 2056371) (lf 7527136360068471586846) (lf 2056371) (lf 2056371)) (node (lf 761885) (lf 85221278613512) (lf 761885) (lf 761885)) (node (lf 115457101795695841518534718) (lf 8707610875103090622472) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1351843) (lf 900825483422752832) (lf 9076680881059448520742) (lf 1351843)) (node (lf 1026932878649893058) (lf 7896125292435443646508) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15906709733) (lf 882786895388696596) (lf 15906709733) (lf 15906709733)) (node (lf 3408175) (lf 7231862344203410636812) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4630618117) (lf 3211639) (lf 6789140490831622602772) (lf 4630618117)) (node (lf 61026184060971) (lf 6420178592157042720796) (lf 1098987168514834502) (lf 61026184060971)) (node (lf 1062970472097464516) (lf 8855355988668131672116) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 140203907735787) (lf 129752774836272) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1215997189164187654) (lf 878300893987373086) (lf 1062931982679670806) (lf 1215997189164187654)) (node (lf 9002857885867424645268) (lf 9371864809538799108124) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798001593970114710) (lf 8855355999663247949896) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 1130534364192292972) (lf 2023543) (lf 2023543))) (node (node (lf 5973155863) (lf 1144021519413788718) (lf 7305793448880598712356) (lf 5973155863)) (node (lf 12953559221) (lf 9371864810638310735902) (lf 12953559221) (lf 12953559221)) (node (lf 8523603999) (lf 666609718919331852) (lf 8523603999) (lf 8523603999)) (node (lf 7584096321) (lf 9002839845076273135624) (lf 7584096321) (lf 7584096321))) (node (node (lf 3691372583) (lf 1135012670153392192) (lf 1044936275599491120) (lf 3691372583)) (node (lf 8486466154191170060422) (lf 7379508373079091216430) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986864231) (lf 85222217875478) (lf 7986864231) (lf 7986864231)) (node (lf 3440955) (lf 1044912086343614476) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2617319431) (lf 3383707) (lf 81369229557780) (lf 2617319431)) (node (lf 855780147877691534) (lf 7527046286976412385308) (lf 1099005860212703312) (lf 855780147877691534)) (node (lf 1071978770662473870) (lf 1008911876090232886) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 9372026984762366017710) (lf 1062950677531951160) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1171593) (lf 1008895937332641822) (lf 8707745990788493377558) (lf 1171593)) (node (lf 3825655861) (lf 7895981169550786134046) (lf 3825655861) (lf 3825655861)) (node (lf 761939) (lf 9298167931624653324364) (lf 761939) (lf 761939)) (node (lf 16577896665) (lf 666607517010395144) (lf 16577896665) (lf 16577896665))) (node (node (lf 1286173) (lf 1080962877555081268) (lf 1098968476817162276) (lf 1286173)) (node (lf 4228309023) (lf 8855220876281263800364) (lf 4228309023) (lf 4228309023)) (node (lf 12986944728738600517712) (lf 1130522263121756172) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244301) (lf 1062924286098538504) (lf 3244301) (lf 3244301))) (node (node (lf 7046897703) (lf 1135017065582231619) (lf 129749620490288) (lf 7046897703)) (node (lf 48933166948361) (lf 7896071250339426730030) (lf 48933166948361) (lf 48933166948361)) (node (lf 1908841) (lf 137999715532836) (lf 1908841) (lf 1908841)) (node (lf 3211591) (lf 1107962482066587660) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13356032135) (lf 810733699330375708) (lf 8560172037099036901396) (lf 13356032135)) (node (lf 3691421747) (lf 7379508363183486566428) (lf 3691421747) (lf 3691421747)) (node (lf 5973254165) (lf 1080981565829988406) (lf 5973254165) (lf 5973254165)) (node (lf 62129722499121) (lf 1130538759554515012) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3557007381) (lf 864785690951942188) (lf 8707836062781040951318) (lf 3557007381)) (node (lf 516139) (lf 7379508364282998194206) (lf 516139) (lf 516139)) (node (lf 1827019) (lf 698136016694919176) (lf 1827019) (lf 1827019)) (node (lf 1040507) (lf 738665108900970504) (lf 1040507) (lf 1040507))) (node (node (lf 14966579351) (lf 117653516083254) (lf 1044926379994775590) (lf 14966579351)) (node (lf 12953575609) (lf 1080958476085542956) (lf 12953575609) (lf 12953575609)) (node (lf 1892515) (lf 1062934733740933134) (lf 1892515) (lf 1892515)) (node (lf 3440927) (lf 6051198665889813790732) (lf 3440927) (lf 3440927))) (node (node (lf 3154468875) (lf 1144026468625399884) (lf 891813886658396216) (lf 3154468875)) (node (lf 128107668906121) (lf 8265105211006091182126) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943787) (lf 828753601303609382) (lf 16040943787) (lf 16040943787)) (node (lf 3473749) (lf 6789140487533087719438) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1597575) (lf 3309923) (lf 675621311187435540) (lf 1597575)) (node (lf 130303739125925) (lf 1144037463741677664) (lf 1098986069003206724) (lf 130303739125925)) (node (lf 59928820162573) (lf 7896071253637961613364) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127590605) (lf 101165472088112) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13758603405) (lf 1134996726765027356) (lf 7231871356900223533078) (lf 13758603405)) (node (lf 103916265447589) (lf 9298023790048298139676) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610110881991) (lf 8265105220901695832128) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007157) (lf 138005219033168) (lf 2007157) (lf 2007157))) (node (node (lf 118208171532423) (lf 107214061092910) (lf 1044925280483147812) (lf 118208171532423)) (node (lf 9224227824150015983770) (lf 9298023791147809767454) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305037) (lf 1044920334828765192) (lf 15101305037) (lf 15101305037)) (node (lf 1148555360443547838) (lf 891787497708060680) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1351717) (lf 918841539252813888) (lf 1044926379995037734) (lf 1351717)) (node (lf 1026932878448541828) (lf 9371864818334892130348) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16443613413) (lf 85222083919892) (lf 16443613413) (lf 16443613413)) (node (lf 3391797) (lf 8707601870102859120652) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074084997) (lf 3309943) (lf 7969732111551181389844) (lf 11074084997)) (node (lf 25841409253391) (lf 7379409283991684235292) (lf 8707908146763358076998) (lf 25841409253391)) (node (lf 8707854107422429315212) (lf 8855401024664405458996) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194343) (lf 134150821412912) (lf 16175194343) (lf 16175194343))) (node (node (lf 11745222795) (lf 864780749256523806) (lf 7231952421693516349462) (lf 11745222795)) (node (lf 65424767508519) (lf 9371909845535072895004) (lf 65424767508519) (lf 65424767508519)) (node (lf 729175) (lf 9298122893429356281928) (lf 729175) (lf 729175)) (node (lf 13798732086116386390102) (lf 630578719991365640) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 5973155849) (lf 864790088998453300) (lf 8707745998485074772004) (lf 5973155849)) (node (lf 12685058221) (lf 9371909846634584522782) (lf 12685058221) (lf 12685058221)) (node (lf 15101321375) (lf 747682759690207244) (lf 15101321375) (lf 15101321375)) (node (lf 3195139) (lf 8560172030501967134728) (lf 3195139) (lf 3195139))) (node (node (lf 126455515504802) (lf 1144019866924638272) (lf 107757508788272) (lf 126455515504802)) (node (lf 57729259987013) (lf 9297969756748374245422) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 1130511268676403222) (lf 6912794663) (lf 6912794663)) (node (lf 3375425) (lf 8560117989505461846028) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4764852231) (lf 3506559) (lf 1107966880112836628) (lf 4764852231)) (node (lf 1071961176664227982) (lf 9297933718055750565916) (lf 8707908156658962727000) (lf 1071961176664227982)) (node (lf 62128917192777) (lf 918844280247222326) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946225) (lf 891820488761327684) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1543675923) (lf 1080950779504255006) (lf 891795194960723990) (lf 1543675923)) (node (lf 466999) (lf 9371720695450234617886) (lf 466999) (lf 466999)) (node (lf 778315) (lf 9372081008709192351820) (lf 778315) (lf 778315)) (node (lf 16577667257) (lf 9002677715489687502856) (lf 16577667257) (lf 16577667257))) (node (node (lf 10478164998020038606860) (lf 1144013272338382900) (lf 9002983975657512042532) (lf 10478164998020038606860)) (node (lf 8523341855) (lf 7084360466799689891884) (lf 8523341855) (lf 8523341855)) (node (lf 843877) (lf 1130533258238197772) (lf 843877) (lf 843877)) (node (lf 3375385) (lf 8707836055084459556872) (lf 3375385) (lf 3375385))) (node (node (lf 7046832165) (lf 963882476215304259) (lf 1098997064119550000) (lf 7046832165)) (node (lf 57729796874249) (lf 9371810776238875213870) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789404873) (lf 1130512369127571492) (lf 132506789404873) (lf 132506789404873)) (node (lf 3342663) (lf 9076861010750892507148) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13490004103) (lf 864780749122306076) (lf 1044916484390387732) (lf 13490004103)) (node (lf 16308920467) (lf 8855247889082935050268) (lf 16308920467) (lf 16308920467)) (node (lf 12544200349672228290580) (lf 1135030259721961526) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 7583965233) (lf 1044943975603830854) (lf 7583965233) (lf 7583965233))) (node (node (lf 85771907383428) (lf 918828892922937388) (lf 9076843001849941131286) (lf 85771907383428)) (node (lf 94905178124558540946620442) (lf 8855247890182446678046) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056403) (lf 738675560167014408) (lf 2056403) (lf 2056403)) (node (lf 2056427) (lf 738665111048454152) (lf 2056427) (lf 2056427))) (node (node (lf 12953313437) (lf 123151745310774) (lf 7231952430489609371686) (lf 12953313437)) (node (lf 581699) (lf 7527136367765052981292) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 698140415546802196) (lf 1990851) (lf 1990851)) (node (lf 3326245) (lf 7231790286609372577804) (lf 3326245) (lf 3326245))) (node (node (lf 15772000427) (lf 1080981565829988419) (lf 1062950674377605176) (lf 15772000427)) (node (lf 8560262138234951729288) (lf 8855446057362144362542) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68727060930605) (lf 891803996086911014) (lf 68727060930605) (lf 68727060930605)) (node (lf 3408215) (lf 7969732108252646506510) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 90119) (lf 3391835) (lf 8560117990604973473806) (lf 90119)) (node (lf 24741897609229) (lf 1144031964036055126) (lf 9003074058645175894072) (lf 24741897609229)) (node (lf 1679563) (lf 9372080992216517935150) (lf 1679563) (lf 1679563)) (node (lf 132507057873101) (lf 1130522264866586662) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 11476787339) (lf 918820090991370268) (lf 738672805482364950) (lf 11476787339)) (node (lf 64325255864357) (lf 918820090991263772) (lf 64325255864357) (lf 64325255864357)) (node (lf 1761367) (lf 7527172407557188288576) (lf 1761367) (lf 1761367)) (node (lf 16175186152) (lf 1130537660177088582) (lf 16175186152) (lf 16175186152))) (node (node (lf 1237015) (lf 1008900880973979692) (lf 7305658340891777351716) (lf 1237015)) (node (lf 2056381) (lf 918821190502891550) (lf 2056381) (lf 2056381)) (node (lf 1810525) (lf 137997836484616) (lf 1810525) (lf 1810525)) (node (lf 1139548161054703836) (lf 747672308155727880) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1581213) (lf 138549404860470) (lf 8707691956389057855526) (lf 1581213)) (node (lf 1663171) (lf 9371810775139363586092) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 1130494775867523092) (lf 7852597349) (lf 7852597349)) (node (lf 3457321) (lf 6124994649384040972300) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1597587) (lf 3195245) (lf 7969669061156398088212) (lf 1597587)) (node (lf 1062944631225090188) (lf 1144046255204073539) (lf 8707908145663846449220) (lf 1062944631225090188)) (node (lf 100344827939109294114947084) (lf 7527172400960118521908) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298240007368016167084) (lf 138001997414448) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 112711552966797) (lf 1144021518205829148) (lf 9076545764274534137878) (lf 112711552966797)) (node (lf 103915996881045) (lf 8855337961075482624028) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804116164759) (lf 9298167925027583557696) (lf 135804116164759) (lf 135804116164759)) (node (lf 16443662517) (lf 1062977065811017832) (lf 16443662517) (lf 16443662517))) (node (node (lf 117658348609670) (lf 963865983540813870) (lf 7231952429390097743908) (lf 117658348609670)) (node (lf 8389140541) (lf 8855337962174994251806) (lf 8389140541) (lf 8389140541)) (node (lf 16980353181) (lf 1130534357481406472) (lf 16980353181) (lf 16980353181)) (node (lf 8523849793) (lf 1098953083654111240) (lf 8523849793) (lf 8523849793))) (node (node (lf 125906229502117) (lf 1008911880586788928) (lf 8781695105466144456742) (lf 125906229502117)) (node (lf 98531217821732469624815622) (lf 8855446056262632734764) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15369543845) (lf 1044920335634071572) (lf 15369543845) (lf 15369543845)) (node (lf 3408183) (lf 7969741114352389636108) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11074183301) (lf 3375485) (lf 6789149498030877360148) (lf 11074183301)) (node (lf 91277957943850287122169894) (lf 9297870667660967264284) (lf 1044953867785797712) (lf 91277957943850287122169894)) (node (lf 16040648847) (lf 9371954894725486215220) (lf 16040648847) (lf 16040648847)) (node (lf 17114718443) (lf 1130511270958104632) (lf 17114718443) (lf 17114718443))) (node (node (lf 1302671) (lf 900827138461597726) (lf 8707691947592964833302) (lf 1302671)) (node (lf 93696104730989123407855654) (lf 9372026939125384740892) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 729161) (lf 9298239987019668127816) (lf 729161) (lf 729161)) (node (lf 17114783975) (lf 5534689829625983565832) (lf 17114783975) (lf 17114783975))) (node (node (lf 1261056277933621256) (lf 918833285130903604) (lf 7969885242734605287460) (lf 1261056277933621256)) (node (lf 16980091037) (lf 9372026940224896368670) (lf 16980091037) (lf 16980091037)) (node (lf 1826975) (lf 882790748511567884) (lf 1826975) (lf 1826975)) (node (lf 3326211) (lf 7969885227341442498568) (lf 3326211) (lf 3326211))) (node (node (lf 3825524773) (lf 963880282359513160) (lf 108857020432432) (lf 3825524773)) (node (lf 57730333745223) (lf 963865983540707374) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577847527) (lf 972859991139221526) (lf 16577847527) (lf 16577847527)) (node (lf 3522881) (lf 8560172032700990390284) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208302727) (lf 878288799225069596) (lf 8560117993903508357140) (lf 11208302727)) (node (lf 7583703087) (lf 7527055294175667142684) (lf 9076870070726705397868) (lf 7583703087)) (node (lf 1728595) (lf 1144024264971190326) (lf 1728595) (lf 1728595)) (node (lf 7584210993) (lf 1044942876092203076) (lf 7584210993) (lf 7584210993))) (node (node (lf 14161207443) (lf 1144003926154002462) (lf 9002902903167637831702) (lf 14161207443)) (node (lf 12953526453) (lf 7895990176750040891422) (lf 12953526453) (lf 12953526453)) (node (lf 104576584825608356753915930) (lf 9372026971011221946454) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 135256306680024) (lf 7305586267904576503816) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 1302559) (lf 107215269134390) (lf 9003074047650059616292) (lf 1302559)) (node (lf 17114325167) (lf 8855247897879028072492) (lf 17114325167) (lf 17114325167)) (node (lf 1925349) (lf 1130494775464869902) (lf 1925349) (lf 1925349)) (node (lf 3391773) (lf 8781695088973470040072) (lf 3391773) (lf 3391773))) (node (node (lf 7046897713) (lf 1080976071694614604) (lf 1108015258624950320) (lf 7046897713)) (node (lf 110514274869385) (lf 9298059828740921819182) (lf 110514274869385) (lf 110514274869385)) (node (lf 1080992019110461640) (lf 1130533259848810532) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3457357) (lf 8781316789903305113614) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 7969885230639977381902) (lf 1138821)) (node (lf 59926403915789) (lf 1080987063388209219) (lf 8560181070686570725444) (lf 59926403915789)) (node (lf 1663115) (lf 963869282075590708) (lf 1663115) (lf 1663115)) (node (lf 130307900154029) (lf 1130533259983028262) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9887797112474035109892) (lf 963877533110681628) (lf 738672807629848598) (lf 9887797112474035109892)) (node (lf 93091568025198314593337380) (lf 1134992876326273052) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426780905495) (lf 9298059838636526469184) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577896691) (lf 127553751547984) (lf 16577896691) (lf 16577896691))) (node (node (lf 2080563207) (lf 1135001675037114412) (lf 8707610890496253411364) (lf 2080563207)) (node (lf 2056383) (lf 1134993975837900830) (lf 2056383) (lf 2056383)) (node (lf 6510321693) (lf 1130511267736879112) (lf 6510321693) (lf 6510321693)) (node (lf 9335178535360133824700) (lf 747672310303211528) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 123158188507292) (lf 139646432993334) (lf 8560172046994641551398) (lf 123158188507292)) (node (lf 97926681079912863791333380) (lf 8855337969871575646252) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564549) (lf 828747553519894548) (lf 7852564549) (lf 7852564549)) (node (lf 3457325) (lf 6125057699778824273932) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1409359877) (lf 3285391) (lf 9076473705580984451092) (lf 1409359877)) (node (lf 1433647) (lf 1144052852273938499) (lf 972886377069412422) (lf 1433647)) (node (lf 112713566560397) (lf 9371846808334429126708) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298240007367613317292) (lf 138003205521456) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 25840603750407) (lf 878297595452440606) (lf 82468741185558) (lf 25840603750407)) (node (lf 9002857885867424759956) (lf 8265060165114212745244) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061571222) (lf 9372081002112122585152) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443547829) (lf 1130537662458789992) (lf 16443547829) (lf 16443547829))) (node (node (lf 5972877333) (lf 1135002774548742190) (lf 8560118002699601379364) (lf 5972877333)) (node (lf 4094009373) (lf 8265060166213724373022) (lf 4094009373) (lf 4094009373)) (node (lf 6510338079) (lf 1130538755527983112) (lf 6510338079) (lf 6510338079)) (node (lf 8389533793) (lf 7969822176946659196936) (lf 8389533793) (lf 8389533793))) (node (node (lf 1026919682161262724) (lf 1080969474624847936) (lf 891813885987192880) (lf 1026919682161262724)) (node (lf 127008023060679) (lf 9372026947921477763116) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986815079) (lf 738675561106538518) (lf 7986815079) (lf 7986815079)) (node (lf 3522871) (lf 891789696731316236) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1105927) (lf 3506557) (lf 8560036929110215540756) (lf 1105927)) (node (lf 91277957943849737030778894) (lf 774704901438930972) (lf 1108004263508508752) (lf 91277957943849737030778894)) (node (lf 130855441318030) (lf 900825483422728246) (lf 130855441318030) (lf 130855441318030)) (node (lf 140203773452463) (lf 972878684984377400) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11745353871) (lf 963859941058854942) (lf 882787995705966614) (lf 11745353871)) (node (lf 93696104730988573316399126) (lf 7084324430306089467934) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14564384969) (lf 9298122895628379537484) (lf 14564384969) (lf 14564384969)) (node (lf 140204310323415) (lf 6789068426640514777096) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1302683) (lf 1008905283517022260) (lf 972867685371740196) (lf 1302683)) (node (lf 4362592287) (lf 7084333445201925619756) (lf 4362592287) (lf 4362592287)) (node (lf 6510338129) (lf 85221547048972) (lf 6510338129) (lf 6510338129)) (node (lf 3547567) (lf 9076689871766028861448) (lf 3547567) (lf 3547567))) (node (node (lf 3288653833) (lf 1008916280780783688) (lf 1098987168514752560) (lf 3288653833)) (node (lf 57729796874309) (lf 1144009971319881774) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781927) (lf 747687708499165220) (lf 16577781927) (lf 16577781927)) (node (lf 3227973) (lf 1044912086343876620) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355835527) (lf 783712101566103580) (lf 7305793440084505690132) (lf 13355835527)) (node (lf 62126769446957) (lf 9371729701549977747484) (lf 62126769446957) (lf 62126769446957)) (node (lf 16309182611) (lf 1135019264605519926) (lf 16309182611) (lf 16309182611)) (node (lf 62129722695729) (lf 1130534361507938372) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3557007381) (lf 810742501865848876) (lf 1062931982679932950) (lf 3557007381)) (node (lf 499755) (lf 9371729702649489375262) (lf 499755) (lf 499755)) (node (lf 2056413) (lf 9372081019704308629600) (lf 2056413) (lf 2056413)) (node (lf 135255501242552) (lf 8707538817509052563464) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 86441664369572064459407374) (lf 112155286855734) (lf 891803990382477350) (lf 86441664369572064459407374)) (node (lf 4362575921) (lf 900814488306368556) (lf 4362575921) (lf 4362575921)) (node (lf 1925351) (lf 137998239399950) (lf 1925351) (lf 1925351)) (node (lf 3522845) (lf 6051171644292049518604) (lf 3522845) (lf 3522845))) (node (node (lf 10920940896786848202760) (lf 1135019269370642508) (lf 8560172056890246201400) (lf 10920940896786848202760)) (node (lf 128107668906181) (lf 8855355985369596788782) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726091) (lf 1130538757407031332) (lf 15906726091) (lf 15906726091)) (node (lf 3375445) (lf 8781325797102559870990) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1138823) (lf 3539297) (lf 9076861011850404134926) (lf 1138823)) (node (lf 90673421238059478307651596) (lf 1135030264486920288) (lf 972885277557784644) (lf 90673421238059478307651596)) (node (lf 42336231399437) (lf 1144013269854765108) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104396091597) (lf 1130537658029604902) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11610988677) (lf 1080953531236483100) (lf 9076536757075279380502) (lf 11610988677)) (node (lf 99517816152213) (lf 7896071240443822080028) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215052822) (lf 8855355995265201438784) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577880243) (lf 138004682096720) (lf 16577880243) (lf 16577880243))) (node (node (lf 5838921751) (lf 1144021519279570988) (lf 891802890870849572) (lf 5838921751)) (node (lf 1400987) (lf 7896071241543333707806) (lf 1400987) (lf 1400987)) (node (lf 8389369933) (lf 137997836746760) (lf 8389369933) (lf 8389369933)) (node (lf 140204310388927) (lf 8781397851398063046664) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1368227) (lf 900827140743299136) (lf 891803991053746214) (lf 1368227)) (node (lf 918844288368394372) (lf 8265060173910305767468) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16443580645) (lf 882790749048438804) (lf 16443580645) (lf 16443580645)) (node (lf 3457327) (lf 7305649320498383061004) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630814725) (lf 3228023) (lf 7231862348601457147924) (lf 4630814725)) (node (lf 26941189316623) (lf 6641539521041959993372) (lf 1107994367903793222) (lf 26941189316623)) (node (lf 990904631520952460) (lf 9298077846437966217268) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175194347) (lf 138004547862576) (lf 16175194347) (lf 16175194347))) (node (node (lf 1215997190170861578) (lf 89620801306654) (lf 1071939182068629526) (lf 1215997190170861578)) (node (lf 31339772796967) (lf 8265105201110486532124) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777753) (lf 9371864833728054919240) (lf 1777753) (lf 1777753)) (node (lf 69826975260759) (lf 1130537662727225452) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 3825377289) (lf 98966985687092) (lf 882795692287361060) (lf 3825377289)) (node (lf 12953559213) (lf 8265105202209998159902) (lf 12953559213) (lf 12953559213)) (node (lf 15101321431) (lf 698140415009931276) (lf 15101321431) (lf 15101321431)) (node (lf 1729451533659799616) (lf 7305793433487435923464) (lf 1729451533659799616) (lf 1729451533659799616))) (node (node (lf 6912598055) (lf 1135012667535679552) (lf 1062950674377408560) (lf 6912598055)) (node (lf 1646665) (lf 7527082325669036064814) (lf 1646665) (lf 1646665)) (node (lf 7449927751) (lf 828747553654112278) (lf 7449927751) (lf 7449927751)) (node (lf 3473723) (lf 1062926485121531916) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4764803079) (lf 3408255) (lf 972858889278455828) (lf 4764803079)) (node (lf 1071961176664260774) (lf 7895981168451274506268) (lf 1108013059601662032) (lf 1071961176664260774)) (node (lf 53331750395977) (lf 1080969471201902646) (lf 53331750395977) (lf 53331750395977)) (node (lf 1974385) (lf 1071957876786708536) (lf 1974385) (lf 1974385))) (node (node (lf 1155209) (lf 1008893184392585246) (lf 8781532967083465801750) (lf 1155209)) (node (lf 3825655861) (lf 8264916051025648255006) (lf 3825655861) (lf 3825655861)) (node (lf 761931) (lf 9371954907919625748556) (lf 761931) (lf 761931)) (node (lf 16577896633) (lf 7969660047360073564168) (lf 16577896633) (lf 16577896633))) (node (node (lf 10478020865789331144716) (lf 1080971125033140276) (lf 1107975676206120996) (lf 10478020865789331144716)) (node (lf 8523341879) (lf 9297942734051098345516) (lf 8523341879) (lf 8523341879)) (node (lf 15101321433) (lf 1044920335097200652) (lf 15101321433) (lf 15101321433)) (node (lf 3162383) (lf 1098953083654373384) (lf 3162383) (lf 3162383))) (node (node (lf 7046750217) (lf 1135017070347386952) (lf 130849266335792) (lf 7046750217)) (node (lf 57729259970569) (lf 8265006131814288850990) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584161865) (lf 828752501791981604) (lf 7584161865) (lf 7584161865)) (node (lf 3227975) (lf 8560262104693537964044) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1122313) (lf 89620667088924) (lf 891794095449096212) (lf 1122313)) (node (lf 7717953587) (lf 7527082315773431414812) (lf 7717953587) (lf 7717953587)) (node (lf 7852466197) (lf 1135024762163740726) (lf 7852466197) (lf 7852466197)) (node (lf 7584161873) (lf 108862053679174) (lf 7584161873) (lf 7584161873))) (node (node (lf 99516339626131) (lf 878307491996762156) (lf 8781623039076013375510) (lf 99516339626131)) (node (lf 1007679) (lf 7527082316872943042590) (lf 1007679) (lf 1007679)) (node (lf 2056415) (lf 698139315229851656) (lf 2056415) (lf 2056415)) (node (lf 2072827) (lf 6789140484234552836104) (lf 2072827) (lf 2072827))) (node (node (lf 12819095695) (lf 117660831105078) (lf 1062940778772693030) (lf 12819095695)) (node (lf 12953559225) (lf 1135001672419295276) (lf 12953559225) (lf 12953559225)) (node (lf 1990891) (lf 1071941932995690510) (lf 1990891) (lf 1990891)) (node (lf 3473695) (lf 6124985642184786214924) (lf 3473695) (lf 3473695))) (node (node (lf 7181033515) (lf 1008923970718318659) (lf 8560181064089500958776) (lf 7181033515)) (node (lf 1044953874296258756) (lf 8855401021365870575662) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 9224444023324234301610) (lf 1130504672680280102) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3490133) (lf 7231862345302922264590) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1204363) (lf 3178857) (lf 6789077440436839301140) (lf 1204363)) (node (lf 130304812884133) (lf 1135039058432458864) (lf 1107993268392165444) (lf 130304812884133)) (node (lf 59928551661581) (lf 8265006135112823734324) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590573) (lf 138001057775664) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13758734477) (lf 1134992876326379548) (lf 747680006884605974) (lf 13758734477)) (node (lf 134702859493557) (lf 9371810766343270563868) (lf 134702859493557) (lf 134702859493557)) (node (lf 135804250415303) (lf 8855401031261475225664) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852679221) (lf 1130531064315183192) (lf 7852679221) (lf 7852679221))) (node (node (lf 86871553228934) (lf 864786796906020910) (lf 1062939679261065252) (lf 86871553228934)) (node (lf 1548349) (lf 9371810767442782191646) (lf 1548349) (lf 1548349)) (node (lf 16980386013) (lf 1130531058946473992) (lf 16980386013) (lf 16980386013)) (node (lf 1148555359906676926) (lf 74772159791112) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 3557138469) (lf 963875879145439267) (lf 8560262118987189125158) (lf 3557138469)) (node (lf 1630279) (lf 8265105209906579554348) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 137998642053140) (lf 15906676933) (lf 15906676933)) (node (lf 3424565) (lf 747674507178983436) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221568645) (lf 3342711) (lf 8560027921910960783380) (lf 13221568645)) (node (lf 61026049810471) (lf 7526983236581629083676) (lf 9003056051943247773766) (lf 61026049810471)) (node (lf 1062970472097415308) (lf 9298122882434240004148) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507192058031) (lf 138005084799024) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1171595) (lf 864777994370547742) (lf 7305739397988488773654) (lf 1171595)) (node (lf 65424767508503) (lf 8855446047466539712540) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510288983) (lf 9371909869724328706120) (lf 6510288983) (lf 6510288983)) (node (lf 13798732086116386390070) (lf 7969624018563054534664) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1261038683465875464) (lf 878307492533633076) (lf 8781532974780047196196) (lf 1261038683465875464)) (node (lf 12685058205) (lf 8855446048566051340318) (lf 12685058205) (lf 12685058205)) (node (lf 1827031) (lf 1130494775330652172) (lf 1827031) (lf 1827031)) (node (lf 3219847) (lf 8707745983091911983112) (lf 3219847) (lf 3219847))) (node (node (lf 1035923583015338118) (lf 1144021520621748288) (lf 972885277557686320) (lf 1035923583015338118)) (node (lf 40136939708425) (lf 9371756733043346669614) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 891797948437413910) (lf 16040927463) (lf 16040927463)) (node (lf 3408193) (lf 8707691942095406694412) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4764917767) (lf 3244417) (lf 7231952420594004721684) (lf 4764917767)) (node (lf 3288719405) (lf 9371720694350722990108) (lf 9076843038133824847960) (lf 3288719405)) (node (lf 12396716473473078755400) (lf 963880277192015926) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 7584211049) (lf 1130512371275055172) (lf 7584211049) (lf 7584211049))) (node (node (lf 10134659219) (lf 1080971123556745246) (lf 7969885235038023893014) (lf 10134659219)) (node (lf 4362543157) (lf 783713200205316126) (lf 4362543157) (lf 4362543157)) (node (lf 1007711) (lf 8855446079352376918102) (lf 1007711) (lf 1007711)) (node (lf 16443580633) (lf 6124994647185017716744) (lf 16443580633) (lf 16443580633))) (node (node (lf 85837127663780156267462668) (lf 1144013269854871604) (lf 9076770951952484466724) (lf 85837127663780156267462668)) (node (lf 12953575599) (lf 7379508371979579588652) (lf 12953575599) (lf 12953575599)) (node (lf 942181) (lf 1098963530625744908) (lf 942181) (lf 942181)) (node (lf 3408153) (lf 8781623031379431981064) (lf 3408153) (lf 3408153))) (node (node (lf 3825508361) (lf 963882483530252364) (lf 1062977062656868400) (lf 3825508361)) (node (lf 57730333745161) (lf 7527172397661583638574) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257865) (lf 972867689868099620) (lf 15638257865) (lf 15638257865)) (node (lf 3408201) (lf 6051198666989325418510) (lf 3408201) (lf 3408201)))) (node (node (node (lf 13490004101) (lf 864776894858919964) (lf 8707836061681529323540) (lf 13490004101)) (node (lf 1089970077883973778) (lf 9297969746852769595420) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 12544308438262711205908) (lf 1144037459110920246) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 132507192107241) (lf 1130531063107223622) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 98966516703378) (lf 918841537910636588) (lf 9076861016248450646038) (lf 98966516703378)) (node (lf 1564861) (lf 9297969747952281223198) (lf 1564861) (lf 1564861)) (node (lf 1728667) (lf 1130493675550572552) (lf 1728667) (lf 1728667)) (node (lf 2072701) (lf 7969732104954111623176) (lf 2072701) (lf 2072701))) (node (node (lf 15100797085) (lf 123158389325878) (lf 7305739406784581795878) (lf 15100797085)) (node (lf 614467) (lf 7896071249239915102252) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 675621316220600340) (lf 1990819) (lf 1990819)) (node (lf 3227943) (lf 666609716033650700) (lf 3227943) (lf 3227943))) (node (node (lf 11745452171) (lf 1080981571400237142) (lf 1098979471933440056) (lf 11745452171)) (node (lf 1044953874296258696) (lf 9298167915131978907694) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 62129722466349) (lf 1130512369261789222) (lf 62129722466349) (lf 62129722466349)) (node (lf 3424599) (lf 8560027918612425900046) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 286727) (lf 3440987) (lf 882783597659455502) (lf 286727)) (node (lf 26941055082509) (lf 1144031961552699459) (lf 9076861034940148318264) (lf 26941055082509)) (node (lf 15772262603) (lf 864790088797044788) (lf 15772262603) (lf 15772262603)) (node (lf 132507057873069) (lf 1044926383417786406) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7453250302387237781643) (lf 918841536836894748) (lf 6789140491931134230550) (lf 7453250302387237781643)) (node (lf 33538661720085) (lf 963856087936057372) (lf 33538661720085) (lf 33538661720085)) (node (lf 65426915254343) (lf 7896107289032050409536) (lf 65426915254343) (lf 65426915254343)) (node (lf 16175169768) (lf 1130538759688732742) (lf 16175169768) (lf 16175169768))) (node (node (lf 2080563219) (lf 1008913530458210348) (lf 747687703466000420) (lf 2080563219)) (node (lf 1564851) (lf 963857187447685150) (lf 1564851) (lf 1564851)) (node (lf 794717) (lf 828747552714588168) (lf 794717) (lf 794717)) (node (lf 1139548161054703804) (lf 6789149491433807593480) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1843357) (lf 138546787147830) (lf 7305793449980110340134) (lf 1843357)) (node (lf 1728707) (lf 7527172396562072010796) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 85222083657748) (lf 7047258181) (lf 7047258181)) (node (lf 3506473) (lf 675616913140924428) (lf 3506473) (lf 3506473)))) (node (node (node (lf 7158066364012550996100) (lf 3244397) (lf 8559964871516177481748) (lf 7158066364012550996100)) (node (lf 1062952877763674252) (lf 1144046259834699888) (lf 9003056050843736145988) (lf 1062952877763674252)) (node (lf 100344827939107644646129676) (lf 8265042163909842763828) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8855504637150434525356) (lf 10402529328) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7527046286980775231620) (lf 774708756708950046) (lf 828744798566744086) (lf 7527046286980775231620)) (node (lf 134702322458773) (lf 9298059818845317169180) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116066455) (lf 9371954901322555981888) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664576181) (lf 1130533264412213352) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 963857191810515078) (lf 1008901984982138926) (lf 7305739405685070168100) (lf 963857191810515078)) (node (lf 4094074925) (lf 9298059819944828796958) (lf 4094074925) (lf 4094074925)) (node (lf 1826911) (lf 1098963530357309448) (lf 1826911) (lf 1826911)) (node (lf 8523751521) (lf 7231952413996934955016) (lf 8523751521) (lf 8523751521))) (node (node (lf 810742502000967812) (lf 1008911876090257472) (lf 9003074048749571244070) (lf 810742502000967812)) (node (lf 12027736550504384708614) (lf 9298167914032467279916) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9003074085041038983332) (lf 1130531059751780372) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3424567) (lf 8560036924712169029644) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221666949) (lf 3391869) (lf 7231871355800711905300) (lf 13221666949)) (node (lf 91277957880799342247591950) (lf 9371657643955939688476) (lf 1062968266563715152) (lf 91277957880799342247591950)) (node (lf 16040845455) (lf 9298239976024551850036) (lf 16040845455) (lf 16040845455)) (node (lf 140203773485231) (lf 891813891691561016) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1433743) (lf 918823944785068062) (lf 8781478923887937257494) (lf 1433743)) (node (lf 93696104730989123407855638) (lf 9372080982320913285148) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288969) (lf 9372026963314640552008) (lf 6510288969) (lf 6510288969)) (node (lf 17114783959) (lf 6051198663690790535176) (lf 17114783959) (lf 17114783959))) (node (node (lf 237595) (lf 963869287243235380) (lf 8560181053094384680996) (lf 237595)) (node (lf 1564735) (lf 9372080983420424912926) (lf 1564735) (lf 1564735)) (node (lf 17114587295) (lf 1130511268005314572) (lf 17114587295) (lf 17114587295)) (node (lf 3350935) (lf 8560181037701221892104) (lf 3350935) (lf 3350935))) (node (node (lf 2617548809) (lf 963880284506996808) (lf 972886377069330480) (lf 2617548809)) (node (lf 48933166964745) (lf 1008901980485500974) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911047) (lf 1130522263792844822) (lf 16040911047) (lf 16040911047)) (node (lf 3547567) (lf 891789697402585100) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355786375) (lf 774708756574732316) (lf 8707691946493453205524) (lf 13355786375)) (node (lf 62126769446959) (lf 8264925057125391384604) (lf 62126769446959) (lf 62126769446959)) (node (lf 712787) (lf 963882476215304246) (lf 712787) (lf 712787)) (node (lf 62129856716849) (lf 1130531062973005892) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7748434236364146507923) (lf 1144001175226966046) (lf 9076689879462610255894) (lf 7748434236364146507923)) (node (lf 12886417588) (lf 8264925058224903012382) (lf 12886417588) (lf 12886417588)) (node (lf 1827037) (lf 9372081014206750490710) (lf 1827037) (lf 1827037)) (node (lf 135256306679992) (lf 675614716265152520) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 10551816850382935736334) (lf 109962102112310) (lf 9076861023945032040484) (lf 10551816850382935736334)) (node (lf 17114325151) (lf 9297969755648862617644) (lf 17114325151) (lf 17114325151)) (node (lf 1990885) (lf 137998239137806) (lf 1990885) (lf 1990885)) (node (lf 3440925) (lf 9003056017858387312648) (lf 3440925) (lf 3440925))) (node (node (lf 7046832137) (lf 1080976073842098252) (lf 7305793459875714990136) (lf 7046832137)) (node (lf 128107668906183) (lf 9371846805035894243374) (lf 128107668906183) (lf 128107668906183)) (node (lf 1925227) (lf 1071946881670430756) (lf 1925227) (lf 1925227)) (node (lf 3178833) (lf 6051207674188580175886) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 972855590743834638) (lf 1204357)) (node (lf 90671650296583557193433100) (lf 1080987068958376032) (lf 8707755023276515573828) (lf 90671650296583557193433100)) (node (lf 1679437) (lf 1008905279020384308) (lf 1679437) (lf 1679437)) (node (lf 139104396091621) (lf 1071947981182058534) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9887797121270128132100) (lf 1008895937198424092) (lf 7969732112650693017622) (lf 9887797121270128132100)) (node (lf 93091568025198314593337364) (lf 1144000075715231772) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215151174) (lf 9371846814931498893376) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443662547) (lf 138004279394384) (lf 16443662547) (lf 16443662547))) (node (node (lf 3691241495) (lf 1135014320024813612) (lf 8781397866791225835556) (lf 3691241495)) (node (lf 1466539) (lf 1144001175226859550) (lf 1466539) (lf 1466539)) (node (lf 761933) (lf 891797947497889800) (lf 761933) (lf 761933)) (node (lf 2089087) (lf 7969741112153366380552) (lf 2089087) (lf 2089087))) (node (node (lf 303139) (lf 139651063988278) (lf 8707745999584586399782) (lf 303139)) (node (lf 125907840344261) (lf 9298059827641410191404) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564517) (lf 828743703551475732) (lf 7852564517) (lf 7852564517)) (node (lf 3506477) (lf 738667307924226060) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4630585349) (lf 3482023) (lf 6125057704176870785044) (lf 4630585349)) (node (lf 26941189349415) (lf 1144052856904466556) (lf 1044943972181082182) (lf 26941189349415)) (node (lf 130306960629957) (lf 7896125296833490157620) (lf 130306960629957) (lf 130306960629957)) (node (lf 1957999) (lf 127553751547952) (lf 1957999) (lf 1957999))) (node (node (lf 9961448981879698046982) (lf 810737553727979550) (lf 972859988790083606) (lf 9961448981879698046982)) (node (lf 9002839869819446395028) (lf 8855355975473992138780) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076770979996205891734) (lf 7896125307828606435400) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104664461493) (lf 1108013062084804712) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3825393673) (lf 1135002771931029550) (lf 8707691955289546227748) (lf 3825393673)) (node (lf 8389107757) (lf 8855355976573503766558) (lf 8389107757) (lf 8389107757)) (node (lf 8523604055) (lf 1130481581190922252) (lf 8523604055) (lf 8523604055)) (node (lf 8389533761) (lf 8560117987306438590472) (lf 8389533761) (lf 8389533761))) (node (node (lf 8412526040113556504708) (lf 1080969471201927232) (lf 101160438923312) (lf 8412526040113556504708)) (node (lf 15503909063) (lf 9372080991117006307372) (lf 15503909063) (lf 15503909063)) (node (lf 7047274567) (lf 747680004065943574) (lf 7047274567) (lf 7047274567)) (node (lf 3359035) (lf 76971183046668) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1006706695) (lf 3539325) (lf 828743699055116308) (lf 1006706695)) (node (lf 131403384971407) (lf 7084324429206577840156) (lf 1062977062656868432) (lf 131403384971407)) (node (lf 130856783528078) (lf 918839882200645686) (lf 130856783528078) (lf 130856783528078)) (node (lf 16040911023) (lf 1044936279022436408) (lf 16040911023) (lf 16040911023))) (node (node (lf 9597722761) (lf 963857187447791646) (lf 7969876227838769135638) (lf 9597722761)) (node (lf 1515577) (lf 7379472335485979164702) (lf 1515577) (lf 1515577)) (node (lf 15101272265) (lf 9371909871923351961676) (lf 15101272265) (lf 15101272265)) (node (lf 1144050111280365782) (lf 7231790284410349322248) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1269907) (lf 1008905279020490804) (lf 1044925280483409956) (lf 1269907)) (node (lf 8523358271) (lf 7527055302971760164908) (lf 8523358271) (lf 8523358271)) (node (lf 6510321745) (lf 137998105182220) (lf 6510321745) (lf 6510321745)) (node (lf 3178765) (lf 972852292208951304) (lf 3178765) (lf 3178765))) (node (node (lf 7046832167) (lf 1080973869248479299) (lf 118753162035248) (lf 7046832167)) (node (lf 44535120437257) (lf 7379562416274619760686) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 1130494776941264932) (lf 15503777959) (lf 15503777959)) (node (lf 3293509) (lf 1062926485121794060) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208417415) (lf 878297595318222876) (lf 882786896194338836) (lf 11208417415)) (node (lf 7583834161) (lf 810733698457960476) (lf 7583834161) (lf 7583834161)) (node (lf 1089988771729391762) (lf 1144026463994478646) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7584194641) (lf 1130537660042870852) (lf 7584194641) (lf 7584194641))) (node (node (lf 237589) (lf 94568939175980) (lf 1071939182068891670) (lf 237589)) (node (lf 1007677) (lf 810734797969588254) (lf 1007677) (lf 1007677)) (node (lf 1810587) (lf 9372081028500401651824) (lf 1810587) (lf 1810587)) (node (lf 134155989614776) (lf 9002686722688942260232) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 10671546511) (lf 112163272884278) (lf 91264834207782) (lf 10671546511)) (node (lf 4362543153) (lf 963864884029079596) (lf 4362543153) (lf 4362543153)) (node (lf 1990887) (lf 1130522263255973902) (lf 1990887) (lf 1990887)) (node (lf 3359007) (lf 7969633027961332547596) (lf 3359007) (lf 3359007))) (node (node (lf 1400875) (lf 1144026466477916236) (lf 8707746009480191049784) (lf 1400875)) (node (lf 119310502109321) (lf 9298077843139431333934) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906726059) (lf 91269867372582) (lf 15906726059) (lf 15906726059)) (node (lf 3391829) (lf 6125057700878335901710) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204359) (lf 3162467) (lf 6051207677487115059220) (lf 1204359)) (node (lf 90673421238057828838834188) (lf 1144037461594194016) (lf 1044942872669454404) (lf 90673421238057828838834188)) (node (lf 59928820162629) (lf 7379562419573154644020) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091565) (lf 1107976778201088038) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13758472325) (lf 1080949679992627228) (lf 747680004737122326) (lf 13758472325)) (node (lf 134702322573477) (lf 8265006121918684200988) (lf 134702322573477) (lf 134702322573477)) (node (lf 103367511432038389123694614) (lf 9298077853035035983936) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16309182643) (lf 138005084799056) (lf 16309182643) (lf 16309182643))) (node (node (lf 47832447049751) (lf 810743601377476654) (lf 90165322580004) (lf 47832447049751)) (node (lf 2056363) (lf 8265006123018195828766) (lf 2056363) (lf 2056363)) (node (lf 6241755165) (lf 972862740790706184) (lf 6241755165) (lf 6241755165)) (node (lf 1148555360443678942) (lf 828737101985349640) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1400995) (lf 918839888039215168) (lf 7969885243834116915238) (lf 1400995)) (node (lf 8412634141899923931268) (lf 8855355984270085161004) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241477) (lf 891797948303196180) (lf 15638241477) (lf 15638241477)) (node (lf 3506479) (lf 7969732107153134878732) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9463472261) (lf 3252619) (lf 7305649324896429572116) (lf 9463472261)) (node (lf 61026184060967) (lf 711654506655629340) (lf 8560262136579375169606) (lf 61026184060967)) (node (lf 1062962225558880396) (lf 9371864822732938641460) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507192090799) (lf 130852286480432) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1215997190170861574) (lf 86865915330590) (lf 1098960780235505686) (lf 1215997190170861574)) (node (lf 65424767508531) (lf 8855401011470265925660) (lf 65424767508531) (lf 65424767508531)) (node (lf 6510288983) (lf 8265105225299742343240) (lf 6510288983) (lf 6510288983)) (node (lf 69826975031351) (lf 1130537662861443182) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 5972860937) (lf 107214463746100) (lf 7969876235535350530084) (lf 5972860937)) (node (lf 12953559197) (lf 8855401012569777553438) (lf 12953559197) (lf 12953559197)) (node (lf 1843423) (lf 738675560435449868) (lf 1843423) (lf 1843423)) (node (lf 3162371) (lf 882780299124572168) (lf 3162371) (lf 3162371))) (node (node (lf 88859811120685952352403462) (lf 1135014321366990912) (lf 1107986671322202160) (lf 88859811120685952352403462)) (node (lf 44535120453701) (lf 8264952088618760306734) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798663) (lf 1130504671606538262) (lf 7986798663) (lf 7986798663)) (node (lf 3506491) (lf 7231952416195958210572) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1543626759) (lf 3441023) (lf 1062930883168043028) (lf 1543626759)) (node (lf 1071952929991475342) (lf 8264916049926136627228) (lf 1071986461069115472) (lf 1071952929991475342)) (node (lf 62127843418185) (lf 1135012667535654966) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946281) (lf 1098979474550980664) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9530605704) (lf 1008913529518686238) (lf 9002893895968383074326) (lf 9530605704)) (node (lf 4362543159) (lf 8855211861385427648542) (lf 4362543159) (lf 4362543159)) (node (lf 1007709) (lf 9298239989218691383372) (lf 1007709) (lf 1007709)) (node (lf 16577798361) (lf 8559955857719852957704) (lf 16577798361) (lf 16577798361))) (node (node (lf 10478164980977407000588) (lf 1135006073083625524) (lf 8560262117887677497380) (lf 10478164980977407000588)) (node (lf 4228243487) (lf 9371729710346070769708) (lf 4228243487) (lf 4228243487)) (node (lf 15101305049) (lf 1130531059214909452) (lf 15101305049) (lf 15101305049)) (node (lf 3211535) (lf 1107960283043332104) (lf 3211535) (lf 3211535))) (node (node (lf 3825606693) (lf 1144024264971190339) (lf 1044953867785797680) (lf 3825606693)) (node (lf 57730333810761) (lf 8855301942174068244526) (lf 57730333810761) (lf 57730333810761)) (node (lf 13282160193960349040712) (lf 882795697320525860) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3260743) (lf 8707836057283482812428) (lf 3260743) (lf 3260743)))) (node (node (node (lf 73733) (lf 85766403702812) (lf 8560181044298291658772) (lf 73733)) (node (lf 12148170899) (lf 7896017197248293535772) (lf 12148170899) (lf 12148170899)) (node (lf 7852302357) (lf 1144031961552699446) (lf 7852302357) (lf 7852302357)) (node (lf 7584161841) (lf 138001997496390) (lf 7584161841) (lf 7584161841))) (node (node (lf 99516339626117) (lf 900814494413422636) (lf 8707908120375079010326) (lf 99516339626117)) (node (lf 417835) (lf 7896017198347805163550) (lf 417835) (lf 417835)) (node (lf 1826971) (lf 698140414741495816) (lf 1826971) (lf 1826971)) (node (lf 2089211) (lf 7231862342004387381256) (lf 2089211) (lf 2089211))) (node (node (lf 8191210140077751713934) (lf 123151745204259) (lf 1098969576328527910) (lf 8191210140077751713934)) (node (lf 106115624304824) (lf 1144008871808253996) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925315) (lf 1130534357884059662) (lf 1925315) (lf 1925315)) (node (lf 3490079) (lf 666609713886167052) (lf 3490079) (lf 3490079))) (node (node (lf 11745468587) (lf 1008923977362178134) (lf 972878680488017976) (lf 11745468587)) (node (lf 972888033719779464) (lf 9298122879135705120814) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1941613) (lf 882796796832153638) (lf 1941613) (lf 1941613)) (node (lf 3539285) (lf 7305649321597894688782) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1335435) (lf 3211625) (lf 7231799298206673846292) (lf 1335435)) (node (lf 130303739076749) (lf 1135039055815114819) (lf 8560262135479863541828) (lf 130303739076749)) (node (lf 100344827939109294114947140) (lf 8855301945472603127860) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307497500845) (lf 107762541953072) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 95118293049477) (lf 1135014318951071772) (lf 7969741119849947774998) (lf 95118293049477)) (node (lf 101716973625493) (lf 7527172387765978988572) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441649815) (lf 9298122889031309770816) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566517) (lf 1062968269717995608) (lf 8389566517) (lf 8389566517))) (node (node (lf 963857191810515078) (lf 864786790463569966) (lf 1071946878650023972) (lf 963857191810515078)) (node (lf 4362575925) (lf 7527172388865490616350) (lf 4362575925) (lf 4362575925)) (node (lf 15101304989) (lf 1062934733338279944) (lf 15101304989) (lf 15101304989)) (node (lf 9408965512754617893054) (lf 972852292208689160) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 3557072901) (lf 963875884313002048) (lf 8707836071577133973542) (lf 3557072901)) (node (lf 12027736550504451858498) (lf 8855401020266358947884) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15906676901) (lf 972862741596012564) (lf 15906676901) (lf 15906676901)) (node (lf 3506485) (lf 6789149493632830849036) (lf 3506485) (lf 3506485)))) (node (node (node (lf 10000375941) (lf 3449251) (lf 8707601874500905631764) (lf 10000375941)) (node (lf 61026049810447) (lf 7895918118056491204636) (lf 9076843028238220197958) (lf 61026049810447)) (node (lf 16040681671) (lf 9371909858729212428340) (lf 16040681671) (lf 16040681671)) (node (lf 17114734831) (lf 135250333057072) (lf 17114734831) (lf 17114734831))) (node (node (lf 11745222791) (lf 878307491057238046) (lf 828744800177422358) (lf 11745222791)) (node (lf 30239992635415) (lf 9298167905236374257692) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973401673) (lf 8855446071655795523656) (lf 5973401673) (lf 5973401673)) (node (lf 13798700558169410289718) (lf 8559919828922833928200) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1261056275651919880) (lf 900818892459933748) (lf 9002893903664964468772) (lf 1261056275651919880)) (node (lf 16980091061) (lf 9298167906335885885470) (lf 16980091061) (lf 16980091061)) (node (lf 17114587351) (lf 85221546786828) (lf 17114587351) (lf 17114587351)) (node (lf 3227907) (lf 9002893888271801679880) (lf 3227907) (lf 3227907))) (node (node (lf 126455045701766) (lf 918844280247222339) (lf 1044942872669356080) (lf 126455045701766)) (node (lf 48933703852103) (lf 864786790262161454) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577798375) (lf 85222218137622) (lf 16577798375) (lf 16577798375)) (node (lf 3440961) (lf 7305793435686459179020) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4765048839) (lf 131954482479139) (lf 7305739396888977145876) (lf 4765048839)) (node (lf 35737416622125) (lf 783712100693688348) (lf 9076861052532334362712) (lf 35737416622125)) (node (lf 1513262256791060552) (lf 1008916274136809526) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 62129856913489) (lf 107762542051396) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013707411) (lf 1134996726899245086) (lf 8560181045397803286550) (lf 12013707411)) (node (lf 4362543157) (lf 7084333437505344225310) (lf 4362543157) (lf 4362543157)) (node (lf 778267) (lf 9298167937122211463254) (lf 778267) (lf 778267)) (node (lf 16443580601) (lf 675614714117668872) (lf 16443580601) (lf 16443580601))) (node (node (lf 10537312397) (lf 1144021519816441908) (lf 8707908128071660404772) (lf 10537312397)) (node (lf 12953575583) (lf 7527082324569524437036) (lf 12953575583) (lf 12953575583)) (node (lf 843811) (lf 1130537656284774412) (lf 843811) (lf 843811)) (node (lf 3424537) (lf 9002983960264349253640) (lf 3424537) (lf 3424537))) (node (node (lf 7046897701) (lf 1008918477656555596) (lf 1071984262045827120) (lf 7046897701)) (node (lf 99135164195684672269221896) (lf 7896107279136445759534) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16175145189) (lf 1044925283906158628) (lf 16175145189) (lf 16175145189)) (node (lf 3375437) (lf 6124985643284297842702) (lf 3375437) (lf 3375437)))) (node (node (node (lf 109960357789828) (lf 878307490923020316) (lf 8707908119275567382548) (lf 109960357789828)) (node (lf 1482805) (lf 9371756723147742019612) (lf 1482805) (lf 1482805)) (node (lf 12544308436063285182484) (lf 1135039055815114806) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 132507124990184) (lf 1130533262130511942) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 98966046916740) (lf 963864884029186092) (lf 747687701318516772) (lf 98966046916740)) (node (lf 1548467) (lf 9371756724247253647390) (lf 1548467) (lf 1548467)) (node (lf 2056395) (lf 747682759421771784) (lf 2056395) (lf 2056395)) (node (lf 8389566573) (lf 8560027915313891016712) (lf 8389566573) (lf 8389566573))) (node (node (lf 1581215) (lf 131952334995510) (lf 828753596270444582) (lf 1581215)) (node (lf 680003) (lf 8265006130714777223212) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 738675560972320788) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260711) (lf 7969660049559096819724) (lf 3260711) (lf 3260711))) (node (node (lf 8633859947400709554314) (lf 1135024764781297750) (lf 8707836081472738623544) (lf 8633859947400709554314)) (node (lf 1044953874296242312) (lf 9371954891426951331886) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 68726792233005) (lf 91269867634726) (lf 68726792233005) (lf 68726792233005)) (node (lf 3490135) (lf 9002749776382260445198) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539291) (lf 7969876223440722624526) (lf 77978150488493595035746308)) (node (lf 59926672416805) (lf 1144031966183538774) (lf 891820483728162884) (lf 59926672416805)) (node (lf 13758980235) (lf 900818886352879668) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639757) (lf 1130531060959739942) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1155085) (lf 963859940924637212) (lf 7231862349700968775702) (lf 1155085)) (node (lf 64324987297813) (lf 1008892084880850972) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106488855) (lf 8265042170506912530496) (lf 48934106488855) (lf 48934106488855)) (node (lf 1990771) (lf 118757658394704) (lf 1990771) (lf 1990771))) (node (node (lf 3691175955) (lf 1080958479508570156) (lf 7969741127546529169444) (lf 3691175955)) (node (lf 1564843) (lf 1008893184392478750) (lf 1564843) (lf 1564843)) (node (lf 6510321741) (lf 1130504670667014152) (lf 6510321741) (lf 6510321741)) (node (lf 1139548161054572732) (lf 7231871349203642138632) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 15101075613) (lf 138551552344118) (lf 882796791798988838) (lf 15101075613)) (node (lf 1613893) (lf 7896107278036934131756) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 137998641790996) (lf 7315693637) (lf 7315693637)) (node (lf 3375405) (lf 6789077436038792790028) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1089541) (lf 3309933) (lf 8707538824106122330132) (lf 1089541)) (node (lf 8707709974640019669132) (lf 1144052852273938467) (lf 9076843027138708570180) (lf 8707709974640019669132)) (node (lf 100344827939109294114897932) (lf 8855337974269622157364) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9298240007368015970476) (lf 16844980272) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1171471) (lf 774706001822973982) (lf 882787994900496406) (lf 1171471)) (node (lf 6936804533563976614036) (lf 9371846795140289593372) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061571270) (lf 9298239982621621616704) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980549861) (lf 1071984265065775208) (lf 16980549861) (lf 16980549861))) (node (node (lf 1543675913) (lf 1008901980485607470) (lf 828752496758816804) (lf 1543675913)) (node (lf 4094074909) (lf 9371846796239801221150) (lf 4094074909) (lf 4094074909)) (node (lf 6510338135) (lf 1130537656016338952) (lf 6510338135) (lf 6510338135)) (node (lf 8523751489) (lf 7305739390291907379208) (lf 8523751489) (lf 8523751489))) (node (node (lf 1026919682631049378) (lf 1008913531800387648) (lf 9076861025044543668262) (lf 1026919682631049378)) (node (lf 14430052551) (lf 9371954890327439704108) (lf 14430052551) (lf 14430052551)) (node (lf 1892455) (lf 1062934734143586324) (lf 1892455) (lf 1892455)) (node (lf 3473719) (lf 828739301008605196) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13221798021) (lf 3416479) (lf 747678907372978196) (lf 13221798021)) (node (lf 91277957943850287122169870) (lf 6420241642551826022428) (lf 1071975465952673872) (lf 91277957943850287122169870)) (node (lf 130856783528134) (lf 9372026952319524274228) (lf 130856783528134) (lf 130856783528134)) (node (lf 16040943791) (lf 1130512370469748792) (lf 16040943791) (lf 16040943791))) (node (node (lf 96217938911371) (lf 918821190502998046) (lf 9076626829067826954262) (lf 96217938911371)) (node (lf 93696104703966975552176150) (lf 6420241643651337650206) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123709622509769) (lf 9372081006510169096264) (lf 123709622509769) (lf 123709622509769)) (node (lf 16577781975) (lf 6124985639985762959368) (lf 16577781975) (lf 16577781975))) (node (node (lf 253979) (lf 963869282075697204) (lf 8707755005684329529380) (lf 253979)) (node (lf 4362592311) (lf 6641611587432091074604) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 891797947766325260) (lf 1843297) (lf 1843297)) (node (lf 3449251) (lf 8707754990291166740488) (lf 3449251) (lf 3449251))) (node (node (lf 7046750245) (lf 1008916278633300040) (lf 1044943972181000240) (lf 7046750245)) (node (lf 57729259986953) (lf 1080959575597170734) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 1044920335768289302) (lf 16040911015) (lf 16040911015)) (node (lf 3178821) (lf 8707754992490189996044) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10134610055) (lf 774704902311346204) (lf 9002839851673342902292) (lf 10134610055)) (node (lf 4362477613) (lf 8855220867485170778140) (lf 4362477613) (lf 4362477613)) (node (lf 16309215443) (lf 1008918473160097846) (lf 16309215443) (lf 16309215443)) (node (lf 7584194665) (lf 1062957274601717828) (lf 7584194665) (lf 7584194665))) (node (node (lf 1220629) (lf 1144021518340046878) (lf 972859988790345750) (lf 1220629)) (node (lf 516157) (lf 8855220868584682405918) (lf 516157) (lf 516157)) (node (lf 1810643) (lf 9298240000213807661152) (lf 1810643) (lf 1810643)) (node (lf 135256306548920) (lf 7969669054559328321544) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 10551960982613777399830) (lf 109964249595958) (lf 828753594659766310) (lf 10551960982613777399830)) (node (lf 1144019871287591070) (lf 9371756731943835041836) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1876163) (lf 828747553117241358) (lf 1876163) (lf 1876163)) (node (lf 3473693) (lf 9076842994153359736840) (lf 3473693) (lf 3473693))) (node (node (lf 7046897673) (lf 1135019267223158860) (lf 882806687403638840) (lf 7046897673)) (node (lf 119310502125705) (lf 7896125293534955274286) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449976939) (lf 1130534359360454692) (lf 7449976939) (lf 7449976939)) (node (lf 3211601) (lf 6124994650483552600078) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 1044913185855504398) (lf 1335429)) (node (lf 90673421238059478307651620) (lf 1135030262339436640) (lf 9002902928456405270596) (lf 90673421238059478307651620)) (node (lf 44535388921925) (lf 1080962874132054068) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057823949) (lf 1130534359494672422) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11610988683) (lf 1008892084880957468) (lf 8560027923010472411158) (lf 11610988683)) (node (lf 93091568025198314593222676) (lf 7379562406379015110684) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103366625961301253300994070) (lf 7896125303430559924288) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443662515) (lf 129752774836304) (lf 16443662515) (lf 16443662515))) (node (node (lf 5838725143) (lf 1144008874291871788) (lf 828752495148138532) (lf 5838725143)) (node (lf 1466523) (lf 7379562407478526738462) (lf 1466523) (lf 1466523)) (node (lf 1024093) (lf 1130512367248523272) (lf 1024093) (lf 1024093)) (node (lf 8523800687) (lf 8560036922513145774088) (lf 8523800687) (lf 8523800687))) (node (node (lf 319523) (lf 900825489529700416) (lf 9002893904764476096550) (lf 319523)) (node (lf 112713432342661) (lf 9371846803936382615596) (lf 112713432342661) (lf 112713432342661)) (node (lf 6778560549) (lf 1130504671472320532) (lf 6778560549) (lf 6778560549)) (node (lf 3359023) (lf 6789140486433576091660) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1409392645) (lf 3309941) (lf 738671705970737172) (lf 1409392645)) (node (lf 26941189349391) (lf 6346391615862070296604) (lf 1062958370958999622) (lf 26941189349391)) (node (lf 130305886822541) (lf 8265060178308352278580) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826572574767) (lf 138004279394352) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1215988393071165446) (lf 810734798842003486) (lf 1044917583901753366) (lf 1215988393071165446)) (node (lf 9002857884217955877012) (lf 9298077833243826683932) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061472918) (lf 8265060189303468556360) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1135041812513980596) (lf 1130538761970434152) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5972877321) (lf 1144009973803499566) (lf 9002839860469435924516) (lf 5972877321)) (node (lf 8389107741) (lf 9298077834343338311710) (lf 8389107741) (lf 8389107741)) (node (lf 6376054815) (lf 698139315498287116) (lf 6376054815) (lf 6376054815)) (node (lf 8389402689) (lf 8707691939896383438856) (lf 8389402689) (lf 8389402689))) (node (node (lf 1368103) (lf 1080971125838446656) (lf 972878680487821360) (lf 1368103)) (node (lf 14430036103) (lf 7084360467899201519662) (lf 14430036103) (lf 14430036103)) (node (lf 7047274535) (lf 747682760361295894) (lf 7047274535) (lf 7047274535)) (node (lf 3391803) (lf 972854491231944716) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1543577607) (lf 3359103) (lf 882786895388868628) (lf 1543577607)) (node (lf 131403384938639) (lf 7379472334386467536924) (lf 1071984262045827152) (lf 131403384938639)) (node (lf 130856783495310) (lf 963875879145439286) (lf 130856783495310) (lf 130856783495310)) (node (lf 17114718383) (lf 1130531062167699512) (lf 17114718383) (lf 17114718383))) (node (node (lf 1171597) (lf 963877533244899358) (lf 8560172038198548529174) (lf 1171597)) (node (lf 35737953558581) (lf 7527046288075924013086) (lf 35737953558581) (lf 35737953558581)) (node (lf 123159866687688) (lf 8855446073854818779212) (lf 123159866687688) (lf 123159866687688)) (node (lf 16577896681) (lf 7305577260705321746440) (lf 16577896681) (lf 16577896681))) (node (node (lf 1269899) (lf 1008913530995081268) (lf 1071946878650286116) (lf 1269899)) (node (lf 4228309039) (lf 8264925065921484406828) (lf 4228309039) (lf 4228309039)) (node (lf 6510288977) (lf 972862741059141644) (lf 6510288977) (lf 6510288977)) (node (lf 3195149) (lf 1044909887320621064) (lf 3195149) (lf 3195149))) (node (node (lf 3825524745) (lf 1080973874818842696) (lf 127550328799280) (lf 3825524745)) (node (lf 57730333745221) (lf 7527136368864564609070) (lf 57730333745221) (lf 57730333745221)) (node (lf 9076870068535266164902) (lf 90170355744804) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162439) (lf 1071933684510752780) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355901063) (lf 810737553593761820) (lf 7969876226739257507860) (lf 13355901063)) (node (lf 1466419) (lf 7084360458003596869660) (lf 1466419) (lf 1466419)) (node (lf 7852466245) (lf 1008923970718318646) (lf 7852466245) (lf 7852466245)) (node (lf 7584194609) (lf 1107993270875504708) (lf 7584194609) (lf 7584194609))) (node (node (lf 434197) (lf 864785697394393132) (lf 8560262110191096102934) (lf 434197)) (node (lf 516147) (lf 7084360459103108497438) (lf 516147) (lf 516147)) (node (lf 1827027) (lf 698134917183275016) (lf 1827027) (lf 1827027)) (node (lf 1024123) (lf 6125057697579801018376) (lf 1024123) (lf 1024123))) (node (node (lf 12819095703) (lf 117658683621430) (lf 972868784883105830) (lf 12819095703)) (node (lf 11806208975238779568176) (lf 1008900880973873196) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892547) (lf 1130531059349127182) (lf 1892547) (lf 1892547)) (node (lf 3408159) (lf 5534689831825006821388) (lf 3408159) (lf 3408159))) (node (node (lf 3154485291) (lf 1144026463994478659) (lf 9002893914660080746552) (lf 3154485291)) (node (lf 128106595131529) (lf 9371864819434403758126) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943819) (lf 137999849750566) (lf 16040943819) (lf 16040943819)) (node (lf 3424597) (lf 738668407435853838) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1335431) (lf 3195235) (lf 6124994653782087483412) (lf 1335431)) (node (lf 90673421238059478307602444) (lf 1144037459110920259) (lf 1062957271447371844) (lf 90673421238059478307602444)) (node (lf 44535388872717) (lf 7527136372163099492404) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057627309) (lf 1130538757541249062) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11611119757) (lf 1080971123422527516) (lf 6789149499130388987926) (lf 11611119757)) (node (lf 134702322573461) (lf 8855301932278463594524) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311441748167) (lf 9371864829330008408128) (lf 119311441748167) (lf 119311441748167)) (node (lf 9224480056519836713138) (lf 135250333057104) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118208171532435) (lf 95668450803758) (lf 972867685371478052) (lf 118208171532435)) (node (lf 2056347) (lf 8855301933377975222302) (lf 2056347) (lf 2056347)) (node (lf 8389369885) (lf 1130522262853320712) (lf 8389369885) (lf 8389369885)) (node (lf 1148555360443678910) (lf 882780298319101960) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1466531) (lf 918839882200670272) (lf 972868784883367974) (lf 1466531)) (node (lf 1026930679425286276) (lf 9298077842039919706156) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638241445) (lf 81369229385748) (lf 15638241445) (lf 15638241445)) (node (lf 3375413) (lf 8560027917512914272268) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10000343173) (lf 3277175) (lf 738671708118220820) (lf 10000343173)) (node (lf 61026184060943) (lf 7084261378811794538524) (lf 8707836089169320017990) (lf 61026184060943)) (node (lf 1062970472097464460) (lf 8265105214304626065460) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 140203907735783) (lf 138004682096688) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10671480971) (lf 107212987351070) (lf 1107967979624464406) (lf 10671480971)) (node (lf 31339772698647) (lf 9298122869240100470812) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973401673) (lf 8855401035659521736776) (lf 5973401673) (lf 5973401673)) (node (lf 65427854778423) (lf 630578717843881992) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 5973155861) (lf 864790095440904244) (lf 8560172045895129923620) (lf 5973155861)) (node (lf 16980123837) (lf 9298122870339612098590) (lf 16980123837) (lf 16980123837)) (node (lf 17114603743) (lf 1130493675819008012) (lf 17114603743) (lf 17114603743)) (node (lf 3187075) (lf 7969876220142187741192) (lf 3187075) (lf 3187075))) (node (node (lf 95668720124038) (lf 1144019869408149568) (lf 891820483057057840) (lf 95668720124038)) (node (lf 48933166964805) (lf 8855247898978539700270) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986798631) (lf 882790749182656534) (lf 7986798631) (lf 7986798631)) (node (lf 3350935) (lf 828739302619283468) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617368583) (lf 3473791) (lf 1071938082557001748) (lf 2617368583)) (node (lf 1071961176664260750) (lf 8855211860285916020764) (lf 1108015258624950352) (lf 1071961176664260750)) (node (lf 62128917192781) (lf 1144019866924613686) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946257) (lf 1107986673805738040) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1204243) (lf 1080953531370700830) (lf 9076680872263355498518) (lf 1204243)) (node (lf 4362543159) (lf 9297933719155262193694) (lf 4362543159) (lf 4362543159)) (node (lf 778323) (lf 9372026965513663807564) (lf 778323) (lf 778323)) (node (lf 16577798329) (lf 8707529810309797806088) (lf 16577798329) (lf 16577798329))) (node (node (lf 10478164998020038606868) (lf 1135014320561684532) (lf 8707836070477622345764) (lf 10478164998020038606868)) (node (lf 8523341871) (lf 810742494550982700) (lf 8523341871) (lf 8523341871)) (node (lf 123709958095064) (lf 1062934733606715404) (lf 123709958095064) (lf 123709958095064)) (node (lf 3244303) (lf 8560262102494514708488) (lf 3244303) (lf 3244303))) (node (node (lf 3288637449) (lf 1144024269602144328) (lf 1062968266563715120) (lf 3288637449)) (node (lf 48933703852041) (lf 9298023799943902789678) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175145191) (lf 891802896575283236) (lf 16175145191) (lf 16175145191)) (node (lf 3293511) (lf 9076842996352382992396) (lf 3293511) (lf 3293511)))) (node (node (node (lf 598025) (lf 107212853133340) (lf 972858889278717972) (lf 598025)) (node (lf 16308936883) (lf 8264952078723155656732) (lf 16308936883) (lf 16308936883)) (node (lf 12544308438262711205956) (lf 1080987063388209206) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 62129454063665) (lf 972886381565771846) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 810733704834072708) (lf 900827139401121836) (lf 8781695096670051434518) (lf 810733704834072708)) (node (lf 1007659) (lf 8264952079822667284510) (lf 1007659) (lf 1007659)) (node (lf 1728715) (lf 1130485978969063432) (lf 1728715) (lf 1728715)) (node (lf 2056435) (lf 7305649318299359805448) (lf 2056435) (lf 2056435))) (node (node (lf 1302685) (lf 123156241842230) (lf 1107976775717486630) (lf 1302685)) (node (lf 565315) (lf 7379562415175108132908) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 1130537656418992142) (lf 1925283) (lf 1925283)) (node (lf 3522847) (lf 6789068428839538032652) (lf 3522847) (lf 3522847))) (node (node (lf 11611234443) (lf 1080981569252753494) (lf 1044936275599687736) (lf 11611234443)) (node (lf 1044945627757707400) (lf 9371909855430677545006) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68727060930637) (lf 1130511269750145062) (lf 68727060930637) (lf 68727060930637)) (node (lf 3359063) (lf 738668409583337486) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597579) (lf 3228009) (lf 7305586274501646270484) (lf 1597579)) (node (lf 846771849111306380) (lf 1135039060579942512) (lf 8707836088069808390212) (lf 846771849111306380)) (node (lf 100344237589254090412032012) (lf 9298023803242437673012) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127393965) (lf 138001863180336) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112710479093893) (lf 1144003926019784732) (lf 8560036930209727168534) (lf 112710479093893)) (node (lf 134702591025317) (lf 7896107269240841109532) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415255) (lf 9371909865326282195008) (lf 135804250415255) (lf 135804250415255)) (node (lf 13724936101522781798452) (lf 1130533263338471512) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 117658348609682) (lf 918829992434565166) (lf 1098968476816900132) (lf 117658348609682)) (node (lf 4362575917) (lf 7896107270340352737310) (lf 4362575917) (lf 4362575917)) (node (lf 16980353229) (lf 1130533257969762312) (lf 16980353229) (lf 16980353229)) (node (lf 8523849841) (lf 1044909887320358920) (lf 8523849841) (lf 8523849841))) (node (node (lf 88255274414894044026257412) (lf 963875879145463872) (lf 9002983976757023670310) (lf 88255274414894044026257412)) (node (lf 12027664485213765386246) (lf 9298122878036193493036) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16443547845) (lf 972858891627593748) (lf 16443547845) (lf 16443547845)) (node (lf 3522869) (lf 7231871351402665394188) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11074117765) (lf 3187075) (lf 9002749779680795328532) (lf 11074117765)) (node (lf 61026049777679) (lf 8264852999531353325596) (lf 9003074066341757288518) (lf 61026049777679)) (node (lf 13624729743) (lf 8855446060660679245876) (lf 13624729743) (lf 13624729743)) (node (lf 140203907735727) (lf 138005219033136) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1171591) (lf 900809546275553310) (lf 7969822184643240591382) (lf 1171591)) (node (lf 65424633159703) (lf 9371954881531346681884) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288969) (lf 9298167929425630068808) (lf 6510288969) (lf 6510288969)) (node (lf 17114783987) (lf 7969633025762309292040) (lf 17114783987) (lf 17114783987))) (node (node (lf 1261056277933637652) (lf 900827139937992756) (lf 9076680879959936892964) (lf 1261056277933637652)) (node (lf 12684992669) (lf 9371954882630858309662) (lf 12684992669) (lf 12684992669)) (node (lf 14967038111) (lf 137998104920076) (lf 14967038111) (lf 14967038111)) (node (lf 3293443) (lf 9076680864566774104072) (lf 3293443) (lf 3293443))) (node (node (lf 1035923583015338118) (lf 918844288233209928) (lf 1062957271447273520) (lf 1035923583015338118)) (node (lf 57729796874311) (lf 900815587817996334) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257863) (lf 137998776270870) (lf 15638257863) (lf 15638257863)) (node (lf 3473729) (lf 882782498147827724) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9597689991) (lf 734173611149213724) (lf 828743700665794580) (lf 9597689991)) (node (lf 62125695688749) (lf 7084333436405832597532) (lf 8781713156148537688168) (lf 62125695688749)) (node (lf 1513271052884082760) (lf 1080973869248479286) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 62129856913457) (lf 138001863278660) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14161191059) (lf 1134993975838007326) (lf 8707754997987748134934) (lf 14161191059)) (node (lf 466997) (lf 7379481342685233922078) (lf 466997) (lf 466997)) (node (lf 680011) (lf 9371954913417183887446) (lf 680011) (lf 680011)) (node (lf 16443449529) (lf 6789077433839769534472) (lf 16443449529) (lf 16443449529))) (node (node (lf 103914386137229) (lf 105564055535670) (lf 8781695104366632828964) (lf 103914386137229)) (node (lf 17114341567) (lf 7896017206044386557996) (lf 17114341567) (lf 17114341567)) (node (lf 106994141370981130044981282) (lf 698140415144149006) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490073) (lf 9076770936559321677832) (lf 3490073) (lf 3490073))) (node (node (lf 7046733833) (lf 1008918473160097859) (lf 1108013059601662000) (lf 7046733833)) (node (lf 119310502125765) (lf 8265042160611307880494) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638241481) (lf 1130531060825522212) (lf 15638241481) (lf 15638241481)) (node (lf 3391821) (lf 6789068429939049660430) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1138699) (lf 900805692213452828) (lf 9076861015148939018260) (lf 1138699)) (node (lf 64324987412517) (lf 864776894657511452) (lf 64324987412517) (lf 64324987412517)) (node (lf 12544308438262308438036) (lf 1144046255204073526) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 132507124990184) (lf 1071965573368102982) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 810733704834072708) (lf 963877534184423468) (lf 6789149506826970382372) (lf 810733704834072708)) (node (lf 1548459) (lf 864777994169139230) (lf 1548459) (lf 1548459)) (node (lf 1663131) (lf 1130494775062216712) (lf 1663131) (lf 1663131)) (node (lf 114852565098911132447113276) (lf 8707601867903835865096) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1843359) (lf 131948912074806) (lf 7969822193439333613606) (lf 1843359)) (node (lf 1614019) (lf 8855301941074556616748) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 1130493676355878932) (lf 1876069) (lf 1876069)) (node (lf 3309863) (lf 8559955859918876213260) (lf 3309863) (lf 3309863))) (node (node (lf 1417261) (lf 1135024762163740739) (lf 9002983986652628320312) (lf 1417261)) (node (lf 1663051) (lf 9298239972726016966702) (lf 1663051) (lf 1663051)) (node (lf 110016382146554406048989228) (lf 137999850012710) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3539287) (lf 828740400520232974) (lf 3539287) (lf 3539287)))))))
set_option maxRecDepth 524288 in
private def p40158 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xecc1e2939f1df14d9e2018500889f45043e683b3229a1b6c8a89367271a3be2225c44b09e2113a9d1d14b078a0edc77c93a1a2664e7e01d807ca73b20ac3ea83a4a73702c43a9c83f0ea54dfe104858708364dea9b3d1270f9a45341dd913326a64d9a9bad367224d4dae0b6811ca6cf04cc81b47ad90a21eb417c483b90761af29a6c3b300f91f368a693670f9a01bc032908b1df24d349b2c6e126c94d360328ef900de4dd23e6d367009645348a0937f26d60184031908b220a16e437086d70dba452c8a99151090e4d3434482bf0f992e5e37e8b96a72b4bdc899536ba29a4d9c77c939526d54e6619c82aea72f14d42ab53959df201b484593650dc24dfe9ca806326fd4e5677c912726ea01b40e79104a72716442f4867b0c494e462ac83a0a6db1b8436e914b22a24e4c03e529d83264a72998d33101614d9e9b68ef9229a4d9c37086dd229645449c9807d07de4e429c9c03b272311bc8995367a24e4e442ed92cb26ce44129c8d127271e452c03e8037026e40da9c7c6db22a24e3603e803b006e44cc23a9036a7170ccc10f5389806e01f21cbc37f072d4e1e05893858eae1f4a9c1c4f709e2129a9c0c0d11fed4dfe882912726cf072488a47c98f92210402e9366a6f30dfc02093788f9b1f5c3e686bc893f127c08f537d880611329bdc5e70bfd4cbe2df838107ca4cba9bcc42f07294dde29d8500a5930e042de83e525914dd69ac9126a6e716cc1d053718d7e15f29b7c05326994db68a6935126d744140e59114a6d30f842f148179082205c2af47cd901220e23a0c7410f994d9e3e8930aa6cb04bc8a553538b2a4d4a9b1c01b01494d862f48624a6a70dfc9a9535ba6b604e48a5535f8ec61dba9aec15f01fd4d6e9ad86e1224d4d6e2df838107ca0ec424e9359825a422a9a9c04526a54d5e4239355901a15429a9c3eb072d4d462e092caa69f057401e92eaa69b0de42da848507454bd697a85d4902b002400c8814a69705749a4c009002a03e29a3d29f0fa14d063eb93410ba94d1627884308f9f1f3c3e353438ae619429a0c80910414bd61d092f110350e7e1bc839e895f0e041f192f4895b12b427784aea67f0dfc40a533d8b6a122c1d1533b80c201f299cc5c900ca0ec299bc039266b019403e5333815a4cc63bd8757906a1d5a997c49d07614cb6006800902354cae004811c85631b1408f42ad85620bf415653298a760e9c253529d80e24a72418c55f0d72205c4208830a64f150431e8714a54f0d8c95353258246307c1968b5882470c8c18e831f16c9047e0918015023d18ae0c8803f0349189e20184488ac718ac2b186268f1720b43c5532383de091a990c5e90ca14c7e06d811ca63b15842b186508f9f20fc3e783a0a637036c07e53198bd218a2349d28706321a4c13d5317a3a2474c32a91ce837f172c0df531586b64aa2989c37f0a320e62988c2c5261f21543d2c83d0f494c360ca81f700494c2e2dc83a186f20e82984c04501f14c1e0c985c70af94c161808500a60714d422453018b8e018c0dd52ffa5e21f9297ec3d9077e343a97dc1f504a14be642487ef907a1fba97bc37f07da4bd601d8396a5e701141cb438b86ee0e2a1cec37907394bc641f87cea5df13b427f8432a5db0ddc2c283cb07154bae06d80f88e3715141b2871aa5d3051c1a8810d02cd4b9e2f08684a5cb0d7c37a86bf0e311c2637a835f0a6e1c642e183370a361c242f48100884f14dc97144218842134c21352e38dea0d7c38d52e189224b7e3a38770a5bb2cfc38f8b3aa5b74b6c6528ca10e3e328a96dd2db19d21c8c67352db8e4e1cb467552d98a3e1c2296bc4090df21504321871b060e17ca080c6f30e0e1c2434585990af903ee07d800d02014b560c880390b420a7c0d5473b808a0e4a39cc0070e761ce2969c6f50d7e1c6427786968ebb20f43ae52d186c61c72967c59507214b362cb85e2a597064c0de52c989360ec2963c1930b8206ea962c04501f94af60a492bca587036c090471d8dea1c726bac37f0322011c012482f8b3610b41c847418e8220ba6b9cd751ae61402960c5a3008e0e5295fc8090f991de606e83188e8b1d143bc4085829e021295ec5010606058295dc5192557100c219476da5561db295cc6f50e354ade37a81bf0b8e172c38e52b58b9606f2959c193037d4ac606d811aa55f1cac5eb52ad8196095a955c85110154aa60fa8256a54f1bd42a0864f0e354a960c985cd037d20963e58751906a1d423cfc83510491d2e3a5879e90b720d442d52a3867a4a863798708a53f21043e4529d8b9a06f294dc825106a1f2a94cc80b0fef21443fb47fd8ec620323c4c8470f111fee40887fc8e8f1d1c3fd52978a3e10e294ac33325094a4e3cd883d0ec91c5e37a8716a5231f24420881ca51f17a4311528d8f3620f4424528b83ea094a944c74910954a1e0ca819706314a160fa8224a4e30d1c93852838f761d8e4238762a5030ce410f4799908e1e6293fc383070a140293ec465092149ee1489276a4f30c8c1908aa4a4ef07d419c8318a4eb051428b8156a4e70d241a38bbea4e309c416248158b3e0e5a3e1c74b0f851cde39b88150abd1e4e41687928f1f21443c7526f81b60092422c847108949b63dc926b90a21db2934c8590eeb20443ba484f90a2213a3a4c7490ed1499e0a3852b0696059a932c409088d) (q (ReplayFast.packedGroup 6 0x420a892d125076a448a9f3d117077a444a9f2c83d225643fc0e6910ea7c742241da9086800f1d5c00353e1a11e0f2c8435347806216b4998934707451f3e01893310b5a1f3a9efcf81211e422484385ad00b200c43e79330a76b1fa43e54835906a019440493b5226a0f2c8aa53dd8b364e329edc06510114f667c983bd1f294f4e9e993c7077a445c0e49106a7af15140ba53d58a6e155a9e9d125077a44a29e8d08d077a42226eccdd71bb214029e7d08f077e4222114c2291fda4c2c2dc87d30fb21fa43c0845f04c606d29e6c0591f1644049db8081015e4f2e3aa8757253e1f4c9c8d39107154f262c8867b0bc54f1e88191250392444a9e2cff5076a3fca9e1c7350f8d4f06030933b001a04829dfc05926161f4c3ab80af016a02041198f8ca77b451488181cd22254eee7fd8fed039a3fba9dcc06102414ede7c58417220121464289145079644c27c8cf9707963e429dac3d5079244da9d9c40d08bd4ec69ca930aa75f17141d853ada2560efc89253ab9ff60efc7fa53a9a2260efc88c53a79ff60f2c7f953a5a2120f2c88053a18b5a19dc1d09395a5fe11829bfcff907aa3fea99ec6770cca457a998c41725d94ade376868b0dd549c616b8c0c90a30efc1da9136908f00bc39c48418daa1b6c34b857c907f13bc27b8448903320648a183bf22a920f641e91190392442241ec1d103c643f241bc5c7256520d641a9143076a44d241ac3c9077a44c2403c4e5100d20b699881b4905714d4313481987aa0ef48a248118b9a0ec2404c5bf0761201e2748448889f01b4227480583264ada3f9c65926fd1c261bc933c884f1c242134157828a055a0b2c14702c905a60a381688dff1bbc37f419f831a067a0acc14502b1056e0a2815a82a705140a94155828a05523e2c2cf24e105ae0a3816a82cf051c0b341b5831e06d21d1c37907451c463788710874b0de41d247ab8f8a1eaa3bbc7c50eed1dae3e2876a8f6f20443f9475f90221d7a3a1c7b70e851cfe404873e8faf20243eb47e3905a1f8a3c1c82d0f051e6e41e879a8f67211c3d9473d908e1cf23efc8470fbd1ed642887b48f4321443d04803905620da3f4c8350fd11d3e420874e8e6b20fc39a455f9032157a271c80709c5200640284e28f6b200427147b39006138a17cc7b505f11ec63d882f88f5f1ecc17c473d8f5e0be2003c73d000d1cd639a80068e7f1cfc00347438e86001a9c0c5730c454dce02c9372a6730e0499c536f878a4dba980c19326014c9e37a9326a617017498552d98de64b6239dc37f0e7520be1bf882ea59f0dfc967537980da4b2a960c5c1259903960a680e48d2f1bdc34b41fd832a07f238ac6f50e291c6637a87188373064c0dc4161829205820d6c191035906ae0c881aa834f06440d341a9832206a20dbc193036d0e4e1bf839287330dfc1cc45f38df217ca383c6f30e0d1c1637987048e071bcc38143b187020ec213dc19704f511b61c2846c834b06440d24175829605d2385c6f30e150e561bf839487230dfc1c8515380da4ad28a8c541206d453e2e49150a29701b49a8471b8dea1c6a8a0c07125493be61bf92c08453016402e8fec837b3be41149141037a01649c041bb804a15bc0dd444f8326047c06081b684534a7422740b7816e0092111c22305fe08a288ac4e9089944163948c46889f113c882508b8caa17527fbc3e70702126c99c48398bd21882227d395089d06f688a844f039a06f23b4c59b26f106f622791411df2441403181bd07660ee49d0455b8ed20be440887b4837b44147fb87d71012208441c908b1df2113c8a0939d22a6452c24285ad1df2018c0c9844f0ab606f48a7508b9fee1f5c4048821089e45042d6908aa747018c9c7c193037b171c0de508ba71e1754227867522293fde77c939d22a6018c0c9844f228216b41bc83a3267a120c84581bd036e171c7fb914ea73b018c95a47818f6e1e029cac1cd22294e3e77c844f0afe16149ca538d880610da9bac03b07da4cea35cc5e924c9156e32d870f0baa156c35c4ff78456047c0b180c11fee4dcc3e9875701694b4629e92d0a6db170c2f4857ca6cb13dc2584ef99df244529adc11f02c602d29abc1930b9606e2979c403088d4ad60c992b48fdb211c3f6514da5060dba0dfc06d032606fa899c5ad07413be677c81e5089d449e9ab87eca06f193c96847cd8a324d9a227c7cd0766449c2279037211601bc8a6913326da3be2899d14d224e1b848a587cd0766113c1c083d125e644ca81bd127229a1b848a5844f0f9a0ecc095903726b63be40329388a6b7449c9b2914ca6b318f434052f38b2a4bca997c06f265d4bce9798135206d11062208500a2a30e0403784a50761449e8a89127206e00dc22787cd07664cd48a85127a6b2452c09b9126a6b3113c8a687cd07664544032938ea2a3449c2278ef922a23be4893914d26b6113a8a8c06f26b1113e8a6914106f2113c02593751df20184031908b220a16e49c691270dc21b5c36e914b22a6454424382bf27394e369ba8ef927464e348a553a3889e4dd477c8063220a018484582b7228216e40258379229a1b5436d915322a2122c9cec6890d7a4e7441b5375a2821f348a683c50776452c89986e126a64dd29c6c44f00c204c484548239082208a227d1410f9a0ecc8a6844f0dc24e8a227d141089e1f348a583b72266) (ReplayFast.packedGroup 6 0x4c2c3e987d90eae1e0441683f1108e08cc05a81b526b63dac086908c9ed73fc402c80af07664c2c3ec87810b72211c11981b50fa61d5c05a810d1fe2016405783b32616211c11987d30eae4d6c41683ef27d2421c23786dd2121211e7f880af0766211c841882d07de4444069930b0fa2063c02c8379277e3e340408031020a1ce2416c0af07663fc498587d90f021f4c3ab85b900b220b411980b5036a4d6c086908e905b02bc1d98ff1037a4c2c88c92f1103616e47b5911707da20b48884f6b815e3fc40de9119073612cc1f9803b07664c2c978881b0b72157488d859b0a9e3dac2068398908f4c2c3e8818f00b20de403080d3277e3e340b18081263e047481780d7108d3fc605783b3037a3fc487e910307d20f8c88480d3220219dc9db8f8b08be4ed40f44ff38b0e02040188209104b0234412838a9fe306f40578ff1277a0fbc8989113076644943a9c23300ae1d4a7f8c3b307d20f8c0698ff1039a08cc02b91371f2e1d4e0408031082e02c43aa87530e9e1f94046826908bd3fc688c91111f1a16bc88c81e9253e20744164fe58a8e062a7edc163023d3e4620a92ec9f034ed422f4f6ba6164bfc22e49c18a32155a41ec403086120d6336845e905b16147f848198a361c0a3e7c59b0c411e1640393968abb160433485d484531ed43b0410982ba03ea057c1bd278220640578063102204247f28ff500fa00ec01a80371fe63dac7ed82291ff61e1436d84751ff908a602d87ce821306f49e08819015e018c408810900fa009c01d80350b824acc1158229006e15743c286db0dc20ab44168835206211d48974835837a0b7c33c844b0c82309a416cf9122451e164e087850dba20b481c847522b120b6095846f207d1e164169031025644a22aed111205e20f436d8475223d08a684490871f0201640408417279602c2084c0af00c6204440c93c1037a042402a807d004e00ec01a8037045215743c28835273a40cc81a8f97226e458420b8709207719e497f845ea06b16b433b83a125e2206c36f85d50b06161489e5033938240cc8aa812b207540ce2d6867707421f443e9929f0fd211840f484c11f292706819812b226920d68958f8f0f9e448a3c2c1e3025240ea2aed11922221f3c7c6422980aa45148988f93206a0ddc0f48417010203643e387cb0ea61cd43a889c1011a043c056825b222507a601893308213018c408807d007600d49ef40af815e3fbc41a93db1fea3fb49e08fe5103206f498587d30fd2034c7b581090452117c089826d163e05f46424109881a105c8af8ff2815f20d42e88819278201cc0de933906f2016499e908121fa034c7c58081227607a43c2875f268e02bc3aa87570fa60e841cf855d090e042439c802f02854d1e040805906f2041408789c1073e1f443e987390eae1fa401880b12202098c9d9915ea2773e2c0408059037a0de40988129220e44ec816533da67201640de83792782206441a93db031e16e498587d10fa61f643f48781267a034c9df810d020a112c0da85bb046602a47c68739006244442ca915f0bc61034329845ea67b4c2c3e9875700b2420c11980b10102034c7c05339906a4f6c881911304664f048448055037a20649c280d322863e4c040937f01621d4c3f2854f08b944ee9a99101276e00c433c93cd08be041408787e713821ce2892c0d31f252c7e8928b1f021a316a892c113021e2c0241ad3bb10324f040de883501a6423c02a93bd224a44247c590fd0b5a020433b83a10fa61d5c3f480af0162117c087825b081a4edc20c8cb7170e00ec8858611072944961bc8055031e44ec98593bf0fa21f64978810d020a043c3c0881b036a08cc05491191f1a1ce49a3802722224cfc88f85831fe319cc2ea483590324f040de8065275e01f4013803b006a00dc84786831fe24cf441a4ff180aa446487e91111f1a40bc0c7837701024cc406c93c2907b445c095902e906b32dc0898c5e905b04a40989038903320b440c81bd106a1b8441681bd10324f047f2883527b64f149a98fdb02523fc241ad3ab27d64e9a416c819278206f44168063102220d403e938900764f8c3709125107a0ed47c8c129206520f60949034906b20b40318811037a4e7c428482d903220d437081bd103220b441a93c126724e141da883d1f2243fa41ec1bd103220b441a93c101a64ce49c283b5107a44940e49110907b0de49a993a5107a443a9d2c18f00aa08cc0e48f8f2062020406c802f000f001c05853858dc24f1a9bfc40d082e457c8985339a102420c0e486e12109457e01d915b8b2a0e5289fc64108953e468809353025240b241ec129205d20d64168819278206f49e780551f2244ec41e93ad01a620d49d493bd010208cc0e680b10eae1f4c1d2848b0db2458289dc5af0b7245127c8d103077e442241acf97077e3e4a416d3c1037a019499c8809275e0ec42d3883500aa01f401d8035274a3e44040913b047e20b48b083cb227d44ee8af83cb227520d69cf93e0903306f441a881926fe3fe49ed83bd1fe920d641a803b2293018c03e4819837a4f049e993ed10324f4402a80d327ce4f6404086d722920ef4883915b0b7208cc24580b1270a0e928a4c6d700aa440c11993ef229220b615f882ca7df16dc36b9148a7a706f49e993ed906a4fae01d9334a7d3421484081c92105423e840908f039a))) (q (ReplayFast.packedGroup 6 0x4d94228543d8a5214ac58d543ba42a3d3c1dd922ca8730ed41e68f26a5f3143c34e86ff25f250caa1bc465091d50d61a18706a867119425c847aa7e7148c9f95423863e0974a11515d9dfe45740e9910aa8631fbc240542f8b4206b2207c4df081e11e212cc6c50a7a1c6212ac259060e0952a16c0c50c82095aa15c6c5264d50a63629150a84f01ac1d8542584b6508e0f78212a843184c218541f8c7e506aa0ec53728370d8c95c54198d3a0a32a0bc3af0c4d505619b92a082d714c41ac86b502d5504e03481b6a82307bc0d88242a81f4a74225540d8b3a06a2a05c32b269a1a743b5884d27e94d0e2b69342a8130804144540780da4ac2934d30f0e2105ae08a871124d205aaa02c6a90551500e2a092e2a80301b40db53ff8b3a069a9fec1b10d6a428a9fdc73d0f460b023cac7750f294fe62d0859d0e15138614687970f3a1eb43db84e108f54fde0f7825f04254fd62fe85130dfd4fce1a192a085170bd4100828aa7e31904062844ca7df039c23c53ed8d521c1a9b0c59926c14fa626b847aa7cf102c05d80848abf1cfc2af53e38c2218142be53e18bd2166431053cb86824f2a9edc09327b54f7e0fa80c50c9e0d8c12b53db811e00929ecc43327a7166c1cb53d186824f3e28d8706a79b1e943b853cb8a364eb29e3c1b92282192422553c58b8e06e29e1c06904ad4efe0e29170a77b1fd43a5828ea7771dac3fa53b7875a15f29d9c1b1058549862b29260a7631e4c3d353ad8c2a4a829d5c617013608929d4c06f25611ebe13881b10f5e4e9e3c98242a74b17d4112539f81d6055a946d28d05194e1e1838220a70b1364211537f8bfa2b029b4c7ef08ed4d7613f87aca6b709c43d6534d864a143404480f102b54d1e2e081b8a67f49bc09d533d8ff62162976c5a1034d49be3b1875aa4c315cc3105205808606928f1cad5011229028d3c597034d45960d381a50ac20024959507f8b2e404e01c81a89ed30fa49ed47538b2a4da23a6c06724dd1cd629b8718849f01a4127443b88763da43a691a70e6a07143a9804322c91d4e39a874d234e10ec7b481c5039e074c8b292052026498239ac43b1ed241fc3a9907f0e6a4bb493044998b4612623a6c43b1ed24bb493091e30e994ce60219012a3c710ec7b481e123c51a3e347827aa663150438c52f5807a4d72976c43b1ed207948f142a58086168415281aaa52301041c9525d87be0e5a92bc5a3008e0e62920c641256515fe0ff857f035148a613d85650355440e2f881fc8933011c1cb44978932125c28050fb808a4cfa220c43f0881404e2cb8ffd853a06aa7ecc58f07151d4e0999204880b10142f9473588761cd47b4474da40a452c3a690fa8e6b04d439a474d825e1cd6370925c8877034c92b91e308763ff4902873500760fb403e8063234e073437092608e6b478c7ec910321f648a41bb8031082e4a4406890130102015439a806500c649048d383b50ea51cd688190fb1fb2478c9c4807d20fe00e406c9165031a081439a874d01194a4621d91e307660f9c1f8924124c2016c33b8ff8a2073f6421d91e326ea48a488183b307e2495c9309263882e07a433b8f80a2c31fa422f5103a3c64cec01c910322c93ff68f18ffd0392469a7fed1e31ffa078c93048258fde2002243c5a1035510ee412843b253a469a21dc487087649828afc4e50955451601c807c890f2094032848722ca00e41f4807ca277026c21a510980724d32412d10924c2209424391650072478c8a481cd234d4426920925d22120ef492b5109a212495c24391650072165c412924101a601648f18fd901023fd493185bb0bc6194c7fd8397245144962cb81a8904b49044128079090e459401c91e307e64d442cb91a7035644940e49204a24b2094914848722ca497414e847120fd44260689012904b0ecc8f183ef24c2034480980d31fb2073404091a71fea4e8c9314487a3c6121c88190fa890f034c412819923c63f6411182052212495c9f5810324ba49042568487077a2e1a884d1e3104a0fbc0ec9260904b48a4019858f24ba478c06880d32026495c7ec83c9040a105c0408824a20707640e092612296469a848c487077a0e8a846c5a3035542261838224a10f168c0d4503f8072069221dc1cd23c510d621a84e9087540d62e680c5256520de955840309ca111a05bc0db016e4c7a127c24f106d1e062c2878103d140ce350857ca05b058c0c54ffd80c64d427fdc031082e3fe622f87e70fca4a7c97893909feb01649b98237270d3fc633b865d223902be7f880af2746112a7f8d29d015d02d627784f7089902ce05a800301653fb697f83a09ed713d427f8448908f15ac310482d8a8605d23c0d2910ba902be3c08fed015e3fbc4238ff907e220b2423c7811fda06f405788471fea3fbc1d986790a9e4ec2423cfef07d220b60e68ffa8f0302bc1d981bd1fe201643c090fd105a441c1f883ed221244042d686770b0a4bd2416c1bd0f0243f47f88059015e0ecc4239081090e0e7c3e887d30e9e1d5c3f4882d07de034c8808f8b276e0204018845f011a097c058482d815e0ecc7f881bd00b21e0487e88472102121c1cf87d30fd2442433b882c908f0ecc03080d31ed60fbc42391089ed73e2c8808031279a058c98f84712059211e02c85ad0cee0e843e987e9105b153c23047819fe2016405783b30b72) (q (ReplayFast.packedGroup 6 0x37b2024c0491c3a2e5c68088411c520f440078011004e164469e8e2525de105c6ad8e110cf617a42be86210d4211bc71c4e119c2238d42f08e251c5213d427685570a9e19846674e119c4a38a427a84ed0aae153c6574841972e34040248e1d001e004469e802709fe13d471283cd1c220f947108053108216ec22348418b220c3c27d8e611c6a17a44204e618cc23fea708cb971a02012470e80271c4a0f3469e841725de13d41848d5b27921b5471a92b91c7a364e3878cb29ab713fc27a85bb0b7e111a5cbc049172e38a41f88e1d0072373c01b8d8506020c4c10f8d3d0292389497784171ab6066c6c98e21076a03b454e4d9386020c3c99792c90dc236c471e8e19054e0aec6044d738ad618a25cbce1d006e11c46c248f98bd210cc3124049807601146808d85172e1b846b9402791f2009c0248e1d008e00ec6e78d01172e077c0ed8e2d0dc238625cbc0451b0a00ec6c98d008093009c69e8e3111f201241058b971b9d364e09a8e28972f010c6c280391a0210e60a58127265a36c2024c4ed09fe0e1c21c80271a7a38c420d88f906020c4c11280490072010c6808d85172e35ce0998e18972f2e5c6c2829f257e2d725cbcd8508ea38e2024c4ed09fe0e1c21c80271a7a38c420d88f906020c4c1128d5b0092364c6b982a10e162e5c71c4d939a02373c0ed8e189ae7052407d4d5b806e3e046c24d4b814e3daa697c4f50891009e01383010626089447c8d2f1cce352c68e8039006e369c6b984ed09fe10e46ab8e8f082e3e026a5c0271a9607947514d4b83964d447044d2f808e00ec6f081d71a39067e09a8e9c804f23e41808313044a3844013819f00f613b401d803709fe10e469782091a96106c5c28f811b3a0f246cc4d4b807608247308d4b09862e120cfc02711f238440cf8d2e90530204046419f9a2a08241808313044a13fc27a84ed086e344420c85570a9e2e4a013c3010626089447c819f1c2234bc104802709fe13b46ad84371a22106406a8d931052342473b8b85088634341df92cf1a3139de1f581d91a31364e10484190ce2161c6c983b31ced364e5c28443076a34326adcd2f09fe13b401d8439248220a401d80371b2608246a581d91ab6398a920c4ed09fe00ec21c80370072082420d8f811afa36643388b95038236042e392409f030524743c0ed14a1356e01c80370db605245288301061e0abc0788b5c9a5f33bc01d8039006e34d40ec8d531ab61b6c6978d4308e2353a6adcd2f1a8611d46ad4e779f020e2a708ce11033e07946a985bb03964b2c69c4e1189fe13b421b8e1104120c0418982251d0e39dc338868517293a1e20c8e7783ca3a2a739ce871ce60f5c73b4e8787820f1474352bf829203ac5284e11a57e01cca2f88f906020c4c112814d029e35d4021859703c24b1ca2a81cb1bea360423a8e10a58f072c6f852bf80e6067c12780d49fe7106c7f94ddba29636ac370812f1bb5209e41392bf0715375636e8696833f0c4c184819f018a095a414c829008e00ec67c48299a1200e46ea4745829a052c093811b1b55067ea2b819f0e8a20a2753c0451af920a667c945f03ca4acc2e08ddc8e8b067ca2b945f03ae076495985c11a31162669781271a65067ea2b819f1a6a07640e08d53258e34e20cfc4ed09fe23e401d843906020c4c11294571d4e35cc01d8659033e375420d8b4d172a08d4a2d8dca833f00ec0ec81c1033e106c73192c71be9067e0e08589006e19642f38027029229442ff8b9510521d14a2d819f01d63602753cde503b20704753545791f200e4a2b8d2103960794753ce0d258e3a9aa2bc4ed09fe053c0a68d75087223e401c802706020c4c112945719de072c69c92b30b8207946a954578cb20824a2b841b0b0e1fcc5a68b95104e08d495f838b28b633f41e68dfca8b74acca2cc5c10cfd515e68481cb1bea4acc2e081e51cc506ee0c981ba9ae735cca2b8d569ae708141048de09ac3358411b82331c19358627f84f509da13ec6b082351ae523e61808313044a13fc27694591c6234f4a2d84371b9e082c47c84191c49516e1808313044a516aa30c4f507021122a2dc14d029e5182a2cd45b06020c4c112945909fe13b421b94651a7207040e68d35224a354aa32c14d029e082447c8d4b083235d46fe9463838206f2a30c1a90322159c01248f9829a053c47c88fb0049352e6a58419082a350a6a5cd4b08363972a2fd45f0382075c67e545f9b96072c67c545da8ba07640e68dcaa8bb37740e08e04a8b70c04189822528b205340a78e0928b600940c881c11bc1516e1808313044a355c27f84ed06fe10e4733945d28b63782a2ec5670351516627f814d09da053c0c9802506fe159c21c94591aae51740d48de0a8bb0dfc733945b840a23ec20b8e8ea8b313b427f837f0872516427684ff06fe10e410388fb28b6350c20a8d4aa8b70dfca2d54598ace0dfca2c820911f6516e20d84191cb951660d48d34a8af081c69a5455853e069aa29c08902b1180e301860f0af951461a18523286a4a843509442a27f0e9c065913ea89f1e943de45ef8df217bc280544d832a064c128544b8a164e7aa24c11702320092a23c5290de2051428587b2a88b0dfc1c18430a8871834300857c8d4b1a94356857ca883149c2948c9ea87f17641d583f2842f027c0b04211842e0bac10853658a76) (ReplayFast.packedGroup 6 0x37b40f28e049a1b072c0e98e2c99e701942244cf185c60dd2677c0bf01a92e160f08df0953b005c00c85bb28ad16260148589017e33c22c4cd0100521624686807119fa2a740e68d18953b340401485891a1a01c4037831319de33d40048301153a2e1410f4cef99fa07246824b858dc24ce468a812b19e52a76892945e8b13029c2c44a6388261ed247fc7ad10151d462c885e28ab304ac6c0408d8cbe273a014c029011a13fc27a824f253a1122046c02906260c2481a8ff480a30e04223404981de4be2014c08d06020c4c2ac821f0052012401380511ac2517427f84f50b224e4c97784af08910146024875106120c4c12880510602156410f8029029223fc2b488e910d208140448dd7123e12bc97748ff805223fc0a6814f06fe00ec01248ff80920c4c1808559043e009c27f84f509da10cca2e939308991d462ac80491a72070469a47458c82094a2c4c4ff073634ba2acc02909fe053427a814f032200e4012838108920236068802880a30e6c01484ff09ea013e0688448805300a468892c9009213fc27a84470892072c1278dfc8053009c0248e5d25922a7427f8313029a0c0427a814f00521034027844708924e4c10f8d75049e014420b81cb1be901460e581d703c234e469a8d412672452c2c4404f805210340248e5d25922a7401384ff0626053418084f5029e33bc20b8d091aea087c0284029804e012472e92c9153a13fc0a684ed029e00a46778d0d009e33e46ba84331a123fd49c981ff0cf20ed4018845f1ff61f9c001874f0119127e06280d4809f00a496484ff09ea111c18083130332087c6778049040a009c72e92c9153a16440a6814f0cf616ec9c992ef06fe178c1c7804f004900a601380491cba4b2454e859106260534180814f00520f041e68e731cb235d410f849f1cfe17a433d8e9d0c45127e27f84f50c5a111a014c0491cba4b2454e814d029e00a46a380530396075c0f08d391a6a35046ba8b85257e350c3298ff8805301240eb8028809f19e44834029809e012472e92c9153a13fc189814d060213d427684fb029e00a410f8dd928be064c8a592b51b5612c46f4848b11fe2e443a280251d4e4bba014c0491cba4b2454e8029039607845318df88053012481d804f009239749648a9d03c200a42ac933900a6053c0a68d750396127c8a592b50ea236dc3848e6e893f05340a58d81024e04d46d78e01093e047470a84830b6a39823a8c0530ea12e1696086e107e91d4633c8ff88ab3014c0a7814d1aea00a472081cb1be22e143f385590f961d444148d67049e16cc7294559829e05346ba8e4102960e2c2ac8e611a7a120c6c5811d024e36ca5c2d29f272116ce332845e80a34e4c223404f809239749648a9d0b66014c028804f1bf2452c6dd45b38092081472e92c9153a072c0f085b31bf2375c531ce4522964ce46dd81271b2916ce024826904b607840e582051cba4b2454e8027029a053c22f87e525e20e842d385b314c60dfc6ba8dcb1bca4a946e94a63809208140ff8e5d25922a7401384ff09da10cc9c98a631bca394c99c8da894c70c4c0a48309024e03b45318aad0cf6094c8a58dc8953b13fc0a684ed029e052c6a98d191d1639e41e08e63153a08146ee81911aea10cc1fb89bf004a010c6d18127258d2a766a98d191d1639e473183c109fe05340a484ed029e075c6ee81911aea10cc1fb8a9d170a26fc01280430342368c0758c229cc705340a784171cc635d4a2ac1d71bb94b2694e92c8a54b064ca2b5035a54a40d412b4dbd824e36f2964d45519fa4b24024814d029e0724a2f8d051aea4ce43708d0919e611c468a54578b220c3c27d85e90afa1b7436b8696a8ab4b2402481cb03c2517c6f893390dc2360409a8e00972f2e5c2ab53518d421c1a964ce5d009234640e58e049c9b078472652c7a65a371a95fc029005a350a931c1d703c2374a920c6dd0e0d3a7618084ed172d397674e814d029e49046ba926307a60f6472e52639a220f2c68452418092079473b4e9d8092079474e45738ae618a27fac4ff09ea111a7c0c0811fe93a766778e9d1a1201249318d109d3b01240a6814f1aea39de0ec8cf89cc3014c1d14d3d829a052402180f891f317a49834439829a052407c4049809238b469e814b1cc223e471085ad0872340401d80391c3a373c1dc81c71bda38949ce81e9265a38f43e38db125e2016c24583a28873077c6e780430872361247cc0491c5a23e474e8d0091f339dc73080491c5a009c27f8313060213d418484ed007600e410f8dcf038e37b42e692b3018a50b447c844c9d3b074c94e8dec9d1f068410f4e779cc2012471680270b3616742cc8dcf1c3a38e40ef8d01006e11d46c24e6783ce077c70c8ffd1b9d39860248e2d029a053c73080250322064c6e781c71bd9398671280491c5a34f41bf8e1d0ce621060f487cb0fd2105c1e5845e809334f401384ff029a13b40a78049108200941bf83811c3a38847128433082e0ed44df8e671c520fc468080531cee19ec7308e349cef38a42ba8591060213b45cb86209ccf12cc71284f509da155c2a789e09c2338a41bf8e66972f1b6c3834841908238a40c88dcf032637b43708b969083210468081911b9e064c6f68049004e16440e18e191c22399e70e846f0dba38e2708c3ef072d2e5e0e18e18908306446e78193038a)))) (q (q (ReplayFast.packedGroup 6 0x4f1a97ad42325df1e2c3b3529b8a8218f495c4805a53617fa079c0f301ea0092034c1bf100a01a41594e1d89963872970c24f100a01b40ba52d383620b548b352d18e5a2822964c30d05fe0aa2063c0c700494b1e637810f160d4b0e13b8696a57f0aa415592a5808606a293dc901120a15f23afc75f0f8128265048a0d0af9498e2fc8b92a4bb09dc35192d2a123144c28b8aaaa1171b149685087881217ca81dc275004940d635586e49ff71d8493581689ff314840b04ff584a63a8c12b4fd9a5d228fa745c3491d153a9e08984909d4701a49654e9d8bc21a0a745c347178939fe13b83189cf30dfc1c083f2844f089c1574e7786324a1c0fc857c80a30e0c0284e4b8672392a739c1a3044539be936836e9ccf01041cc4e6380360482730c5410e2939769538bd29cb3018c0db4e5383ea0ce4228927b043d394617a82429c9b06841114e4b84420a4614883189c8b15141b2871c9c83192c2be440583f2101271ec1150a5e059a71ccde9035200e41fe4e35871a1692113c30d044d18ce31986390af938c61d383f29c5b14ec2264e218672068c0fa82209c3b0e9c25646358c6a18ec2be4e19876a3fea269c5351b5d103e269840e85170c941454dc9880637226d3c5271b4d34162d48d0480930ca40244e15864e4e7a708c05b21213836033936a9c130cac6ee4e058a6a4df2700c5351381365619e8d949acf0cbc6b34d5f8a82357a6fec519271937e60198fd88ea716fc3a94df5865a4fd26e7c04524b91c2602d8708852f150c6e740dd852e03726f6c59f1a1937a602390869bcb148ca1a481180e220426f0c35f25c64db438c4ddd8a2a514a6edc515229a514a6eccef90ed2087a6ebc50f01da0cbc0ab4dcf86c2032c0ba4dc9a7ba10ca6e3c10d24cd36ee31f871a9a9f35446a785009b6f4b840b34daf889a13a42ab4da98a5e043c0b34da7896a49f26d1c54506ca1c626cac6a90e0935c631e871a9acf145c0ac4d5f8c921b0c38a4d5b8a6e355e36287149a8301149e94d3d8c3e4b62699c6430af934861b1863f0e2d34663619370885b0d942a2871b0e3218dc9b842b386ca4f5a120c2f5068e0dbc1598240859310a42168500858f0b2417782c682bf00f40af936325e9037606e868e9a1b01141cc4d058b02422a680c595095d33e603092c299e7132c3754559a53e15625c2c0cf08912a76067802890630c2495c45e58c420284311458989ea0c2438c45598b0a0e2a228c027029f053c2c48d0d0ab216340148071029e16242ac858d0052343403484508ab3156471681df1b9d15660f2945488a3162427f84f50ab211422c4c14f19e616246808d190b1a39da2acc14f1a1a171c2ac93790bca07940eb8dc71bba16742c68029001206ac14e81271b4517960a78db11c5a077c6e7859d0b1a00a40048e67024e36122acc55903ce079470c45599c9a38b20a7c14f0b1a33cc2c488310ab2179436a8d7103c204b46d848318dae15662f2814f0b1a00a467985890ab238f40f081cb1cae385454e85c119f11796679814f0b1a1624014806d10622a74014806f09fe13d403384508ab333cc0a7858d0b1200a42ac8db11a6607840e58db31b5e2a7403880691b9217946dd8d5f1b820f147c045599ab6053c2c6802919e6162427a830909f617942558b8526722a7438c8cf91a821c3c06a806b0ab2072c15f8e21091631d267cc313061201a412b81b8970b16440a7858d005200240d5801919e616240c8831306120c3c27d883100d206e412b85e90afa1a8c34b483190622e146f648318396073c70c45e5829e163401480090b2206ac3708301061e1b6c69e82aa8b1b00fc6b3414f99e635d40a78d0119f2452c67981d51a0a33d427a830909da13ec37086d70956345469487190912163433d8d110aae34842a7870f19bd16366798d15091213d4276858d1a21053e6798d75029e373c6ed92628b1b155c33c854f19b5053e0ed81d71c3220c40a7831306124d5c9e192b4829f0c2427a8831257238d48a58db1031a17040c98591061e13ec71e814f0dba16c43878e21096238e434b837909161a242c685e4906317040c994570dc238422f2c831140e17942be414f870201c4370814f005238a4020803d1aad35d6a2f8ded1b9e07146804d719b6604bc7254439808a10e267ecd7119fa34626b8cd711c0a07146ee4d7183a6077c6e54cfd99fa071c67c4d678b3a08740d44d579b0a11c470e4d4b8256392a6a3c0f9055d33ce6798d1d81a600a2679c4ff09ea017c67945598ab238020cfc03701f1009e0cf802701a6355a0cfc19f1a39053e0a6814f032601c4012419f833e37840eb8e30833f009c6ab8d471c1238c40cf80cd039634720cfc0271aae053c01f84ff029a067c0c894610049067e0138d57033e352c0678d709aa7029c224419f80ca34740cf8d4789fe13d46a380691aa5351e0138d57007e064427f814d09ea053c01283810892009c0678d56804f021c6b38d711a8e382403480269a8f351c68e81cb1c61351e6b38d71010e351a6b3c4ff010e359c68e84f5014e112403280269acf029c27f808709ea067c0148d5380e211220cfce09039e354c0e28e511bc24ce46d386e1033d358629881689aa738240e98ea29a8f017c0134d438b920ec26a0ce350396383269cc7bb06dd34d63c587be9a5f0efc9d04d0d9a1a) (q (ReplayFast.packedGroup 6 0x3ac19381452aca0a2426a87b0ab634a4c70a55af84e2156aab2c32701d6559470a5419864e4e7c94994188d2b1a54234827aa6231c8c59e511589ca4452235c46b0d2d49a61a995290d6a044c98842cb86a649a4165544d86c2032ca2655a3864e568c67355298a5a54a211dc23b0e2156b62fa86990dfd56ae1d383faab530e2424055a7859e31e2ad2c6170d0934f61a08d3caa6354c4507555b81e2556aad1c0eb24e956863098702ab3f0d1c1a68c7aab3b043c09f559b8c323462accc727157d565e3938cd28c33147c30c55958a5e337aac9c5f5282956463d087ad058207b40d78250ab1f0cdc38346198c321a9c38150338a3e4b6438386070c3240caac6c5bf0af9562e28f8613271956263938c42ab0f2f4c5fe95858e4e2fe29fbd3f725de37723d8c79b0f6153aea758bc506a62ff2a87d50f0ec955b61678c7a849b55b46284083849a020aac1c7610eca1eb43cd9408ab0308043d6557f8f421eb40f682970196040c12881af05810be610082f8a91701cca45557d86960dbaabdc21f2af31674ab95577844200fcabac597035555ce01c81aa849303ac99f424584920bc412255718b2e088aab7c6990dcd55b63968c76aad7513c3e2541981e25062ab4c5171c29513ea27836ea73f0c9c288939e9c7b0d4471e552386c2548aab3c72318854236023908caacb1d943cd8288aac7045429782c5279a059aab0c79b0ee1557e16c82df18195576aae8c0d05b63142aaec2d105aa306aaadd29305195566621871f187d52c628b832f2962359aaabc2250442555601f8486aaa75214aa8d35f1c11553e18f820e9c831914720554d9e3619cc78f554b8556010c1545549aa021c12aa3c53106b2059a6b0c3591ac155163b587fe9bf30ecc6fc554385c20b6462855418c824df2693cd270dfa347aa9fc5fd199d54f62a280cb0c9f100c327844caa770d1c1b755398b2e164c1565481874e14eca405535819654d2a9bc113021a2ccaa9ac64104a9503ea078254aa6706bc08182c0aa63268c3918a14aa5f269c3918a18aa5b4f34160550d854e54340d4552b91aa2864a42897aaa531ad438855278c8e19342be55258ad6188aa91c0cb052e547c0368250aa430cc4a664e7f8dee39faa8fc257271e0942881c33d27d9020e0419102aa3b4a1ca8c551b8566129422555198a4605249f994d50bd21c6aa8bc51f25b2181ca6a40f58a420cec07a5515880618f4226551388d21402a88c7712a1f1d7409f53b7889a112c20493b693bb27744f08024a5c31a64970550d854e1684155550b80de0482a84cba50e462e9aa5dc52f097252eaa83c5130bee1bfa96ed2dd167954163ba82f8aa0718b434155018552167495f54ff8ee21d7409d54fd8c5a53ee42c8710a9f3130c1c4847729ef137c20e4213a5de084aa7ac53f02e953ce3b2875d027953c6039813ca9df150c9be54ed875a111aa75c34f06ae31eaa74c1dd22e152c63b594b0a9cf0d7c1ba54e586aa0d5c59f54e386be4a6aa70c1450ab5537e31b8716a9bb11946dbc52f1b6d532632194c8a9af03b454a526fa4de050aa68c51129ad4efea689119277e3c7aa68d4d103a6077c87e54db8f3e207aa6cc5110642535e0768156852b0c3414a8220a9ab1bcc6d1871b0a8a170ca3054d3836e459a9c3d38706e9392e37983391c960884276829f0e15534677881c71e05533e0769432a99b0d6c1ba549582060a5a0d0c33903425252a65c011004603e2a64c6490d491ab619c86ad0c361c12a63cabb0c5e2992a62c1e103ca072c8c054c383923c1aa5ad4b50ee153061979274a97f175c37554bd88ce1b0435192c2a10f4f8c843857ca97711946db54b987723d02a5bc4e702c152d63ae8140a96749aca4254b1909a1bfa790cf230dfa3c82683ce1b1a0e078c68d4e1b9a06386c0f38e2ea95f018408d54ad9c3637bc0e78d02a9570e9ca54c53b088d529e0d894a585b2459aa51d30f28f552860d88c76a93f03e41534d338a82357c69992b8a93b1c7c50c533f865e4cfc93a429385260c62a4dc7a10ec152663f69432a92f06c416c8f04a92b00d410f54938d621c42a48d3c526ae1c5aa47c06325951d663d08758a91b0e1c23c548b8966050aa3cc1f528f138863088e20a8f30d84a3c527d897249f2a44c10d0589521e31e8682a8fb4f14a3e54858a624ba2a09d357278a45040db941300da4d92051c0a3290714849c65481907e12a2a3fd357228206dc03684aca8fb4504a09844aa8f7044c35a82c680d315141b28068a8a7514c63c471d8c7a1c72a3cc641255951de19e9454a8eb0c8418f8a54a8e718546ca547185d60dbaa37c0a702c951b62f083faa8d71aa46f254698c2e088a216c71b0c6210b269acd352845519e30a93f2a8cb0e9c1fa5461a4fe0402970c199055101a603492e11c89517e8b39347236151763589326a8b71bd43798ceaa8af15049be54558c264b62a29c1b117f550d61d3844a88430e2421053f58a861904065937ca7bb065c81d53d7a54e28629e3c1f506c618fc6908ff50b964a2a9e1c41b23cd4e8618282a6a7231be40fc8318a6e30ce40d186ab05514db629d937c9ff3028c7fc536b8a824ae2161c26f0f5908ee17a823b058549de0a6827524ed1ba6327871a842f177c064c6ab0dd1031e06480c681eb03d410b53639ffe504c8b352f9a826) (ReplayFast.packedGroup 6 0x3929b0c26104ce2b1a98ad30f1e3a04cc82950ada15a3c740939052a61f46bc78a813520994b76293848c9cc7004c731527589ce1a5a7ecd39f1ca34d7c71e4ddd86aa051caef4db186ca545a41dcd5f0a8220ec30392d692eb0d341a58b3e907740ccacd87af85f61c623c8c0890bf64fda054c14501e2560c9cf400b81524a9c2a0835f0e3205f40058c3f176a098c9ab835f04b20ac460692c7036242520d2ce3d186d002e05492a706be52443c8854125c6190c0be87190d621bd4005833306ea0b3415882590dae4b1cb0a956304c642548578db10cce071c94390b12106167468c400b81524a9c2a092e30c8605f41af94910f221c6437a82590d62557c08f92c72c2a098c00583732149002e358955f2c2a047c963826306ea36c484a86d7001642bc0d281c721051e9e1aa8da88f231e440c18aba8f2302a49538bf90a824b8c0be8b3b06aa0d7c38c86b10c5a31dca5082d104e24ecc3d187a70f421d8c3c9819d17460cccb0f95a2833b096c0ce478d9bca4d849f9468f8b321892139c789041d02a60c180a904e62d840be8c3f188629dc6068af72b96557ca42876f0ec6121c5da835b018a07d412881af2c320ba4a684487a90a1dcc3c9862f04c606c4728961884e702a453b832b02fa30fc6218c0d15ee572c4a5894f290a1dbc3b987630f26377461781b3176a0314a07864d2ab2310419b9032836709a43179410833b07bc121410b8ec658aa054c17d0f2202a455f8b3f18f6572c168810b066606cc138810d033a0b020d9c1af03622ff41ad80c525f5067607583270f461e843b1961f24ea33aa085cba7033631ec13882d102fa2cfcae58abf064e57f43c6835b018a03ac08682892aca1e5c26a95908153042c0548a8704e20b440be8a3f0a62572c3c8810d033a0d6c06281f504a2570c7ec419d950e09c41688a65298e57cc131930f156603ec07794132081042e05486f10f222954192819b150e09c4168817d147e572cafe878d06b6031408695910f2e03bc14440a9a5ba0ccc3c8817d2abe1ebc37995930152042c1ad80c503ea0c64a8f8251002a4a7434788070e0d042eaaf95b10c5e098c0d880eb01f657d2054d2dd02fa1e44aaf87af1a7a0ccc4bd8b0718ce588428a876124d6358405380a906b607d498a848704a2088494e861b11f2201c9a840a982fa2c1cae592dd0f22557c3d78d3d2c421d849358da90a62059c082810b1ac2213c633851501d625e44ba83270de257f45e2862f04c602a438880fb20ae41341b893c5090e410481781b3047206743d6874304e620eaad8d62315c94b763c8817d2abe4b7419b95eb01f603bcad995b116dd56ce0cd8269205d4b76aaf87afa5ba1ebaad8d62315a54b76b1192dc8f5f1c7c63c478d8f1a098c1348b4e8f2305f4b17478da9d6557c3c68abf174e2ff463d819b03de09c4ad9478d8f1a28fc5438a550f2229923c6d5fd0f5e1e34b188ae48f1b0c9c37895fd0c5e579c3c6962316dd1e36193819b03de56c42fa820f0f1a1d249cf55e795a6579c58347afac4a1ebcb18d62317891ebe3d7871f17491ebe31783270de21c7c0f787af18f158be6748abb167631dcb16c2d12c4558ae19594d0ac5337a49ff862b0869564e276959308a1121e19b86f30332121c01f95b12aca002410c826f00520c62b13c3ad096156c619b80eb064e1c14a0a86990a0656c414756258e3e2cf2b11c27101d65584b0c81c52bd15586138832701d65214ab08288ac330d640869618ac3f1d843cb961eac432a1c63385151c29587e19380eb1c2a0a34281961d8d321c1ab0dd26b25d15866a969484abbf49ac3d087ad02ca08e416047918c5e14c40a3827106a61bc412f95c903de214c3b787910e22577c121561784e25722349c19b1835002e005800d03fa1a4aa30c14928c158565da8ae5178a57fc5f852c7aa6e4b1aa30c52328c157361a895cca51f1644947561386be4cc2a50d4a117f1569ead38c40aa3b0d940a486f506865472b08c3652c1f0964090560d8cce3d42b05c3472ad5121e24381ab0b3a1c12b04c53d2571581e30d96058d4e1c12ab1c8d5129e24a44bd89f506aa558ab01c2fb0e0d545e0a586f5250e545aab1c2712ac5580625c8c36abff09c4a94c3512ac54c3e1a986b52a524c3c9d955fd828a051c51f4ff9867e3fe2ae1c771035e570aafdc1c71e9d57e61a99528abef034c9df55f5a0ae4f1482055f394ca06c454355f18d32556aaf7cde5157557b60cd8ba2abd74bb49ff8704abd30d4c298810d29ff53fc0b355e783de1ebaaf2c2712ab5578e18e828caaff0d84abf55e18086087aaefc2bf02cd571e2658e30a51b4a34ae355d38d82574aaeec4670a01576e3608467094d576634c86e2abaf1b0436393e2abab03bc14655d38d8e180aae8c22d0581573e0779432ab9b1dc43d29488ab970d441ac8c7aab9307bc192873ca91309c41699488ab8f0ca437f55c585a60a32a4cc0ef29321dba04ec09d02c109fe3c4873d04fe083aa9fd26319a22e942fd8ce6a4c754fc2fb9262aa7f54fc5d155c38f4a0b029a8c34126a157061678e6eab7f0d0418c556b859e55aaadec2390f5909361268c78ab77087c2f495b98b3a1882aadc3272ab64e7aa6ac3650dea052c94394d5254156de16982c4a9ab1824a6a55b5864e05143cb879d0f5a1d2426a8e14ab67))) (q (ReplayFast.packedGroup 6 0x16442ca86d50bbe165c2ee8caf24063df4644872323064d1625c9262a3ff1b3c36b85950daa4d148ff569d8f765a36133836eabdb044c3e253458daa1b3c36b85910bbe165c2ee8595195e480c7be92630dfa47b41e491f8a3df47bc37e91eca4c75a848fe51ffa3fe47bc1e491faa4074fcc6ca96070e0a1864381851b240632846498c1d16fe32241c4819b097e44d2901d2031546309c5c58cb105b603c40cd80892062057c7c75203a4060b6c16a8c0ea407498c9a284bf24054d16897846f2245498e8f4912924c6066c1c48b94a4c70e246185203abda30fa8d2c38918d13df665785950b2217742ef86d70daa329c661807705c2130c79591e923fa3df49018cd49efb10548fa4caf8b2a16442ee85970bbe1b5c36786d5195e5a349c38f7d19862e34134969f185245660cd82df221d3df69c3968d1efa130c8ac969f2c7209a45b2807705be3caa8acc189270e5a34901969f22b211648e6866f248945665d28c4119a2066c885c45503793df6b46818919ce12fc7be80771e563bec0ea8f1c9efb5a340c48ce7097e5a349c38ba92d3e060c0699203188a2b0407d8cd501de02247be4caf8b2e1b5c36786d5221632bc26196a122b20754b52519fa2b2070c8cf4caf8daa1b3c36b85df0b2e17742c88595195e442c8d29387171617f49018cb0a27b1bf479e913d03b647ba8d2d6a3270e4d140c49263097e46929a2d6a3268a13042618cbca34b32c42fe8b8aa30733143628cb69e031bf4780510b995e16542c885dd0b2e177c36b86cf0daa442a8b1c4ef0aad44b68d29162a2175a748df818901a6442c16f969f230644b2b4fc3312c8e0dd28c1cc31184e114c2629244a25b0b7c61f510ba3fa47b48fc8fbb0a9e105c6674effa2163bfc79781c31e21442e89681db039e442a896d12d038a460ab4ed203237f46fcb4e91b303ae44b2b4ec1e103b6446a8dfceff1e5e3c860ea8f20995f16542c885970dae5a7465791bf2d3e5a54901c0d3086946fe657969d0b2a16442cb85df0daa17e4b4c9345098613045c44caf8b2217742cb86d7195e0624395938724c5469690181c3234946368f681c3231932be36b85970bbe16442ca969d2d3e5a540c480d30e5632bc33c81bd03aa47e2657d1d11f6646fc20b83c9195d5a7eb4f813922595a7e0ed81c52306454c09790c2ad2b3bfc79781c31e22454cb4a569d8d9e1b54b4e969ead475a84b519158ad4b1bf48ec56a383b65a4a8acc6fd22b15a8637e91fea33f1bf48cf569f8b22165c36b86d522ae47f40ea91d6ad3b1bf43369248ad37455c0ed91fca70f0ccc9c356998136088ab4bd2210dfa487ab4ac1311dd55a4e7ac86fd1eb95a460aa968f8ffa1542753c4650aa2202c3fb8ea6a68b14649a28556ad1b0cdc38251278a0a149c8939432ad1753049af8166ad133854b43d35f1b515a1619b9454ad070d8c38b5681864e055a716ce2d089554661a195189a5f0164697563f864258fab03c3412c0d42462849090a8970c9ca25446b84f211aab3fc31308a217d41808224816f019c05b4ddb8656376ab3ec353177959ee0ec81c1233157ceaf995f4acf31274b2a5677ac36202ab38d671014959d61a68349068e2f2ab39cf3707963d5a87dc2a921f60a9ab38c01b01f159be1958158ac7f0cacb1f401380260024052566d9c122da2b35cf1b038a45b2b34c5952c79530ea61917903963c92a61c1e12985599e78b9169039e46a2b32c5290a56149c59c5663ac9e0e5ab30c4f30891597e2cf8398acbb0d2c6d4565b9022112ab2cc4f309fa1132b2bc53b0951595603783b09ccf17342be4e2d9c5a0ec2217c42f1ccd594e0ef81c52331594679283b91e4d421e8f583bb23e5169635585a4808f011c1c945a5834616920fcc57d03f2421ab27c561076159361958156ac970cf43855649897e3232b23c30505f60aa2b22c0df01f1590e0e081d71e1558ee0c8963a9c37148c3854291a77e0a447178d0303a637ba683cd071c35590627984fd088d58fe1978b80ab070f4c90940a18142011c21a4d079a0e07840f28e4ea9db14eca7654c5a98a560ab1ec041072d58ee0ca8220ac7346bc78e81db222d58de2ce8628ac6b126421a53dd808210da072c33b01e64f740724fcd840e08147e656339df20e4439d859f055958c6ac9867eac5f3c6c0e7916cac4b164c2cb82a8ac43040c25452018b2a0e5a113d0bf24020afc8bf4047808e089ab0fc35517950a5619c8294ac2b0cac1338dda9d733ae47a8841b1e69528627294a0abeb445c8b781c51e395316a6295f5039a078c78255f5a98a3c3c0e48f2caa1b03e4a8645738aca15caaf9d5f31e1a070477d55f383ae072c88355e78a4210c20dfc1bf094d577e5658e09146d570e04a8024ab6715a42bb8628ab6316748094d738ac235caad1c5090a16141c5574e77867239da9e1d3c323f1566e9159243078e3d32ac9c59b0721399e2cd8e66a8230c1417d82aea6c34d84a08559186420c7c1918a5885331db40b3429185320a42113c339008201141135583ab06459c8b881e71e05560eac18f1f03a23c52ac1c1d3039e46c2ab1c3b10ada11b2aafc3f30b3618a2aacc5090a0e3252a8bc33b029240ee943903b0631028e30b80a2a98f06c48be54a189d2111aa08cadd04b62b2a9fbc4c517c54ece7d7820b222d03960b0802509ce) (q (ReplayFast.packedGroup 6 0x17c218839b22121be427e86f709e61bd40c891fb0f02165c2dd857d002244943e48d2d1acb19446a9c0c5089134b618a8303044a34b420a8e5e9a5b38cc6dc824f1c16072c0668d1e8f931be4379867b0c411e0602f8781082a105c3e48ea50b1a35523e4d1fb00be1e0420b8d648f0347ec218839b22121bcc3c08e430f923a946b48e2f049e19c47038cd5196207241fb8e4f25aa44ba3e4c4310f02390c8fd805f073644246b4824f1aa607a43e387cb25e21fa4985845f0cd2382a3c0d1fb0f021a142c68d550f92354c6964d65873613f427984491aa7093c69d8d531bde07940668cfe9aa7074c0e680cd1a0534ee69f81cd1a751f261cd84fd09e6354a3c0c65323f6017c1cd910909fa13cc6b292990f023a9470385870f92442a3c0c05f22121e026b2c05f0ca635948fd91090b3a1e047178da51ade093c7034da580be072c0e48d1b1c9e4b547fe8eab08ea36923c0c5ad0f01359602c8e189ac735bc6b281cd1ac539b627e84f32531397e2f089be9c871be437995b880bf10c41cd86f90de6017c73285971c8647fc7344e43a3f636e42fa805f1cca165c37c83150dee0c0c0c885bb0afa00440d48225049e37dc70f81cb019a342a6dcc39b1ad313f4b30405f9cbe44242d6805f1ad24b243eb88211c3e44240f181e50cee390c68592d51cda175202fc5ad1cbe442470f81e303ca073433b8e431a1637dc02f92d5256a39b473885d510364bc41ce87090906113c6dc52c980b244ca94cc24f0891498e2dd9640a47f1b6c36e8e89026e3922901d3072c81442e018910aa3ff188433d9640a3fb034c6ac51fb873659028f7c5e11cf1472e14f86aea3834a642a8519da6821c22897c6fd1d553ff60218ffca2130ecc884919d1df244bc8e083c10776397a8e0cd13076a342a897d1090766467477c912f1a1e396c1e68e74a33b0ecc24c843189fa13ac219858d0861463697e8d13078e39d2884d10900be13cc89784fd089144be1d9912f266e4632897d12f22c24674732919fa2c206442d18e671c0e072c717519da25e0f640e98e5f0322168c7338dfe8bff179c32a85fea31b44bc1d984991a1545ae67f81cd1a0544be89783cb07a60ecc99b8d12a25f45848978d1b07664cda8b0c1910b2e44b281ec6f70dea172481e4f91805a3e42733c6f90dee0e04733513da2c2207a89cc6771a2544be1e68e8ca25b1be437b83812b19442e20d838aa07b126c3664f998e46318a7cac0d12cb1013e27e84f3009d3c8e37c86f703220dfc2d1857c9cdb16142c18e6c9e43081c7ca4f0185c6533267cc34b063a09c41b78ddd0f7132be076950f29a1209e19e851b27d91fce1af8718897f043497482d32a210b5614f9554849b106c01888270fe5057e09690e680c7057c2ca85910b2e1b5c36786d500c612fc126913d05aa0f44b4a8f211e010b56b51969b2d25093625f80630b22165c36785bd0daa0934a47919f22ae070c8ce424d80c609342ca85910b2e1b5c36785bd05aa32bc89c948f231932be37e866f23810b56031824d0e5a1c7c39582d502be1b3c1db8cf90bee1bf433791cb195e177436a8f690d8a4b6c7008c9699f3057c1db85910b2e1b5c367846f247e4a7489644bf8d9e1b5c2c8859500c61b54931815f23de0f248fc86fd23f5018e25f82d502be093465785910b2e1b5c0318f2304d22e04111809b192a115433791f880c712fc16a815f049a32bc2c8859700c609a40ea8b810446026c8858c9480c7165c2ca815f0daa1644657824d05aa12fc7cc903d19f2018c60f82d118a933e62ca86cf19f140f60ed83d12221018e36b86cf0b2e591c96482ad097e0b540af8caf0b2a177c01b807d00be0194031825117ae31540d8916b076e45a27ccd1d70cda4732791d1b30cda46b225fc6d50d9e1b5c2c88595049a057c17084be99f33c5c2378f22897f12fc67c866d079247b267cd1fb08de479a25fd1fd0cda47d216ac15f049a32bc2ca85910b2e1b5c36786d51b2a581c30c87030a360b5425f873119f20b6c9014cf9985e11541c485fb242d12fe25f8731172512fe13684bf05b61cc45b044bf871246a216ac2d516b22df45bc84bf071248848f4828322690b5613482d50bf6305c648819b097e445a16ac2d50712305c648819b097e455a16ad21f227212fc349415f849a32bc2c885970bbe1b3c8ff82d519164fcc6ca96070e0a18645478c1516ee320c078819b011217ec81e815f1f310b5636a86cf0dae177c2cb85910b2a09348ff82d505b633e4398912f03363184b0387030a362e2267cc6d50d9e1b5c2ef85970b22165412691ff05aa1cc416d8cf92c0e1c0c28d8b892407066c8974cf984da33e43938cc699f30d1c18e86b10d8a32e4089956a85ab1c9c398934524060b54614881918490b5616a86c51b2a0ab467c8cb8a25f44bc891846f225133e608984b9225242fc8a98cf922fe07147955345998e3654615520398c2365460351ff849a32bc2c885df0dae1b3c36a872d18961c7c64686c5190a0b649a251838a5e5a2a126ccaf0bba177c8c1824d19120b5462f4f7d8e463312126c6d50d9e1b5c2cb85dd0b2a32bc2ef859124063df412684c32d2d44f689e913903b63cea126ccaf0daa1b3c36b85df0b2e17742c8859524063df48c1824d234b0b64629424d85aa46943978e010499460e8ff86cf0dae) (ReplayFast.packedGroup 6 0x1704027424d805a09343708e8c849b00b4315404f9d1a00b6016804f000a0f8c99b402d800a00b41268291233e00147918e7b0b82388c0e58dfa8523093401684eb032200142d18e670ba20b54126c005005a168c0c88d0f22c209320f3c151031500b61cd86f9000a0dfc37b85a3240600147918291005a340c89c86651a3616ec691402d852200b433b866503ce00141d48f22805b0a440028f23211a0c5c0168e2e862f16ec3308e3685230014791910905220c5c27c8e2f1bde52b498593390fa6361c3f4813508be38ac206843089f300147918291062e13e41d4c5bb075113e602980051e46169c88481cb1c0e383c0f083a11be61f4c99c87e91b0616cc09a840d1c0610c61f58ef8862f0e6c9318d1a85ab00b484642918ba20014846802d22d509366818d1b1cce13e202fc00500be3c8a0f3ce370396383a02fd16124c500b60398315062e0c2c68381e505210016002929d00be00148b0824d05aa44240f38e65005a161c20a838b0f961fa441a41e7849a079c0e98df683cf0b5402f824d22123e4494f881d03a6079c6f987090aba16ac70b86d90b5d0ea60e58e0680bf017c0029161049a06447178e3303a616747338dee80bf00148b08381049a10c437b819103ca072c7528e071c86017c2e693e2800b093400283a91cf613ae0f28e22875309340028e5b005a0b5421891090322165c2758e7d0b0e10541c587cb0f3e0ea40ff85851d0219b42c045858cae4dea1d4c0051cb60b542758e7d082a093401691090b0e0e2c3e3859706ee1be437b8191234e4494008857d0b82179c6fd8e83039e0a7c723424d85aa10c40029109032209342cb91611cb60ea42758e7d082a59042c0c6f90dee16ec2be8e5f13c913ae00291611cb6165c16a843122121be437b86f50322163472187c91a923a0420b8e5f0afa16f42ec8d931d090ea6002824d22c2388c16a84310ca619c47218e7c849b09340028e7b1c460ea47369640875307346fd424d832209341d484eb1a3e1674733916a89f3073467f44eb89f2160427585851d3e064437b86f907023ac42e2857d0b4211bc759458587021be437b81910b3a399c2be85c50e6d16061c086f90dee06447348e6b0b3a17142be44f983221604734859d1cce13e22c0d1090b520b5432e85850baa207494f81e9032247f42c6859d1cce34ea275c065007217fa1d4c24d07020b5421891090df20c5437b830b03223a947328d1b0b1a16746aa8e670afa38bc20b8e070b8a3aa4129823517b60f9c1d58e9b09722f9a126d109049a0ea42758e6501a235bc0698e2f1fe63552275c4eb253a13e66fb81cd1c3d13ae01c86550322160473385a1221213ac71d8eb5049e35dc7f980d31ab913ae2c084eb08de3a82275d10909fa13cc27584f9049e11bc7158d6d1fe6034c6a7458180720e0437c86f703221cdc2e2857d0b421e0470985811c2601941f3938908ea360a3c0c065039a38ec23785ff1c551cde70781cd1c6d195603285ff87ce01f22d7ce130b0311bc70143a985aa442468d8d0b0cd210541d4913d0ab90ea668d85af0b5633fc6958071256909361268d0305aa093468584150cae18b42fa8431062a0c2c32a867f17d64a74129424d85aa195c31685f50862442439b8581075219fc3c08415049a32c41f38805019a17fc6a885a108de3572402c62d062a0c2c12b914117d608dc6b147818cae18b418a830b0f02033412b9141039a37da3c0c5f5062a0c0c1128d45083208245ca43a985aa10c488483a90b42195c31685f51c3e19fc71d841519620f9c2378e2a87530b5432b862d0bea0e0421891090df21bdc0c8857d1c3e19fc20a83a9196117fe01c81a903fe160416a91090f02351420c8d0529b617fa3c0c039035207fc2d4858105aa442420a85ff104620742ae473785aa195c2fa8e65082a38bc732862d0862442433f8cb107ce3a6c39b85a108de3aaa39bd109086232c4316830b0322399c71c8e07251608d45f545e78b4e16ec2de85c11d023a146fd85e70d12063c39b47098dee1bcc2d091ca8cab08ac11a914119fd18ae71381cd1bfd0b560028e7505aa4a746ff42d5800a39d48b08e8d039a389a02fc6f90de658da002c05f0f020b547468da51d2a195400287091a9a18ac402829d1a59201672481e31c4d1c2602f878105aa3a341cd8da51d2a19540028e910b0a442427e84f322164a7c40e8d65240a0a7472481d11bfe341494c8e928cab167471381e31c923ff4696400583fe017c3c082d51d1a16148848e911b723a4c2f38655000a353420d8805221500163c08e9105aa3a346dc8e930caa179c02f8da51d2a16142d683792212064401f8e270cfe07940e68d131bfe4e7474c86891a0a207440d881725e211d4002885d07461c249b98d9b090636fc05b8d6a9b731e04748805f05aa3a342c285ad2212389c0f281cd0cd6344c6ff939d0b8e3a649bc919d1b7d369671381e503c6344c96a8e4885ab1e0416a82a5247e366a16ac781221210c42cb82d50f923a4c713858d1a9a3e046b58da50b823a8a6d2c7811d2a389c02f8dff0392392499c8d2d88ea366a16ac39b2c821e042cb839b22121be418a86f706060c2c0c885bb0afa00448928d2d1c4e089416a8e4906ea0db42f0899285ab1e0402f933905aa35966cd84751d2934b637c85bb09fa13cc37a8d648f03))))) (q (q (q (ReplayFast.packedGroup 6 0x253e5ed894f0306269c16e88d51bca0d0c291829f070236e40b080cf01a6354436f86db20be413482e8fdf1a5e418a6dccbdb0022008c07e4d558336099c8874bdba8d62352509c51f17b525ee17d929a92534e7c9dd847a91ab284c4bd89a70646241446a8d5513961d743de836f125254ba4e5c905053e0e041bf8d5d139617841fb948b07e535762618077028524a62ba856f0ace15e4133826124f64f1c4944a19acba043ca8848d586920d341a58929143236ec46a4a0d87060dfc29089f5813210ca4bdc23d03062242482c97b112227d40c189a728d624124fac97b11222834509872d1ab924161a18523141a0a7c2ba856700460064008801f01fa35b40b089dd012e2414312826b0bf641524bdcdb902a227d46d2897b047a269c506872d14260b5c1a3872714320c8414f91030a06055c3b187bb06de0994953892893eb283411e89a70e4e28640a8823d134e0a7c01180191be6062c1b2961104b225ec80d811313e937ce16b897a9b7315e42b3856f0aea282411e89a706420b344bd826d068e361e1b787bb1ac71d8ca68423d847a358a4f0c263277d08f66c381510046004407b8d87129e25ec138823d059a37cc4948d87129e0c9c14f856f003200444f08289256625ec0d8904103ae0764763904b1b07178403e49e19be624a46c3894f0ace00443ce8749035625ec4f0834f03da56d24f0c9e10666361c4a78327053e088410f8615010e284c28b815a93c337cc6c381510ace00440d689051252253c14f80230336096c07b902e847b08f450983371b0e253c193829f13c2358c30a94150a06360c0ab4d639b0e002a4f0cd87120a002c6f9892903de08f450983371b0e253c19381452d0a539c1ba89e114320d1470486f12b5e25ea11ecdf31252361c0a8829f047a37dca60876124d6358c17d817d11aa0d546dc8531253628626fbc5670022241437d829f0aea15bc01185791412188c12f85f901ee415211ec5171b0e253c193829f066608f40438d8302b508f619986ef1be624a46c3894f064e051414f94e706ea2864a75897b060e0d7413894c1043e23543b08765033214c4935884f0f5a1e6c0b4968b047a0a2415d8710841b066c1064df3a7ae0d6c6c3894f02fa235429883591b720b34b11897a9b730a7c1ba833714265a2c086897a9b4b008c00880f69b0f0b8c19881510046004407c8d871b27352418283749b0f0a7c50994c11b071d849358d629aef0d7c12c4d6f821a406a6b1d4e702fa54aa14fc29f1ac5353e6d1818a853f35746b7829f1a9e17441c0837f100e03441fb4d6f853e148c50985750ade159c2bc92d1053e272c2ff84cf0a46284c1b4942b2a5d0a7e0a48d4f0ba2039c1c0838306fe0e14077894f0676058406983f713960a7c8c69377099d353e6b18d4f01ce0e04077894f0676034c068880702c135b6290809902c135760c189a69a9f0e041bf8d5d1a9d35961a181609abb039c2b38023003200441bf8d5d0db61b846aa8d65024e01dc4e584cb01da03bc448894f055a06a47fc8097024227847c390b91ad7105c85e4d658dc21b6c1bf8f3108ea3c926aec37f1aba3ce46b28f2d0dbe11d47b24d6585c2269c0c18d6381da22426aec38106fe01dc1fb89ca9aab0b644bd4d5187020dfc6a7c5ff07ea272a6a6c51f22053526354833d05553516b2883c707a6479269dc38306fe187c04d92969a5b1bcc0a4852324fd348e94181569a1f22044df808911ed341e4df8457139d3416445810f10c52f9e076969090bb11d40aa483580e60fe240ec83510ba178440e4bdb87060dfca1049c58a364e5a0b5ca0102d6261a42ec5350bfe15d42b7838107060dfc2248051018a1944467818901a20fd442e89ce91f727c450388e7114626ec4ae850d06965a2227ac4f50aad233e28d93d490bb274c3968992906b0e041bf83f3103b17fc40e81891325207629a881d104714742ab481d8bfe0e041c185350892220419080a70a6a17fc1c0838502fe230c1a594d10ec249acb2e81652c42271240bc81713ca17f448448178bee17e447d480583b207048cd44a98a6612a23e5d1c92226082c7d547c98e4226d23cfc35b25f51e0628d87378a66155a384c0d1201919563978a1e8c570e244cc45ff853e0ecc00c801100f9179e1028fd48bb3161c4d787291449161e39885868b67043408988ce8b5f0b34ab745a98a7a14022d1c5750ade159c2bc85a11412527450945a18b421c943908a1e8b4328943958a2c8b0f1c944dd429f853e0e041bf85871e6e3d0c1da8f4c8b0f0e041bf858707820f34904458787020dfc90983bb245516162f083f28abb1464a2240518a6a014214fc29f07020dfc2ae458187a652e22aec55d1e660ef479a455d87920edc7a0429f87a20a7a27cc3311e0113ae3f1841c88630e041c185430861117e3b287ef08f110c6061844887d718f422343a98dea14dc93f431791864ba44b342d5a986599a14fc38106fe0f5c1e29206852317a42f6825683c715842b5862480bf076402f41dd9df2026c6f4405f809e07748d6404fa3ee07548e7402d8a36563a002c02d000a3924713805f03c63a32002c04f005a3a24002908d0b460a7c7fe8e9508e6366a126c6c7094d013e027800507d61262027c04f000a168c97b8d06809f00b4002804f0b464bdc68981e51c4d013e0028f23049a) (q (ReplayFast.packedGroup 6 0x244c516807d00ee27d2489c9f10022007c9f98d95120a228c052895d1b4a244c0448d5290bb032c1f5804f13e219ec4f5893107d6217421888e690bb0fac4dd87c90a0e151c011801102c6255c42e8e0b01a6062c1a1946b1c77148c71cc0fd02c1255e295838106fe0fcc2658dfb140d24c606583eb13d626ec3e4861512260c7c33d804f13e20e041bf845313ae190421883f30996255c49888e7140e0d241708d639cde59724f5c0cb0cf60fac02789f10ace008c00c8011003e060c45189eb08a6153c4eb8641086224c40dd88e71ac6185448980a50352022412d8f8d1f62387e0e38f9a9ac70fac6b18a2c93d7032c1f5804f0306228c2fa89f10a0e008c00c837f13d60224489817d0c2a239c516852b065e046c4c692e9021a0d443b7968b2196211423a86fe93d7032c02783eb0022007c4518e1f014a05f430a88e7145a14ac4f58d669c3f032c33d83eb07020dfc7e28fbf1f5a3f2c1dc89d707ee07349d18fa09aa703c47bd4a0da3ee479c1dc91f092af032c1f5864104c224c2486d1cf23720ee48e1490989822f9a42ec9930e52275a027c90901960fac2b3838100220dfc50987c9141a21742f091ef07ee12cc03986850c2e06a40de890d0e42228c197804f059a37fa486c0110ace06a40de890d0336013c171895690bb283406583eb1426242400c801106fe274c2ff84b31aa628b444e85290a1601f403b8e0b0aa23cd433d86db101a10d47a98763010e21726a9c0cb07d6284c4e985ff12120064008807d00ee382c33d86db13eb3d4437e8f5293a7274c39089d692130e0c1bf89f52bce032c50983eb0ace0064008913b121228b445192e70d0a275ca6585ff0db606a403e80ed0dc246fc03b86fd1db124261bf89f5227610d404383832bce032c50983eb0e422274218890893eb032c50983eb13ea28346a947c98f9228b439789ba8f931ca43e44d5391461c8444e49f5819627d450983eb1aa628b4394817d1369354e1f587210e5e05f44dd49f58196185c50983eb070227d42a58d530e42239c32086271262029c1aa81690ede1d8c6eb4d6387020dfc8f784cb07ee281c039810f1bae03b4a794d5387d6284c2a58a2d121a23841ac832b0702189c0538a1f82d227ee6b1876e93eb0e0c1bf84e50866021c29289090e42359c47389eb8ec249ac974898c9213142c516890d11c20cac0ac876124d652144c3481790fa23cc70489988b0f205c50f890d0bf627aa065c587047a0e1406545878196161c29b83830702112400c80cf0aaa00a41d445d981364aea065c56f0aea19440658d5311b628941ac85d907020e0c1bf8e1f121238e44038449086614ec29a808713f608f44fa88970656142cb43815893eb17641bf8383070238e440389f49c7315bc2ba80c50ca1387e2b785750ca21764062838107060dfc403809b0865354e2ec856f0aea1944065838107060dfc0628807089210cc29d8535010e026404d823d1aa61c944738a071226228c19581590ec249ac71e898c9aa7141411e45d98ade15d432883810706176429a8d529c33001411045d98bb2168a4f2c45908a627922ecc5750ade386429a823d088a139432885d90aea15bc2b3801906b6505431281f52596094270cc56f0aea19441c183811aa5273e2ec823c8f230cac3c849af8a5214ac4734949800a0c54181822091570cdc1ba40cb87020e0c2a180cb0891161e40e823d0bfe15d42b783810b0e1c3439287290ca2168c4e789af018a0cdc73c835b1155161e2c3894892e70e1411e4949903a08f42ff838513ad161e40e823d070a0dfc1c083f3103a08f42ba856f0ca2168c5128587018a0d6c19b88ab86ea201c92046558266408a1c2c38506ca09641c283650a8a008c00c8121018605d21c2c3eb00460064455897302360e142a08e1f0a5625244d7898112a627ec25d84bf01d6225c69686549293150470f852b07d625243b787631c321cc449d4e19a8961cc470c8d2d10f9387e1f58e1f11b5389e2858d2e9c470c84657438587020e1429e86c50961195639886549c33388c4d7497391560fac4b98e191c471cac7114973915622de2a389628b6716cc4b9810f116d258ea35818a92934ba4713834b12c5246607582712aca40640e09016915700642b783eb00460d7c12c811d254e4acc2a0891911b622dc45585b30e5623846968863299603b40d8901692334a9c4a483511231252629585410fe61ac41af82591c4e1dc43d287471c6e25240878da6929325cca4489489c6f0cc46784e27a5d236a44b94e238e6226d270fc7311179386650f872f135d382e1c0837f1c1650ec1dc8e13878e3cd2707c6d51b45382e1c0837f240e16049164e0386d2062a6ffd4d101da49ba6fdc4bb0eda5972500d65d140137de19084c10aa21ff4a68405f86ca0962027c05f009d37ce2848507136a284c4cc4db9934224ec0b180230032004408e80fd01de043c810458587020dfc2ff8585132524661aa89189aa303bc25f4d2f8aa21ff4a25476d8eda15425edc3552d1127760898cae93970b640cd82712ac9269e075813e87d70e041c1854107d5253e2858507110922469d08374853f184c9f9423d929e224411e89a71be60a7a482c3410c2a1c1246ac34127590a7e4a78891053e08f44d383210022008c00f8019120a235450989dd0a2a055c3b2875d1395) (ReplayFast.packedGroup 6 0x4401248638662224242ec53d1aad21461df9395259120c601d8392903b164431045a3800a168c6e88d3f041638ca3e4c6390b9d1db600281d9039a37323b4d5c90f7517fe0ec81c11c0d16ce0028cfb040e347a2d1c0050b66168c6f145b3840e08146ac455d800a0c54181821f0ed215722d1c2091a6d16860e081d719fd163e0028def1ba20714681456f81da05522afc3ad26c9106e18682ff054d0fae2de80630bc50ea642881bc8423066c108438580220244ae1423d84ce09b45ca41a98022167447c418d801a4caa0b5c16b031a3f2420a8fc0831b106420d921282d749147ea8417243d00ce0c6858f0066157a028c7ef0fc1013e935965c80471ac46d3401981820d8495440118032013c0b5823d07d61f24008816b0032244a008c02300220d0c291946b01fa06a40b0404f809e01441c2881d0aaa154c41883a8870b25cc028c04f00a200644e7438381da59321c0c3612559007e29b87148033013ca01801f02d608f400c83851a760e0c392838102fa26bc4f888e70a0e2634260876d25d10e0e1c0817d003205ac11e88db0a560e0c2d18a25130213043b69484870700640b5823d0a16060c44b4381803205f42b788db0702013c22580a70706111c2a08a251ac21dbc3b194a10306225c0b5823d070a440c2d0456f809e0e041c184470a8205ac11e84570032007c0b5823d070a1c9469d89f08acf0d7c455408d86b64a2a00cc0190ade007c19985b3256605ac11e83eb009e159c0088e9d00fa060c42e8375060a02340d5947313a653142ff86db29960aaa046c01f066621741ba8307009e0e04046821e90bb013c74e818302fa0fac16682e310ba275c49f88c312ce588c440485d809e17fc3708682902f025c10f45b3803e013c2b7835b03ea3fd22d1c16b12e51686a258952870b0e142d0458786b236a22bcd3e5088b11140ea81d903824602222c445038653a22bac5e10dd510c61af871686ff031412a401f803e013c1c0837f106e06a60278381011b033c225401f82d608f402785750ade159c1c080190706168c00f8447294238b42188541014e02342bc81a90c520cdc0c187070db617fc47b89bf13ae230c44095511ac106a60b5823d0b46007c046804f0d0102364f28d06803f168c027856f0ace023400f86810bc5007e2d1808d0aea159c31286290306007c2ff8337009e0e0436d94a10e0d007e008801f014a0fac027856713ae343c7d68fcf0e1e3f4436b8fb7035207540de408d8aea159c04685790c4902362c385a3009e0e041bf922f24aa485c92683b90af202348e845878bea013c34085f5009e0e042d985868c57082c10291d08b4715d42b3862b0c4a05ac02783810b6608f41c285a28c5717842bc45b3a94250522bcc04f0d05157618a8e18862f0efc1ec8f3282d7013c02840cb837a590cb35404f809e08f40c28579019605ac027823d0aba185c50985b32c7e14642fa845107520c5c40e862b136a2384a68876124d61324500462b86fe0e0c28c8433010e20746b3876124d618ac4dd88e72cba1324503462b903a1c8c45e83591b5213244d045b38af2032c0b5804f047a157428c85f508a20ea4509887d113a1c8c451458583ae07040ec8f0e82d705ac2bcc04f031208f20b5c0cb0c7a05ac18b88bd13761614027823d0ec249ac6b080a70af1161643e804f047a032c40b93cb1bae26d22bcc38107064c0a18bc04f02fe08f20b5c317009e08f440e8381070615542a9817f0af205ac5c28019005249fc1818315000a087a0b5c04f047a2074a65801909921334065862d0aea159c008801f014a18a4014868524fe1b8436d831106060aac03e88fb01aa1c8c053816b11c115e6027823d103a154c2aa80cb0032004400f86f3279649fc05280288a9b43fc88781cb1de511168b381c723610c5e31e80ca83771194076840f0f69013e0dd885d0a52013c0658729062e05f4065804f10ba14a40dd8729088a1c842a688e109821544405926b25d2261a2a6c0cb009e217429481bb0e520c5c22283370306532c260854d05c6364a2a6c5511016203493587630a9a22c497489348a9b512c0778863097e21da18bc44507d6008c008837f0f9226642c284b30af251ac0bb893b117a03f40778db920da153418b457990fa34bc49d8be728e602244794445929e060c6f943178c56264a0ddc85d0e52013c06583eb0ace0e04008837f0376060c3e4899927e634b4a33946b08a619ec222853b11e606b449d899307ee066c05741bb90ba013c06583eb0702008c00c837f126206ec44294cb01da25b418b854d137e05f4464811b021a40741da901e8a9b132c8f7431792da15bc01180190af2048436689db0d6a044c81541bb8196217449883eb0ade008c00c80110af2007c229817d062e22048f784cb0c8206ec08e8d050d9a222c43b93fd10d90c5e49884530a9a532c18b454d82fa532c0658381004600641bf88c301da47bc26585e1023616cc4ae83f6862f114c42e854d0a52008c00c837f02c6255c076811b12ce0c5c086876f203a1d8c20b815492af058c0658381004600641bf91ef0996178408e895707ed27ae17186a92d3d255e4ab80ed12bb0dfc0698f6f082e40724abc1630b6524c62a389138862062a42ec04f01960fac4f8885d1226114c97389d692271a141f58019002217844eb85ff0db6))) (q (ReplayFast.packedGroup 6 0x2672465c86f110e21e415b885e917f03b4077886e857b24f44e180ef031205fc4c788bf056f0b7450c4285821e26d2140c281050a41cc1e6906a850b0eec1e0906c85033b3c76683b51da108ee26183890473118c23c4181898637fa0b9c2cd126605bc19b828682df0a047038239030224dc0b792870dea1bcc142895882df08ec11c8e07030224dc43782d90042003c07b836512b21bc41b08915068e0c840a2819302de05cc07694d92086406c7ef8761057a56f2142c72312a908ee703823910de0b64010800f01ee005c08d88ad021a03b480d41819c0e08e416c80210502064c0ca8017032e060418c835d06b6046c45687b11229060611d86f312aa1bd40c089588477005c010811b115a04346da423985b200840078e0701ee0a0411c823b10f20a1494386f50de6227c44c872103122232142c2710326005c0108191068a0d741ad835f0236217c434889f028e0434a4286f12036425c842876f050a1cf411690a4847708e416c8021001e381c07b82810326065400b819704760c6415b889f06ca0d8c08d885f10d21ec608681b1212d0ade1a3831d04e2003c0c8801d0de21c9c39187291126226444694552796146c05288650e0e03bc34c8d8920623ddc14682030f6108ee37a86f3113e1c8c44c4239832a0a040cb8021001e381c07b82d901d6363c18c819320860c9c0a28271002e08ec6a582390236406c0868113057e238c15b88ca84730d140c990431b1a0d841b28173125e3f7c11c82330e7a34e26a5cd4b06ba0d944db4d4b802e008408d901b021a238c1af88b8847703ac010800f1c0e03dc16c81950502065c6c783190326410c0c890311b1a09c46a5823b283235ba11dc2d90042003c70380f701d636340c890310326410c0ca8281032e363c18c8d4b068a0c9c0a282712bca1a6438385030a3638543b0926b109e1e843d6948504760d741b08173123608e47ef423b868a064c82180170042046c45c88d120360d6c29482bf047622a26b7c017004226c41ae811b1ade23726a5c345064e03ac138819503221c8c3948d4b0ec21e5c3dc8e1502a6578c1b78503010e1a641028707043e242a6a5c72306d20d1419380eb028a09c493587ad290a4e7c3b287630f361eecaf1836f0d3208b46a587070a36062c1b089249a9723741b0892a856f1b14834418183021c844a5428785a60b5c49b4281801e005c010814b0292381c07b811b1c160a04456886f021a03b46bc42818042005c0a5811b032606441408df11ba636cc6c582bf050e395c72a86d11a950a060c981911b020a046d582b71b9536066c082b71af1382e010800f0292381c07b830910e624cc0758d8b05ba0dd44af4e07801e00840cb8191293d37ce0cb8191280a24ca6f4c1490de60d0c9434de191d603ac4324db98a6e507a6d2c95505ba26c26c9c2712b6d356616795fe8be718046ac92b909ca13c495082ff0be5356617d8307254213a42f946cb8d9626fa6abc2cf2bc9354e16d836e9a7f019c03788069a7734ec77290bd0266408269dcd3b1da204b482f4d3b8252049c794425784ae225c1284d378a760e9c3134d33aa1e5302696c52b1a33142c2628d2e9a1f1bbc28787b29a0f1454076856f07121d9c3b287e30fde107c26f84789343314c3978c7718a62c245168a89134231c4682d65d1a071dbc5f3c76329b1268629b86c51b4626825c2c34d069226ec63f4a2d970a061463b818318a625f45f38bc706921ca43978a2d18fe31f4584883b0a460d0c6f28c6902c21a64353850701ce26344e98c7097cf061463b818318a64a9c3948c7e970b060c629818518ee025c04c872f18fa033c3948de527e631fc2cc88fb0c4928b60c28c770306314c4be87290e5e31fca8c8c7c8c971b0c3259682944b0e24286848094271434a7c4a0782021c62364c6cb0d9215f2500c53513eb12ac4f8c4e70aad279616e89b4931b50cc4c68da893b7132c4ebc3a72cad274e36286a1130e26fa0d4c1f504a24a140d4821e939f0e2420e49bf8a7a1c524ddd2a7178d1a3e29193f31bca24fc34749b5869626bea88816693431b142648e010aae31a4273851d09564ca4544932d18be03b41c992eb0712130c83749998a6e146c38c8101257124a628880f11251264e08794ba931b1fbc3b849878c92190c2be421b8432086c18c498185760adc8bb4973a16e0ae484a496d8a824b924b3c70709ca13b438c92871139257641f932892af0efc22d92ff2265254e19e86a92a91253e6f495b1086924fe1a093512c0e4a84304857c8203170c95085e9020124ee2dd93c8926b17a42e2857c926313342f086e2813f0e3c04f843292271194293848e86230c443798303000a0a9c35742998a560a642a848fb8a821024321844c91f3010421783990e9b167c385401180221d3247bc0111ced07e600881f881cb004407248f3802240ea473c0112a2d03ce00880f29077004441d48e18022574a46dc0112bad2326008903291870044a9348bd80223902458c011299122ae00893b68c67004431948a3802234ca063c011018d10b6008842c913b004468c4897802223e2448c01127c518d60088634911700446f0488580225122440c01128a121f600894428c07004430146a580221a9243bc01127b502de00880b690db004498644278022109a080c011020115f6008857c804b) (q (ReplayFast.packedGroup 6 0x70485b489982fe232c3918a031312238c089852f112703b4b45488d921623741338d62910f242cb0a89e690bf22644758893111a05fc42f834b0e46227c993888711db1ac44c948eb8e5a2262468c1c719fd2236397888c918b14ac97448b384ba0dba3a2c14b0e8922b628f95a091530d2c1a388b2914b09746ed48738e4226c2437c7310e522882434c72f12a92196397872914511d1637a8365250d188e1b18193032a1d122adc5231ac90e0e00780211c75094e39589aa81ff094c07f82fb05c60e0c2ad45a38362043484a45a18b42168c4b990a48b470afc4c091668b4346d44c090b68ab7094c07f835f131209f417d82e31be6260c3908977030e381a07fc55b01fd163e4c4872112ed03fe129835d01fe0d6c45488a5115a168445940ff81fe163a2d0c1930322096c0d8819b21f9163e129835f13120bec1b88383830605ba07fc0ff04a60d6c1c188e906b6245c48a86f1028e0d7400b8021023604342c7876f2a8d163e1ad891705a609c419283450f321cf4145837121490e0e2d087630c460a0c3b181830706252c9cf888c87071d8c12983450b1e14142d1838310dd188e499939f030621ca2d0c5310ad2003c3b7880d2a8e0a0c2d0898312ee1c94087897d12de141426096850aa20e644b4845312ca16ce2f095c681ff094c1ad835f06ba0d1407f855b121628a44aa88dd1306168c495455b8ab6094c1ad835f068a1bbc2d981470a56188c4ac890f131224bc19481ef0edb09c439e876f25d1188e390855a8b67156c129835f06ba1c84471455b8506094c1ad835f06ba0d144808a1511a225dc49285a312950dce2ad934c81ff1a646f2800f003a094c17d87070a3e0294281802101fe0d6c1af835d068a163c1b989591312238c49789ed113e0c94138814703de4d3404480f10ec234c43d643738042003c07f85b3115a24cc4a0886f01120dccb3745b38de20c942d988c5116622a442f934d0bff09c40f794e08b67051c19286f1032216cc48b896910e607bc9a6808901e21d849ae8f708b67051c19286f1032209c42d18869123e4e7c07880890ec23dc4ac08f748b4709c40a386f12b9216863b794848b1f094c1af835d121e23ac45288ed2c5a21921b9d4b30ec1094e31182530de61bd414183731216243c390890086e7094c0c9819106e617d42d180d30b1e16842d981cb1b990dce129862305061db41b986d70bfe1bcc37a819113c628a450789550e4a1c3c0cd89071435278e129862305061db41b986d70bfe1bd44f189591312285428489cb0306227a4f1c5770ae215a42bd81910e421c7c387894b1412066c483cde30cf6379a3b6c25306060dd2311c253060633c22ffc193032238fc6f581c11c2d0dce0c9819106e638bc6e881c71bdd0dce0c981910eda17fc6ef4253801e065400b8197003a094c19b8de90632114401485f525b20292129c2530c46065400b819706e63472129c6231a96094c4f1890712160cc4141872b1201278e4f185e11ae9278e0c981910af1094e3118253032606442bc85f501a635d41f785e1086a278c50d85fb13cd278e2fe85f913c535d6007801700f9352e0ca8017032e347668e83188c47094c6ba83730662352c31188ea9a970cc40c98195002e00846a58d79019e05f43118251126622b448a811b0f630b643d84d4b8326064410582091a9535e60c981911af2081c2a681c91f1535e60c981911f363adc0e28f8c9aeb064c0ca8197032235d418c425388a2094c9434d6f80ee3b1219ad107039a4552129c3350662064c007801703220dcc2bc82531ade01f41f883ef05be008400780f7032635e40cd8de1209a07048214d79832240c48918471225135be19883730c46094a6a5cef10a9a073c87e462386e60cd419881930322188c16f8d398a9a254678a81c522cd188e0c981910c4615340e481e11ddd188e010800f01ee064c0cd81c103ae378476342538322064c2bc85770ad22554475817d0312252c12989511dfe188c33d8721019625642a787170daa58e24a8c191032615e4007801700fa22b42bb8569002e00842f089330236188c16c810d2185094e0c881930af2065412d8269122a2544128825301a219ec77f414f832a065c199963b029e0c6230fc61f068258ea4cec5fd00910a1e143899d1451270e4d889ab0e3e26da4cec7271435263e35a9528910f50ac4434945868e0d2448b493d832606540cb81911aea0c642c785a11afd246635a8d9291970d2c1a688e28d5f12e44ee42bd84e25062143c7230e5a2882141c185117e06140c4817f0506008400780f7050e21bc43c885f11320d2c287869d131a1c8c3968887113e50ac44942878326005c01082bd126e22b419094d906961d843b1926b0f7624cc08d810d050e521480b816506de256411992a712290af62888283057a1a746d288dd0326005c010811b1306043448c42bd8ad215ec14186af002e008408d9029057a04346ab88b8857b257c16e82e520cd0a0e4e284b30992133415e80170ae20ec42b4800f072e008407e828300e6061445f8280850712cc15e80170ae20ec42b4800f072e15ec010846d01fa146c3798191030a154c0c4817f023a22fc14080d301a202bc014850107fe232c0a285110506251449b88ad08ca5364297810f0ec235ec3da42838a220c9c9cf8dff0eca0b7414187ef2866) (ReplayFast.packedGroup 6 0x75c133826111d224ac40b872f1311075e0eb891a850f257c13889a3122a0cbc0a281951236064412d88ef04c626ac37788b90a560a1c3b08d67010e25ec10f4287a4d61eb4117816883af0654027819104b623bc40b885f1362075c43289a312d2257c1728761067249ac3a288c51171075e0ca819104b623bc0c9801700420a0c19c895f043e06c40bf80d31172046c086908103ae3b6a092c51d272d013e0278193001e005c0c881250af207142a6807d0bc20a1c12941c585c20b644af4125809e064c007801700420644092828727124efc37081c4850f003c01084cd038b4e5c28e80f8824b219412993270dae521a027c017004207140278865024a0becb074125802e00843a2811a809f07140c98195002e00840c88283024a046c0908539099205ec4e0804f050e226419c86dd2bee087a143c5770ad2003c00e8629014a372c47789951f65049614181c50326005c0108197032215e415382ad110e0cec36d804f050e270429c853302490a1e007801d014a372c48f41c58322064c0e293bf0af20a1c36985a104a621946d182e5032606442bc85770ad2065414d868501a6062c10f8d6d0c5116860c98191038a15e414386d31ba606144af885f01da379a143c1c50322064c9df8195032e0a1c14182af05f60cec027895f01a205fc12888b90b46246a143c191032607149df857905ca21940c88197055e0cec0688a08838b064c0c881c50dc21b6c36a82ad0b420a0c4af8977130507160c98191050e414c88b916f038a070c78e91af1aea1b741f791d908ea46ea143c193001e005c0c88de9205e41040e281c31d92413436e86d71b060a1a6f4cde9025604dc85249778e5e25da3d7c12b026a3b72143c1970322094c14382830a6e1ebc1574de988e61b7409590b490d321a449b4de78326410482c82bf203121be504886e928b1cbc4954915928a24526f1c19503224e2c07f4de19e26077c8d14ddfa2ba377c8d081c51ec1377e0ef81c71e2126564d885fd1329374e0c2804e94370da450ac86f12160a1a504c0170042286c0c5494b863a252a437c5770ae215a42bd886f134628543938a0884a715dc2b885690af6094a507c3211b0d094e12989a325a2283a6e8c08925ea382243cc0992905217e42f88789b9b26ac4d184571329372e4778879011226526dac5330992270250dd6110565094e50d872f04a5286e4d887311435219643295309b67381c14149518c7a515a439c36112dd21964328873136d15360c981910a9a25644a84dab8ec6211437f8ba5157a38246684da5866e23226c7d3c526ae1c526c6c6830bd21a12003c0550102001a67dccfb20fe165c0c88f690b7e0fa42f194bd03f1362628880f108f5360616c8d5c9aff0d0c70d4d7b8b2616443814d79801a00240904d65807245226a5d08d086934c683081271e5518ae3158fac925f13c449748dd91ba0a0a188c6f70621244e25a89128437001410d409f8a42027a2b7c5110add13d627684f48b030f2c2c0495d867a257268ec67b251d33fe19994cc951328b45444cfb8b2e55ca202c60b080933c60028cfa81530cac054427f864a09fa243c34f090d28a6379946084830ba412048ab8a7622aa023d593008d07e631981f894430b4cab041b3869e06ca503c31d2c15280e1a094d493fb14f4364871893ef14f44fac33706be27b650392e293cf14ecaa049e38d62584a4e1c33b1ad92626027892492670d044994981813651a24bec195032e1bd41af831892e70ccc1718e0692df1bccadf49698a2e06540c88d671c2a021c940893692cb0d8c18c4817867e205a368c6d10e290a1e14389c292bb065c0c8940492b3064c0c889558a9a07040eb8f04829f053c07f494b8696570471e4941859e09c4af149338c2a58ea497c4f7087a129a437c86f136e1c944d5491f832606447c68f9b03863e9a48bc3a712b924564af834f1235242e4138282920f3c240e38f4491d70c8428a815691c703ac69948d781d60b7c99f48a981d60b7c6994887832e064419c82a690d321a44a5404f809e1324443804f0a66217c0078191003a0a0c70383391152235c48589c113ce0294ad9808913060b5c7dd8ddb040e3e3a454c283110e381c19c82fb009e09644548723121d22a614188871c0e0ce417d804f0a66217c007801d0e4609644e089ed014a56cc2fe808905c23eea443c8871151235e1a389829153013c2998017004205fc08d89f4910f0b34027885f05061b1436988a913060d1c027853310be003c01089c1110e03e444c48a9859a14cc00780210e4626244e0834713da03e4b0a890f1133065c0c89398809f013c44c853710be05fc47188eb0e321ac4454872d11ae264c4fb48eb85f60a0c4548517001e00840cb819101f20abc34c872d11ae27dc076898c91bb14dc47587af11b923ae0078021032223aa471c89912f6238a475c0f9113d238e141800f0042065c0c88e0701f20abc369932691bb381c0078021032e064436f8d4691970abc36f82a6913f1b6436882ac809f013c141488d88ca24a2027c9fd1132217c44683390e8a237444f88cb009e1d82465c9e70a2a0c840ca819102b2021c10f489f911a0ce40ca81910136087a446c9fd10be0c844c1834705ae05fc44648998ae215ec3668021002e048442f8193032222644c189fd14521ad408990932146)))) (q (q (ReplayFast.packedGroup 6 0x5972435c8a1123e0994135886b27be219a48fc8af081a230c48f872d1135247e28d9103099221c443a894b111122be0bf88af122b0614430490f82fe2392457c17f0e5a237c09288c108aa209c45788b5068e243a461c72d0e4e230c4f4888313de146c29b8827128625ac1678271122a276412c82fb2be21c1a48ac94b1ab2099435890371241230e393834b024a230c51588a113aa1154413890f12b5230e09288cf11862742487c51506ee0dec70a88dd0ece19bc27548dd86420b748a68e149187130c48d4125922a230c46e812502fe243c467872d11bd1f063fd87c0923723bc44d48c382fe245409288d9024a0614430851111ba0ddc1be94d911de03b43b284b90fde2334461847e922b2374092817f11ca13349cb851b0e46237a487c125030a218446e890b896623ba480c113140d23de28d855691eb525424748ef86ee0df4470c51108bf03b422f94d891bb0624092817f117523269dd94d09117102c1f983fb00760652092c1250e27146c45f41878a620d646d484b911c104963898125099a222c0c38525140a222429b8dd70aae1d84274926b254e248c1aa8971021a0594053844d0c7a06244fc872d133d1496297814706fa0dec25c8d0f11b9061e377851d030e155c2928537140a26e4287810f069623a2092c713099a222c377814706fa0dec29888c9021e143c3da87611bae049444448c98a620d64266888b0dde23244744713899a222c37785330aae139c28183a72cae040c38983590a6223a2389c4cd0e2614cc2ab83a7100e029c27396570206147444588a11bae1d844c5926b06a20592389c5330aae18ce1d3880709ce4ca427494ab0c861c4c068863328ca16541fd48e9828e0df41bd84e30eee059a445c4cd111627fc299855709ce13a428c851d13d2226c076818913660d2c4758761109e52ac99488db0c5a1ac451588e78a621c42445c4cd272e14bc28184b909a2222c3fc48e18ee21d1c26848dd8ff2134246dc6c526512326281939691871a643628930917f13349cb48bd86fa0de408a848f0ffe1ddc71e48b981da11e2458c52f09a21ffc3bb83430afa0d146d4488b8a5e13443ff8777028e222c1798da8915712cc1bb837d08ee11e434c80ed1bca2222402d369100113461be8379021e123a23ec47d09a2120207ec15d2bc203f238ec5410e390cd64028334818f031c0ba48a38b7e112a44ec4c90e6d22660fa955691233854a4d8d9291170dec1be87b2910f146c36f86d90e0e0bec39a488580d62022385c51b0e15220654b8a990e3e2a6a43ecb550e522d2a315cfcd0c551a9630a868089130d7c19b851f0d4912162448485217521be4378cc10e56331a43bc0451e0d21be392871f197d21a60bf8b2690cb030412a485f8a6a4bca41dce45137e047a3a2c0ef01da29c2364c5990bd60092007c00f1b491a9600789ec8d1f003c4fa4635801e27da319c00f13f9188e00789348c3f003c4c34603801e1b22080c00f0201168e007893e8b43003c347458f801e274a2bec00f13310e1600783848023003c008457b801e44b20fcc00f03f1039600780e481e7003c0794577801e28a22b8c00f107515a600788e08a9b003c46d4539801e232227ac00f118510b600788bc884f003c4584383801e22aa14dc00f0c650a1e00788a2818f003c0634283801e10b2129c00f1139075e0078890838b003c31a4197801e222a0cac00f1109064e00788808323003c43e4173801e180a0b7c00f0d49053e0078876816f003c05b40ff801e109a012c00f0af900860078024803b17841cb400f803a00841b482e1001e0d0c6f2946b029e0b94069854c801f00840078a1b003a242c1b48a090186062a010c00f003a03fc01080d102de242c437416f8042034c00e83431bca053e35483828043053c00780ff135600740c98191121600844778269277e285436e86d71bca353a0a7c0ff003a242c010825281ff00743798195032203fc6f1814f06e2034c2a6895d102e0b7c0b94021803a003c0c981910c3e3734065401785c25852007c017001e05bc0c981910042360c2bc4021803a24cc07f82e5003a003c0108197032251ac354833d1a8d05be00e893301fe242c0b781c51346094c0eb825b123651344b182e484a703fc00e819712a6153416f8936838b0074499890b02de064c0c88267277e178412986e103ae071426189c684a70b842a641d78322064c9df86e1038a153c06541c583260644afa416f81fe064c0c888ef120205bc9df82e10bc2153447a86e100ee131478e416f81fe23bc48082610e5223a4311890e803b00746f180d3003a03fc199963b0bea11444be81d7038a06540c8881702de065407f8191102e003c010897301ee0ccc1b888bf1279075e0c4801c838b163c4c1404f83920754777401d809e00740eb8dd3032606442bc81c504a625644778d7504d217844d54253850606540c88817067236ca0ebc04f03ae098414d89451249075e43282531ae2064400e804f13620a6c48d825b11de065440b885f10ca0a1c43483391c0d00760eb829b0a72075c02785710ad215ec0cb82830aee1bd43118363003a26ac46e826909ea23dc477457783ae14e4a2689b1030a217c4af89b706a622e40868531112514e60eb8dd3053500760078195002e007437a836311cd0a6e432862304a5075e02781950322) (q (ReplayFast.packedGroup 6 0x21ee35887f2900b21749f985c50d1f0d0c42e8539032617a42d046358a82148c37981490ae237949f98d5f10ce1a8435386c90c3e163c280871508da1b3c00a80df0ab6033c06983fd1c59149626082f289a312d44cf438dabb60fcc1c6829a85e70bcc34787210c6a060c179868f09a20bcc34787290a491f6e1bb837d0a0a11e2292c7db01ce0bcc34785290de218d443881470a491f6e179868f100a1f6c39289ac900b18d4179868f0a521bc41bb946b053e219c394893901de364443847db8d1e1ca4179468f85e618d40928183134a05dc4698531028e1bc41bb837d06f61c8c50887271bca282c34c829f1162201223bc5230d1d0bce31a82f3024a11dc43d888911361f6c4f98d7713491f6e3ed899f29c61cac4fc47db9aee1cac3ed489b93fe35dc4d94889824a222450889ff28561cc450e4883910627ca44ac72d1415220e396888291130494444872f13e5222639681250e5e220ea158a0a90f70bcc0928a170c6a11dc51581830e5e26e2275c0e71ad911de23b93f309d627bc3098a2310f6060c4dc487b824a1cc450b44eb868611dc09284eb10ea27cc4ec9455110521d66f2887b27e513ae6f293f30b32163c0c1899e88ef04941bb837d06f6103443a93f31bca17d434c88b109d621ec4f9847713f1220e39889f889d71034458812506ee0df41bd8a17144611de23b845709d61fc243dc5990b1d21d6206812506ee0df41bd93f31bca064c2fa886711621a6423b87f10fc6107443a89f310d6285a43ac45310ea357c502487590d62754265943e90d718dc42e463585e62224092888f06fa0dec45a889b0c6a220c283889510f635dc450890b10d61bc429484e30eee521443a4895824a223c3948731114250ac44a48b5824a223c39787210e5621ec45094e3112918d6092888f0a3e22d443d86352d0a22843928894916b049444787290ae22282458c1250a0a14344ef487186ee0df41bd85051049090612082c489131514244468f8a821a3a433c3430a4623e42ad80451bda0e642cd8d7e87bb1b7c38342f387ba049417988d310c305dc447480180ca593c257452582ee22ea1eec3dd05e60df41bc85250fee4b7435a880110ea05dc39488ba90030da40c1886a8a4b14141bb837d0fd611dc34c87290e4221ac6f288df02fa26ca268c72913650f7617983dd1142049444785050a4e0bcc430837706fa0de46d186b125ba1fe43a387ed101e11e42a880ef10e2149444d833d1b62220c22b84d08a4b0494447872b09a335c444a43dd824a0f742688801142e239439785249003200409288d30e561cbc46c94e311752006400872b0e5e35c40bc89ac900304946b88a0b0e5a05e44d244d19456237c0928a1106fa0de46d186b125ba1ffc3d5817913661cc450e8dbb125a261408982d7058f06c416343dd87ba13440bb88e48a4b05e44dc44d18a0a149c1bb837d06f23794a8e869908ee1fac3fb848f022622d21eec125142e547446942f3824a0df41bd8147123e14bc08784d10ffe1d1c3bb816705e620042828187911e060c4d2412583120492028c37706fa0dec028412587ba219c4cf8125132212dc1bb837d030e21ec0a2851101da11e43f587f524d61dac29289b91bae58ac0ab89b311e20b9c28d8a031b5222ea292c37d06f61bc429687b4830f0f74433899f024a264425b817b1176061c29289b9116226ca20fc4d10ffe1ddc6d48355254e2472028c50d083e014423c48af8bea1a6445743dd8992062443383dd13721f6c0c4886707ba26e446789b31c02265c0c2887b0a2a2454092899106ee0df41bd85f7083a1f843f788b89237017c45d49158312219c29989151382265a48ac18910ce0f744dc8125132211543edd42b13590f764338125031226441be837b0de238044cb83dd08aa26b40c2817f10f6242c45d85150a621ed43b08e0911e24f2c6eb89b287bb06244338e01132e1bc4092899106ee0df41bc837b030a05fc43d88bb028a145429887b30fb601dc26183dc9173130c45c490f82563b32114d4c10a2e08a2485c145028e21ae43d817d10c1219e0c2886710d6242c4778882921721ac0c28519121622744778920921721ac0bf8185123521ae433886b024a146426189bc90d721ac29984b30aad21ae2598867024a3804435487f8d021a840e2486b937a12f44ec4867830a21ac4338125139a130c485486790fe50ac43f8867024a230629b863d264e36bc2ab94a10b92509a43fc17f122a24944878125118214c449984c310fd230626188c092670c840a2850d0de20df41bd87b512571d84a684925922a243c28686f1123614c41a688e911de043443a4915921e2284477812509862752487c51d272e219e2648867122a2814259891f121d248648f8888922b061426484b3122a23bc4444915922a0614259891f1ae2246e4778860922b21ac25984c913f205fc48f88d8921723bc44a48ab8a621ed2453c39307220024b274825904a11e2433c8ab0e46219c26488a702fe2452453c6f106fa0dec0a285151c121d840bf87b50a5a2332433c4b3114e23bc43348a7830a246a433c86b10ce22540bd88d890cf4f2c453817b10cd22ae37885310e46051c259837d06f614343da87eb0992247c45589fe90d71c9c43548c38d3235fa457c41d00a211da435c185115e1034461890b10d5247e29784d125be) (ReplayFast.packedGroup 6 0x160028292929750ec2c08e13240d21b61a683572cf9065608c819510da02124a3c4e708d238e24a2c5db0bbe0092063c361018d250e16b82dd1825250601b855a927f119c34b493da97a169449cc6c70c72157a2d2c1d703f217742d2493784e224d60d882c092670bac121492d96361c8458c49278c7e422a492c92112472d0c3958b4492431c843928b40923f18e4341491da4d60c7448e48a181de2502120c349021a09044508164923b1ee46a9491b8a2a2372450c77324d61ac43c987b911421c5248ac015076122661a08615113224122f9c63d25364c9c6af85f305f61afc12981912c092446b0382528a731a8414d442d8686379430c85390d4210b2361d6070b464d44216c42d0d865a0a485d2a717a1240e291837691fb1afc21648f981de04fa478c0e32a151a4634880e308d9225630d860900490a1e44a87310e52338a0c3c541050e1c64031861d0d56061a477c565270122ae1a688aa91d32ad43928ab891cb1cac55a48df81be4b12450c62d114109061a582d7021a05943b9877124d61e4c3d287b904810dee1a6834b167101461bd8396800f0144003403380a200ca3a1c0510e851cfe028873e8e73014439c48d98e5a1c8c67148d39bfa4f4c95d48cd8d461aac14d48c78986341a11cc403107a14041c38238917b0d4445dc10d112522c628c84cd27a922ae1a48bf6914351c4123489b8e561cbc64d4895993e1c9464d488f85b2531a441cc3928962ad2438cba10e4a2e72430c72115711f86390872f193d1f6e64e872919c915f659a8725167115d6672872b19c51526086829889a31c943908ce0892b1dbc3b8873d0f4a5742244c3410af91096b03841c883f1304697441d8a820a1a1bed5cd25d10dee006846c850f1c6435f828681c30384090c06d02410de62f0880886ef357c2d14229a64e18f435f8d5f03ae07e42ee867c832f15d42f08685256e1a0c2e181d6830f068c71a4125868234f41c895930b3e1c12028c187024a142c0a2837d06f6014437885290f6a1fac260841e80a3065c0288187145608a43fa876b1bad08a6028819714561bbc0c3837701da08a21bbc125030e152420f4197832e1d943f78125098210920cbc37900a2061c092850b06ee0dec9cf819712b6365417191030d5217d428f89ef1c12244430a96070c12288c22b841d0fc21fbc21284b3096a1b9c2138a04884b061c092841f81da1f6a0cbc19702490de60288425024a26e40cbc6f10a52061c0928145091203b44384051884a04940c384950e5601442418d7704b22174362889b060a0d8c48e8d5f0ae2265c3c888f12c0e168c078c58f24ea187a028c125092a1cac2128187083e0d7c1bc889b091203c48818d9505c61aa492e84e50a3e065c2ce89d92c0e0ab422b88fd01ce02240284489898204921bcc425092a049439584bb09a21224092837908ae218446f88bd130921862b888c7117a25aa1bcc41f0912278c1bc441f89a212244cf88bb083e21844cf44d1891204946d186b102fa267c4d9888309a20de2441c12508ae15c44cb4861897604921bcc187024a142c1be837923824b72244c125030e149c295889b10c223344cf8365091225b4953828713b2248cb03879111f921866bb891a892b125443084251ae250aca719327133e22ec358888e892b21842128187024a142c0a2837d06f20dec4d68d7713f2149c44186b1022612543fc87630f660bb4a68488f824a149c1be83791141220e212961313592186212896129c625fa319c6330e0d03c607889468c6f1bcc8818d95067a1aa427384e50c1a18044b38253060a1a5c38a8637032103c60928187273e03c43b287ef0fb5109e36386c1004910960928187098223ba092c187024a0ddc1be8425142e109c4d2834d0642218428894d101da23bc3b28763096612e426187ef0f7627cc4e4847f0d321c8c3938a111416241489f85e11206249c376825d059a0dba430c125084e079c0c34229830e05141be837b0451109e0c381250a22109450b86f102fa234c298835911d204344bc4425824a25e4092842713e61094469852f097222f2212c125084a28446d186bf06ca061c2b882871ae24a9c4ef96071416249c3c889028fbb580c94d44278d8a14f40928719137e0c1417d835f06c626944938427024a1094508870709ce147c34b89df0e0a061c0928425142217d46e889030c36187a213c125030e1b1429e871906be26944bc89bf084a284434c8d57084e2532292c6310be510962928125084a26946b888948a4b04944698425134a149429788828a4b049421289a50696061c28b86ef11d21cb45058979285604544f94425830e145c3778145024a0df41bd8d7713e605f4469852f0f661dbc0928d770fba27ca179c3a7080652a20c3c1250a4a0bcc0c384b913e5027e290809e830f149409284251422218450b8723030d21860928525084a28446bb942b112a2692212c1250a4a223c3798523084a0bcc26189c9097227cc04fc149080614ec69b809f0a0202ec05f846900411f7671e8978884b22c4292812513be2184469888f05e612cc21287dd0c6a285a3eec14706fa0dec37888aa884b4fcc2fa8de50d320ddc1be837b0fba1fac212847f010e039c2ad4861824a149443048b9867e025c0b048b58a7e06540ba48a1822a38f496f849491131784375856925cd))) (q (ReplayFast.packedGroup 6 0x107e31e85250a7a26fc20f960889bb4ba4626441f8d960bec2bb818a86d728dc70a8aee806700cc02f841f2cea1ca43978cd918060dac5d6825d1b5e36921b5c03300be107c394872f19b2141c64082d7180659d44d8836b1b2613044fe8c4909ae136c26e8cc7063a09c4077838908f21fac3fa87ad0ed61d2c0f6897d0512066440b441f8066017c6ba803300be272434d841f0e4221240bb8a9a90932e0c38ec5fd065a382404487670f16509220fc69b0066017c0bb841e8d3700ccaac805f136227f41b589cd0d361c8462b8c8d098a24a404b88488d3732ac6458529098a15444068763289605dc54c447b86ca030c23d436b818652f434d844b286a0eb41b5469ba97a18e414d81d70b4f1774342447b8c7a546c38e441f992a32ac54c8b810a5204421b5c0470b4900ce019805f06d61ca43988bef1802173c43e84c1018605dc5358d45011203b407d8d0720ee132c5f2436b80be00cc39887290692030c0bb841f08f614146a280fb12860dac50781f305ca417a1b5c0fb0e520d241b5825d14b62dd46fb8b67028a534407684db04e21d847f0822f0f5911ee1a48ac318fe2eac66b82d71149107e0bb80c30682173c5618cd70a0a1304a6c80ed1b061d9426b87ef08f211ec1c48699198a281438341f381de29f2019c033179e017c5ec85290e4a2f542e78b4b022205dc52f41118a0e3562019c033018605dc02f85a71a8a141407d81f30222325c60b8529083d07ce5268a9b14fe29bc0f786f10a520d5c192827101de13046cb88ff0aa104466dd87610ec620340f98b830222022426d890886e71bc41ab81ef06e5169e51585071aa6353c70487910ec632a440681f38a5207c626085508223051462b8b8318420d3c0f7832b26b500ce0bb80c300be173c51585051aa637340a2834f0982374c6a382d31a5e512c13880eb064e559426b84db0a521d843b287ad0fde07c40f98caf1b1211e408881070d360e240198c8d0b4e17ba6e9cd95297a440c44a83ad100d351e6a38c209b9b314c6e5c72518ad36ee7048e1516b136ceb368a7e9b5f376c16b8c809b271ca439784c11b2636960bb8ac49b271544397872919020b5c190834910261f0c6c8c26106dd360e2838d7f120a1854a3992e70d3213042a8880d0ec61fb4a6c8a7d154e03bcad44d7f9bee2b0a6bacbd70e422f626acc0891211354e54b87251535353e5bf87251705351e3928c1c9a8b3654a5e91030c1a350614d911490930ca413882d3069e1a740778d41051a07b40f7879b1706212419f93a50dfd3506377869d05a609c407784e086e70cac0a2827106e528ae6498725192d28a6b2381ada97a1aac012403f835a010c01f855a928300d44a04a23a2824acc31c844a8c474c743114a1dab2225fc9924a1b8d421a9c1c1494986b607d41998949044248a418c441b8c5a50d20d0c039006e106c0d04a178a7a363a4a9c9530379285601d83988eb71d6c3ae87ed101e4fa42a845ef874e3dac2f74a119df2376411045ef874e14eca1a8a05107e17ba505c1b9278a5162328c5e90b7619ec3284953acf6254a504d2e91795254e8b681c7239d251e25684a7265a251a2d4c00d12a5102e37a85a8832b20b408b88b508160652503c5912ae128161d3880693ff30cc3958c30866b0cd488b916f038e4752369c6c10da527b6abb822492c32584b1781e113d921be2a3886f19861c84662424d89ce139412646d38d8e1b4c4ff469587e628141fd44fb89f61a52502c03b2cbd27fe44a8704908f4c549878139026e3b22335c561108d197e32f931685230d6c0fa8333252a275414886208cbf1964926865f24a9196632c866b249d1de60a6877893fb14ec26585e1074e1a0c34295db0c72075a4fccaeb0e422ba24fbcd45210d27d65f2872117c527ce3958c8093df4f4c95549ed83923c2a4f4c3fb07ea018c1cc49e3a0ee3d3409390e693bf3c6c78581cd1e9d17be2f7865093b3109c375494d89ce25349d484a693ab08942ce821e93a72ba43958ae68d2b119c34a9391004925fe1948327153124a665589cd1536145c4bf96490ec61a74494880d09ae15424e8c27101d657124e6cc210e42307a4e4cc950e42325a4e3c3db079e3cd24dec86b0a4a00924dcc4c5053126de260854893671304077855105121d2c409493d808e24f2078c259060a217436280f0936326c439887290e5e33b24d8c9b10e421c9465349b199521cac65540f1ac0e03c41bb49ad952e375c65349ab9536375c655497792ee32324d2cc4d0712312a4cbc6a9132e35224d1c3f300760fea4cfc6830d0226662eb81d6932f552c975499585360eb497949918d561774376498ba65a4baa4c4c1a30c3d261e44a8d948b3f17242de83fa808f0e442cf8046930b0d341a38b0c9307182c739497f98424e7c54d497d98924e7c562497b8932088a439c1f510e50e36265838c8b9f51e429d88d52c0e241427386a103f20a6c36385d7075a173ca0084b092f30c8c1908ac4871b14ec1d385e1071a0bca4bbc721191525ce21e849692e30534a89496d8806111c6e4861e92d70b3c15e496987f60fd42ca839892cb1bd40fa896492c33ca48be81cb2359257e31e94a092bb04344da495b8e5e33524acc5230d8e168a4a9c27b0ada4b2a4a6c4e722bd182e30e860b004910de2198d41086d0a4e15786d3054d) (q (ReplayFast.packedGroup 6 0x114c6308c290e8a12fa023c9fd297a011c4cf86390b4924f629482990aa2040c086880b151649ac7138d611822029c49e4d7f85b20b1a6acc3570de2585a6a7c19b205d083612d820c9a8b38545ae4d2f82fa2cc2683c183156133e61d384cb0bc24b9c6c6955e972b060c5614b858fc64e125a5c4c5149d2d265db944b14cd2b1e26594809437060c5354a159c12290a509c6111ce527de0c18a4493a329747048b48937f0cdc3548d9528e638dc17183052a0126f6350802493470eb436384b0930b2a247048b7092ff2a347048b7492fb114c22b8cc4837f06fcb2b495b958e3824518494395b2382452245cf95aa3824520436b95b21e445a1416f82de4b0a019c5cf06d600cc39887290e5e3354a158cd890fb1cc44ad47d985ae32ba019c033106a0dac2e78033285621f43ec85050e522fbc61a8ab104c22372369c3410da516a600485a88b9f10342e74623a686188a32cc6710cb10a8e19389d0800b0a8c00248db8996236a43ac35310e924e64d892da92670c744bf492f8696261244cd473113120061f1880092530b3c67c49198976449a243c2d9090d21d608989188b43064c2d040f18a5e37ea019c5cf06d600cc2a787290e62335c07884ad00be2e546348de5165a0c7c16b810d195e2ab22f7ccb308b2335a2e7c03308ae114c1b585470e521cbc2f7887528562f9466387d90b9e20d40c545cfa85630ac16e834902ee173c5538b8f115f0974507487597c23314661834901e212b45c58c5f1bca097416b8ddb154517be1d384cb10ea0dac484803308d222bc26583a70e52152c22b89b1168613642f78577188e029c5618ffb2895247e12e88dc9213132c445805f11ff030c2f7d4350bde170c48b48af86920d341a58aea914b0d1c5c2487d86920d345f7436b80660dac43e88a519061164649942b13912296019887d06d6114c22b8c8b191250ac3908c8c90fb132c43e836b136211a629d83a70996576c36288db1c3a4e0c48b84692956019c3218945134602ec010488b899621f61d388758bc251b41f98a151093166c34246cb86b21b2a1d5c0eb2d150dae1d5836b106b064c2eb891e86d70dac7f247d9a97a3654881860d032213a414d94ec8e87029c6a246cb874e14ec935884f02d2059c0538103286a20fc316949309611a560538103140a1b2a1b9c7430fb10dae1d5836b06e62f3c64b83570de2173c5bc81ef0b9e2de406181771a8a2a446268c17028a58ac19595ae86e70eac1b5803308a6173c06181771a8a18cc5e68c8d18962a3c5bb8373182918ce29f83a709961784224888b290116ce35494bd1b2a1b8c363819087570dac515836b00660eac2a3845308ae32240c5857789960e9c6f288670d2a519436780d1122d13666ca9103049a4c84a5043f988ae05dc54b43ab945614fc22984571912030c1d385ef286a11242e184cb125d0dae02f85770066096417d83ab1926114c1b58c888757096417d845908ae320c1b5c4ad099618ca019c36b07f21ca439787310066300ca158bfe80670fe4398872906d600cc26c8aeb17de3004295850709821544406880f0ec61f7c3f6875d29b229ac6f293f3032651ac43386990bea175c5dd8a1305ba03bc5f2814309960eac41a44d987f21cc41b5803304b20d1428284d9109221ac0c984c10a560a642a8810d101a2f9c52e44d9a8562b9a1fcc36b00662f3c56e8507177a0d444db436b80660dac394872f07f2136466c8b4509821cbc394850706920a640868c8089b30fe41a487310e5e1364a158cd518fa141c4db44d9a8562d0222fc34904c206c4499836e87f31cc439484c107f2117c26c85050a560d2414c85510206202c9358169014e3f9449c819289b3335c283852b069235fc26085230aa2440c4098c470f860b7418e8d9088bf2cc45a18507098221d42a884d909ae16cc22f8a451bca22bc9f945b3870e0e242d98b2690eb0d2440688130ec61f0ca6c8a4528d6519c57e8ad905ba0c7445943f987f250ac1a485051093130429582990aa204344068be71511107e2f095d887f3151c20f834916120b5c42487bb01e20fe456a48498ec61e64a6c8a411bca51ac34c88a115f10fe618f88b286d700cc1b5955907f224b4260835505320434402cc570eb71c8462a43f986d6556401983f904b20d1442e89b70eb51fae26082988eb73154395863d13410fe658c872b28562c5a1b5c36b0a560fe43ad87eb1456141426085511016203493587631ac2029c6a28c1728962a446f281930c72286a3f5c36b07f21d6c39283551092379435386a109820544283852b05321544081810d101649ac6b080a71512064c14d855f8d8e157a3adc355192e141c2608299021a315a365c53b074e50d441f81010961163e7048b8287f30dac1aa850507f226dc62643f986aa21d41fc44ad8d4e163a1fcc4c10a560a642a8810d101a1d8c0788db286d700cc58885070eb650f458d8725162e13042a8880d101e1d8c3f6875d0d961fac577836b161e03bc4338193099617841d586c7095a0fe408194f08eb700cc58885070a7a2bfc362885d04b20bec2608fe51bca4fcc402946b10ce1a6435386a10d1e2bbc4de81e30b7603bc16980970eb6251c0a184cb0dbe01cc4fb8b0e909300cc7f247eb87121b2c577836b01de379434c84808d9751cca3595de8d3717d4a7b45778a8e) (ReplayFast.packedGroup 6 0x1b2c5f0497d930e2edc6a88bc692b700cc2628047137e256c5dd84c102fa2bac5e5852b1aa1256e01984c5137e011c445853902fa060c26085290a0e256c2a8845315be2efc3a284bf1761256e405880d24d61d8c4e8948512b5131602384c5118f1fac601872b18011fae390872517fd13160238033118e286c28387eb19f22f9422984c509b205f44fc47eb9806141c0be89f9179614ac1a8810d0d365a2c4fa80eb09961fac5dd48c78066011c39088c7030629a2463c5290e4200cc0238507118e33e45a993f713ea3824229968e918f1c84283817d13f22f241ac9485021a1dbc34d876313ea512c2658bb90fd70b8c0cb44d98a561544405926b1411011e282804686d717ec9bf410b9ace38245d64047806635dc1b58047021600cc4638d2f06aa1fac29584c10bde132c1d384d9186a354463647eb89821faa463c10b06d600cc4638d06921304344d748c78216011c1b588c7006605f4598852b111626fc4dc8d511869231e262888b19651fae14c810d18d90dae0198d77118e011c08580330fd624241b5817d13ed0dae0a8897d130e05f41b54987a206139427382e3297a1aa419b89871c6e1b1c18286e5132e16fc258497d8982268a484c45712fa24245a149a3866e05f426bcafd161a03b470a83271c4e0b4c138876509ae32bcaad87ef08f2040c34c83890e0e2c9c27389da8fd700cc02388c702160d545b58d2d0fd613044d14d2d92fa132c1d384d893470d5419b82990206043488184e509ce52f41aa89a30d292dae4638047021600cc696857706aa1fae3f5810d16d515de22b897d0aee2b0a696c35518b313045cac52b172a115c6238c7f01d612fa5cac52b0532389c0868c12918f00cc6bb8033008e05f4085888b0a722e545938ad908a6060c5228089118d2e561aa852b098214e44df8337172a2dac086869b1aa230aa5cac52b0d2a4ba4086876f0d361d8ca258c2a96d7060c546469582a214ac5ba897f0ec20444935845302d2059c34a8c6296bb0a6c340454981da26ba023c10b0066011c2a48d77159f335c3958cd88a93011c085803329c633640c18ab11a5e14ac45e8c6c808f042c0198d77008e15240be89228a9300cc6bb8047021615245674b4b9c1202241094acf959e33b45d6879103062b12567c52b0e562eac0c18ac31c121a963b0926b25d231fa2a4c3551aee15246768c8108ae26da2a4c3330a561cac63f92e9021a1dbc3b188450a920b8c71b8305060e060c49b8ac28a93311c70a8b94808f15240198d770216011c35281ef159e0b8c0c1817d168a29144a185fd065a02243b394b10f161a6410a81992d3d2b3e6bb8acf02fa2d12567cd770d4a060c0be8afd28162912352c17d15b1011e6bb817d168a011c0be8d7715fa27dc586827105a650622a4c03302160d542958d770a9207fc35292e9021a1dbc34d87631c1233e40c18aa68d4b15240ff852b1aee33e46318453098a15444068763030625fa2a4c3551aee1a940238548926f0cbcb458d6701ce021c15595ad04491a965ba810d0d3633e45c7454986aa14ac6bb81830a924ba408687710f4a1a942ffca7d05a617fa352c52b25d21dbc3b18355021a1a6ca2589fd185517fe49b8a7c8a93304c54689fd18c6114c696420d89823542085c20d0a521c94390803302163354260817d0bfe2cb43b88c690eba04346a88c3128d62ab407685488bff05f4596948518d1042e10680330d4a222c29c89bf02fa0d5c378818302162c0c5798acf147603bc19285ff2d01042e26089bf0a52042c566ca731aa22a0a085c4c10a7226fc29480ed1372521425f876f02162d724dcc0ed137e302462c96810eca1d7416f8d5c8d4b00cc0be8721041a00cc59786a52a8e1dc43ae89b90a9e2b3409f82d918d52b360768183155d26e635283570fd51a960868c6a8d37114c4dc420d841a14a4392870d00661a9434d84cb02fa060c1d384d901f6504c566854f16d629045a58b0896d71b2c3b08b6b14f234666a88a8896d738546078b4b81da06c48244acd898214a42a8919710161b2c0d88b088d3700cc352820d0e4a05f40c1869a9347268c4c3469b89821a6c2298c5f15462c8c0d882d9021a58641748cae8d3714a42a8880b101a203c93587630fbe1fb43ae869b290a29044478b228d372a2462f8e1501da0e2460784790d363652447c0ed1b011a9610680330d4a2b3426585290e4a1c843658761111e060c560488f8e4a1c8470a8c4505c631f4a0982d90362223c2a7917e8d4b1c9439086a5159b05f449046a59986114c29484c50aa2202c935948518f9152616c813e841b00cc0c180331a3226fc07d833706ae14a40be888b0a7257ac10686a50a92114c2a78a390e8a29c425f8a808a9306f40cd8a3314e229b426285488d4b292c5178a4916963542106c3570a52504caf586a50112382419587610ece49ac3c5811108a608345789485180d08360f7820c8d4b14a46c886a508a62b34b168b6a8d4b1a940de4d9195922d5c5ad810d00ee03b416c94fe8d4b03ac82881c1208d14e648296070a721a926c4c4c11c4d3466019817d06ae1694614c5290e4233e42608c2914862b5c5928453022130a6294893d08a6154414c880d021a1d8c5458e0916e524f65528b8d2aa631822d2c5290e4227f426080470b4a290c5928afb08a634622d2c529127a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x66caa782f5051130a63f7840e926b0b6449a4a6388f20bb4531491981de24625f7c4191d752fae3f687630976141c23280ed0ade511c5e0c41308f12efe25d959c842309a41084bad97864ba4571495b901a1d8c70a895b15f92dae63f8e3d168521963168864943731cc3958c7093eb18b488a4529817e01e406a4119901a286c4fa4033823200cc5b594290a521ca4397873119b22b1c66b4b85869a0d1c6364acd85ba2b325b5c119006650a4294872915620c8426094d90ec249ac5b58b3106c20304a7a8c6d02061f625b5c52b25d231b2294c03328520464294863b14552d5e70a8c16959b0b5c6044ac9863e0c84528452982fa00cc1ad81191aee14a45988e37134b30d456f8c6c8a530464019835b134a14a43928e37165a30c41068c689503130456649f39476385457944d78336083a1fccd4514a1046654089f3134a00cc22b94290a8e135c578854f08a60d84060817729ea040c564892102321ca41fc8c5319120cac6578a0505a6440c60e4af180be24e2540c9f3134a135c01983610a0e0304a7a817702064a9c56489211502046439885fb0b1e2a6c3b38089170a044208cc11919512b260fa952295031ca4294872502222a5a4f9c17d09ad23e647c8b830e5e2eb247cc7290e422e022d4c2d311f104662608ac318fe0c7c3ec4117a9ea045c08c814f029625bc2d48194924324845c1873117552486394872516fd15de44c872f1589157e39289f289af00cca148a8102a2135c28380330a8e157c4d289b3127214ac6f286a712421ca426085770aa124862838920934b00cc31dc6411591157e54084d7101649ac2af89b30a564ba431d8731145918ee29592e91b9628b22afca8109ae00cc2af8ac71259157e405926b006614ac97489a506961ca4397926702d2040c0538c81032618ec2af49a5901649ac29592e9006620343f68c570e423154a3581931bca301431d8699098203bc74e89a508f92bb619f81f5012e2752570d3ef0ab52b26062940e958f064c31d85d70d052a0626b8fe4936726cc3948731168526ce58b8725163524b649687290e5e2d12490c92108ae07c2490c507098215442298c890a76132c26c83a72bb613d244cca990e422a6a369c6411d39163e2c78a9a8b4b3824a6c8b828a932e0c6fb8a5a89af060c26b44d9818a50d226bc03306b613646bb8e370b4a152444c833706ea135c52087251489135e28386d31686115c26b46d3859a141c294872509822be45848e27064e272c2298caf15aa2c8c08186d31c3922664908b448a930d6c71b8d770a56152444c8725150122662958a7909823462445cac50e4a2b022a4c52b06b638dc6bb850711160cdc1ba82cd0a9231641a88c7f1132304a2a4c52b06b21c944d98549181d24260768908936714ac075944b0ec21d94935875d25d23584aa380a7020635745638c5e911714ac1ad8e371aee222c6768c491133115c6c4488b8a5638dc3928c4528961d849358695a5d231f22d2c03306b638dc6bb84d90a0e169434a8a43148a28cc19b88990a525334af58a2f01f628d41668325033613040778271136640e422984cb14711a562d2803306b638dc6bb84d90a0e2b2419b8899299a0b3434a8afd15b2272c58646958a0e00cc44c86a50eca1d743b0869515da03b46c0888b15e11a563788033028a0c9c07586951aba222c5804ac9828a0d6c71b8d77168a2bec378832728961d84585869586a609c43d681ed28591696019835b1c6e35dc26c852b0b4a1a54540ca7d0982276e6a88a8c8d2b14ac1ad8e371aee141c5408337113253344cb82cd0ec249ac9748c130d2a2dd417789da950314ac1ad8e371aee3124a25876124d64ba464049db833655922d2c03306b638dc26c850706b216944ed833711325334af580fb059a2a04536810d0d36222c5384a81806622645648a8115bf14ac1064a818a56141c525819b098203bc2a8903908a62a02564c52b1016203c935875d25d2292c0cd84c101de40e46ae8a8189962a024edc52b06b638dc53d820d151516961ac852b00660d6c71b85a5066e533416689db1592152608684c10a912b26019889916ae0444229888b180d276ea25876124d6358405389da9437202c406926b0ec64ba470a8e0916ad16961ac85071852141c1ac85a49413202c406926b0ec64ba470a8c1093ef38547048b6489af130426b49f58ec61a924edc641281d274608683510a9126e62958e270aa259dc60749a390162034935876325d225fa491d2771c9617d430d84511ca639fc0a780bd04ad1a9670a8e0915911366019835b0df635dc26c87210e56248c71b8c47158614ac352944a89b300cc39084f91aee141c4d18a4514fa14ac26c8a5b151a4ba4086835106fa1dbc34d86b1108a2a9c6fa85e1099657624d1c72109f235dc4d18afd09b2502c56c49a389f235dc283852b09b2265c3b0926b25d22dd4a058c12932f38547048b6692fb04341a883aa92b7202c406926b0ec64ba470a8c1289b30d6c0cec1f52859011e1a781b1033900ce0198d77008d1316283852b0aa2202c406926b0ec64ba44e84047808e00cc2628bef0e421c942948bed17d626fc5d984c102fa2b846a88bc0898b011c01984c512b625f460084570982141c0be84d915d525f6392818312fa05f4573497d94ce1304294897d16a20444b1584530ec2) (q (ReplayFast.packedGroup 6 0xcc0c1811928d634cc496810f028e12ec47c96650a0e0bdc6558c570dde0cb42fe83511c7a0a643b787890c762f6423287b30822509217bc72106b2374c62a41198066008c085818305ee141c270819327e6379456385f50d32135c08c8c2117b203bc2ffc3551319135e5658aef15ba0c94ae781ef0fe21e2c9b084d6823315b4283810f06b2161c34d876f0fda573c08c8c1489c300cc011810b03060bdc47c892d139a13844ce8caa89c3161c3b8875d139a0b7c0778bbe85ef20d469942c383de13820b7c25b0226420a085c0230066042c0be9441058605bc17b91030bfe2a6c53f86b5022649f43a388550d4917fe2ff858f18ae1d8408987f71226030c3da45ff8976141c3788beb0ff220342a885ff1c1206ee3b087650fde06ea352d5f9018627d22ffcb690d6a044c6d342f782de00cc011810b02fa510417b8a9b14de29fc35a811310ea1ea43fd8da685ef12ec2838dbb0ec620342a887650fde1d9c3c5876108ca03b40dd84790de20bdc1768415082e2e0c610819b042905be0198023021605f41619441193e2a4c5bd8e090ec2213c2ff8d952206183430084e7189e0d4c06191150c5a18e414d87110d6205ba2ffc0330046042c0be8a9316f6141c60c89cb189d0b0ea20850711f222646998089065612ec0ac87610eca1d8c3f7880d0aa20b0c65584e38dde06ea161c8f90976141c044832b02b21d8c40685510eca1fbc3b086f1037705140dd420d8336055616f90308217008c0858fe48233178434192e70c1a0a6a085c0332cca042c08c89bf02aa12ec2ff8943161a2bf43b281130eba16a20aad665167231d41068c3c823300cc4df815509760b0c08c8a351466044c43a840f8eb216a208cc4bb0de2141c0a286a502321d943b585510fde1194076840e858712ec2838147021e0d642c382990ede1dc43bb87630fda1d1c1618e0909c629b435a8da689c71bc423280ef081f103c27142c38332292456f8a4a8333161c5f5876e82ab141c0aa8a3d15a22c144e58af482ab35140aa84c11ace141c2a8819914ea3544542419988a60d640a386f10a0e382419587610eca1dac935884f0fde551c58f8e9d25ce103c31d862d0c72138c5d687110322118c0f786b10d420b0c34b415596be2b7c5b6410b80660664b328507021624f419884f905c638dc182834512fe2b645a28a4515d617f404481ef29621a640aa497f8a0e043c6cb869b0ede1d8c422897f1c122b145538df525ce1a64a80497f971e3a7497388cd2a0124f62ff8ad9168a29144a1832d0bfa02243b3878b0c76509457545ff8a0e043c49e876f0ee21d8c3d2899712fe18ec2ff8a6a927b18ec6cb410b96722e8455c808902161d8493588c518e9066639096650a0e26ac25d8a150aa2114c4fb84f905c638dc1828345127a2b5c5218b2513f2022474e92e703de17d4466815586560cc4b4f82ab0332039c0aa87670f16085249ec5871b9624f43ba86b529fa3a724fbc5070e4236cc3b089f7148629ec54586b506f92856405880d24d61d8c2c38a1515ad26ae5cf8b37156e38243b0926b118a31ca3dac39b100d008e29c802302ee1ed2429c69d2b9d1ed64298033004605f469994411132141c0a28cab0dde12ec6f189ab08ca03b43b0876518521ed26f1c551101a1d8c4d548538066008c0be8d33288205dc44c87210976141c6f1855108a6322c74e862d10a631526f1cbeb101934ce3f08c9c91c7044c471419d82262242011c5390066141c0ce80231a66060c4968cab021e0d642c3869b0eea322c42c8e9d0c5a3766afc8c549a67060c64e4023833a00cc2a38d33031600ccb3285070c7637645a28ac51902300c6cb810f06a22f6c3b8869b18921d1c66382e30bc23a7446680230dc93766019863b023e141c6ec8ae91616290c1ab86b50226224457d82e31bc6114c5928e9d0c5a214eafc8beb10a5378e16c90bc9bb30d646e58dd38d6a264a6e5c5870ede2fac5454db3a4d61e842c38b0b10ea2bea6d2c77510b257e2699d6650a0e327455b8ce5166e0d64639810d25d21a6c3b7877519721d8c42c85e11d3a38543168c3b0e220b8c35887dd919a1b920cec0332cca1c843ee8d33030624b46d2834506aa06745ec4da58e42043c0a384bb067e1bbc2838da90d360a643b787710eee32343f68747012e4b9c74e85f50c2211940248da70536138c61086b1081e1a8c96180e7296d34ce0c18c9e8fbb18ec39087dd0a8e062c25d87212cca141c1998da50aa2114c6d98a45161a2c9c0898e9d25ce18e430881f911c62bf417188cd04ee0aac07382d91a65238e16988e29b67114c0878d970ede1dc43b187a51bae29ac5468aa706aa178474e85ff05c6233447686e48bff0d542ff4daf86a2315a4adc5510532256c1a88a8c9b4b202c406926b0ec6365c6eb8a449b2f4ba4b0f8da88fbb599455c8b39117a31d22dec3430a4618f43ee92a1264e1a2c0c885bd0d05364e1328a569b23298c520412186ca1bd40fa927701820acc090825083fb0da47f24083810607f473182b29b132e043958b7e9acf03b40778a749a8b141c405811924d628f44628a84926b0d3c49a4d2d86721bd43548d952c0e18244b34d198206030c1594d0794d21cac5334a63828a1194a68856f01da298a67cca411c2a2be2659cab71c2a30ea570c08708262b8262cc31d04ce) (ReplayFast.packedGroup 6 0xc3ea88030d760b5c22f400387424c2c00180ab00560db412241f1804600cc0f884239ae207f20f8c72f0e5207c4672441185ba269a0f8c72906d215dc19084bb0e5e3204090c2d713b9008e01181770331008e0f8819900660484011872508ae141c2088da30d62108c549852709763a9c53f442388ae141c2e784c48823141c26094412d1e163a011c12103e206640118033152e326c5bf85271c121d843fb80c30822368c15986b1020649f2090c12103e20664011803308ee115c392850708462a6c5498da30a4e12ec53f86b11d4d108e2118507098251043bb828688ef04840f88199004600cc54b8c9b0822108e1b28424882312ec29381450a0e32a4378846501da2fac4068551037706ec2b7841708222092090c1f10046141c01988830a4e12ec18c81211b1238243b087650ec61fbc406855108ae138c6534319952e1cac54c4121833207c401185471272368c3588033110612ec29385070632115c3958551153231544058e2702261e8460f81211afe2f5a18cc19903e2008c2a389391b461ac4019888318a6044c4d687610fee369a15ac7f724f907c60be8199804606640f882b508ee379434c850700660c6458b8b1308ae149c25d855128d620343f58aee8633008c0cc81f1056a11dc9f98de50b3217d41a1852302921bd428380330a56134431285ed0bd617a42d484570d6e12ec08785510532202c40683450fee1f7c38b83190d62124426f8423010e03742ad46b7a8d6306456f8c4e8b531bd464d84bb021e15049b587150a020d1435884631b6d13460cc81f112060ad60f881990046141c01981831106226c25d810f056a115c395829906aa10069538bd6856b008c0cc81f10306226c0a380331106043c25d85270a0e329c4d486ef09a22dfc1968c531c7a0d443b787710d361d743a392a717aa07bc232927d12261cf468786b7056a100401544d1804606640f88183113600cc441810f0976149c283833f023e314c71e83510ee20a643d28541254e025c5ea827b86a20b640d889351b1e26bc84e90971f0609bc07382e5082e232c92b909883e30664011854704f607c40c544c596f61e4448541f18a0e00cc49b81f1098a115c2688a3d0a4e12ec2a88a351016203c23281130fee1d7424885a90d6228cc3f984e52205134622b850709a2173e29384bb0eed13465688791254e2b8a262c50714822b5459a85cf23c6252419584bb0ece1d943c587ef254e2b9c23280ed08f21054a1241f1926e141c0f884bb021e134422b829906aa4a9c26244d183e214ac49b89190ede1d8c4c283510a8221ec4c941f1806624dc1af84d108ae38dc29585071a8a07c2268c52b156a2e7470484d10ec1252625d85270a0e1544405880d0ec61fb46c8493786be109244dcb170e562c6213dc023033209ec7f248839136327213dc03304f612ec2938507127a220c49b8763101a154422b8a4116822be44718b08926f33e43958afb2896290a441c4bb0a4e141c0878937110524f61af8e36926f149c22b89190ee21e943b787630a0e24dc95382d9021e2d242a087f30d620b1a49bca891c2a303a48cd2e91b520d544dd4883853215441aa835111061cac5458a0909f22f22441cbc7151213e44dc427b86be19342838e370aea4d7c13d464d966a1cac59b45758a564ba450d427b91061cac6594199804600cc13d81990a46379434c85751232060c654910308ae193248cc033004609ec0cc85751bca1a6429185070e4a060c4d9858722061dbc60e87eb8fda573a326c919184115d60c1828689a349ac9748c70833300cc01184c12cca134422b857503322d0c520864d08ca2fac08986b50ff212420ccc03300461304268803308ae15d408784c12cca06645618c7f0f4703b41a886468f3f03aca874199821e0d640cc8a890afb1ad4a6e4575898259942be8ce3156a0d642ba80ed0eb30434323c2d9135d1346b3285070c8e13443ac8a450eef1544405880d0ec61fb453147598a0e1c945208beb26a91936584872516191346283810f0aa20a64405835906a249ac62b84d109f2365a323d6650aa2202c9358575118a15f22bacc710e4a31d213dc5471272060c492803301d2043c25d966504f6191c22b82910aea2dacaa88baa8c8f141c2a8829906b2268a2bac7210b0e55445d4427b924a00cc074810f09765994283827b0aea115c1488547127238dc1a28da90ede21143b18307060a0b8c199810f0a0e24dc5f58cec8aeb151c49c8575124909ee492810f0976151c49c850709a2115c13d875905232b0c3908ac084f70ccc1ad80c503ea4aa4148879f0c8e1934049929d259635a47b580150632252413d85650c411d6625d85070eb22e541aa8c008eb31fac3908bdb188915d614c83451c6e134614c835912b503a626885748047008c6b880e889c30ccca73437384e224d2074c023254e00cc01184e10eb212ec293818309ae4a6c99386a5068a1ac41cd84930ffe1ddc3d58da915fe35fc56e402b827e050401580e900a60dcc1d0475983062c4c627810d0a0e0d4434d8c850eb218fc74e475983062c4c08688c50ee21e945e893270d6235fa352d3270c7a150493282530bba1a0a270c0230a8e538c0c544d78226043c57f42f78a5625f2139c11302331ad493e410b83de09c4192819b126a096c13987a28047042c0bb810b0046))) (q (ReplayFast.packedGroup 6 0x568c2488113098a2abc3958022898b124ca7189fe89270b4c22f44918066000c00b82f70976568c211848d98122a0c23bc2df08bf1e7c70a42f786be38dc17b4457950228ea211c113021e2c0a17bcccb18ca2aa459482f718590fe607680ef14e50a66a7180168047538c55640178006005c0118cd705321cc464b42998046000c00b8033199a31b456782991a5d0dee19382d3195d0a662328505022612ec29392e906a22b7c3b88299132630d43a385ef0d62440c6ca82e30d52123c27384e50dca0e6c96186b91289008e00b800300461ca4515402382fa005c001803300461c945968c6906b2374a0fec58702f34d7cb1540238e4a332200bc5050046000c0fe80170a4623545cc8343254217d43838699006633341bd81792206325c61a82dd01de573c3f887f50f161d2c62c437b8046000c598801703fa148c88189a483fb000c0118cd90e5e325c0c180168047005c0fe946b002e05dc00b81fd0a460d0c38386990006008c25d837b15e62c0cae788750f561fd21bdc10f0b0e0d64a4c857d1811008e3948017000600cc01141fd8e52005c00181831391008e0c18c8e802f005c00180330e52333455884bb0642048463640178a0a008c2938017000607f40be89c9192e2a44a398b79189a58ac08986b5056b0ad43b041fd8046005c001817d192e305c0fe87610f4221d462641fd96ae2a42011c017000600cc0be8c8e802f14140018023002e2c4459889bf0e422cba00bc023002e12ec001810f03fa26fc6268465192e0d4435a8db683fb008c00b80332cca000c4e484f903fa33646cb876f0ec6375c55841fd821e161c390877117da31ac3d280f18d6a35fa011c0170006008c59889f315e61d843d088751605008e019966500062a040018017004612ec019966501e230d407584bf18d903c62c3876f0ec614e4b1583f88047008c5588721155d008e08784bb004633644548c3480470d6439096891865005e0199665000633345548b290e42332c26080ed18ca231425f876f185a1d8ca39962b1721000e0fe817703fa00cc0118003002e03c413dd3f31bca166435085410c6a187c36840f18046000c019801703fa1cbc398837b0976149c1b4850716825974078810f0ee249ac3d287b9254e15045ff8a2d023e0b5c0f88ba9067e025c13d437b99c22cd4a358c3915be31c20fec0330046000c00b87310e5e07f41b28da30d620dec293842308ae34b4881845f130a536416b83470226295c93e831f0ffe1f0cb46445f8976149c3b087f71a32030c3da849288af12ec398872f158231f419081208847149c6d186b10a0e108c22b8a791512044c3e287a90ff649f222bc4bb06ca141c19092a7084a346445287d908a7303c5e3891f16e1108e5608c4518fa0d1c0ce437b8066008c001801703fa368c35883650e621cbc6708ab518e2229416b837b1a5a58545ce437b956a141c61c8d19112107f60fe802281570b5c4ae40178e621ca41b48547050e24e425d80170a46440c62382dd01de28640bb89b2802f12ec29383690a8e24e43988729158634144d98017188e440c6ca846529b2030c3b09115100e1fdc1cd88f50c45005e39487310976512c3b2875d0822044c63f40038006005c2de80aa84830b7418e836e8157005c2118022805735c40c54017802e05dc00b800300461ca4283803306f6149c25d802b04820ac405591030d523654306967508ae296c5358a8d063e097406182d708a61f041b7445786d216943b087f70186114e2739115100e0a6c1cd92c30d62119424640ab85c2114c06180aa88a7296c5358a7d03e21eec3c487ed08ca03bc23c8415082e508a055c9970eca1d8c3ae87bb015610440818113105a0d1446e8b7504ba2f2a055cb6703e22eea015c0330046000c00b837b0976149c39485070aa2203440987630f8600ac15883690a0e16942a48a8d015629aa015c0330046000c00b837b0a4e00aa1bdc72915720ac45fb88ab0a722e8412e82e11bb50ac606086412a6a3a74b2d4111807a59c200bc003106a00cc00180230e52141c08884530482005c158965d148a2b64593837b0da62baa1bdc3491ba209742fa88dd1b2a2bf2158c3690ede1d8c15885a50c7629aa158d26b0f721dbc3b183690b4a2a340558a5a802f0dec55c80171741090629c8002822300ccb3280230e52141c1208111097603c42a887fd12850446b328ab902222e82120c0332cca000c011802b8e621ca46c14003800635c401540ab85ae07c2015c00300461cbc019802b0a96153c114824105622b5c0559327254e1a943588ae916160e6c0f881130f82124a158c03300461cbc001802b045209042a7854b2cba043c3b88747048b4c9c358849307361a92120cb37173e4a9c5fa8c7305ae371c93681f08057141c114802b0a4e12ec078855115ae204c18f87c301562c2c1a3968c83e30c7c1a488b281570b5c585402b8a0e2cdc5cf834b005618fc74e8c731972043434d402b966e2fd412e863d264e150435282b118e6450416b810d0482426c11f90ec8007008c01981f10e521cbc672800302ee2d12001c3690e5e1ca4283834b2cba03c493584530f72331c00188f9063e0b841b7825d1d3a190460140038e521cbc663965d24d61ee43b887470eba1dcc3c9810f0976289c74e92e71226369c31686390c82075c2da8c030d0e) (q (ReplayFast.packedGroup 6 0xc9462882d3290a1dbc3b182c5152a03ac1018a21040a054a162d4850ede1e6413882d31bca1a64aea426f84de35b20f3c0a903ce2df4569818306be29540768b6f058a09645cd42c5821a0d4429784b90c8d079e162893d03cd0b160f380a9058a2f4c262864f19211316054946b0d0d0b160f38571015232443c8946b1529080600a80092a19079e100800b03cd080600580a90402147c3798a9502920d0c04c8d6d0a82100c21988df0a01080605482010517002c5be4201840202a4145800b18350a2e0058151192217ec11dc5ef1c121d9c3c58210840302a4262800b152902a611d82c5199e2e8c26a82011676147c26f8c7705ae05dc55d8ce9069a1bc413880a90d3508061628c7709aa08ec667851f174633a42988147069a1bc418f82d725d2440c3b7926b187e1e643dc827104821cf4100828b14421a64af7469b868e0c7c1b782030f75137e8818c3e89ab0b1411d8571199d0b1616284df058a08ec38b8b92858b0b1411d84d50d36565a364c40326da140423384f48d37147cacf95990d361c0226ac6c909aa09ac162823b2a7a1b42101c14504051b46a3a8aab18ce0d1c16b8d8689ab1b24162947504761b44acb851f09aa1da695186038186150c3b444d59d1609ac26a87bb0ec6180c28f95990f1a1dde04380c30eed1e360a980eb2b111dde2a1938d0ed34df431186268c072aac0a286028e97147c1b286f308151b4636887178a3e1b243798717075f030c1d7471786ca102a368c2c504762aac6338be905ae1a6c0f8420381d609c41014603955630bc5668c6701d6090413886028d930b14701469b97ce1eea301c2030f75162628084a10c4d102e2a1840a89ab567c135836f0e4e1a6a205c14b0806030c416850111e220fa13fc5312b29082e3938c7a84071e643b1815702a60a2414684d50416080c13f43af8a7a147c379840326fa189c4b888fb075e0e146e4861f0c06119c2c4840a8c9f1504216c0c50c9d06960d28c0c858b0b1426f82c5068608ec5c9817715a635b429186f3085a09bc5cd442d869636a493587b9085a51ac5a78b610da20902162c27b0d9205dc1628523068635b4379826f02ee25d429187010f7249ac6d486d28e0309ac12087272206310a364c27b0476565a137c0990806027c21b423b84762e8c13786c915750be60a2831f01d60be2364cc77114a1a3e16b961484df08ec1378177167509be291823b069609bc6748c77290a1dbc6f291030f321a644508c3e84df1034a3593f31bca30fc0f1868f0d321434077898d19b508ee11d826f09be2954a3a8e0300be2dbc5cd863585ae1aba312c4b9195d09be11d826f09bf1c9c5d3426f881a51ac0bb8de50f1a2d84569869910ba03bc1a5850d131a2e6a11dc26f04761c9cacf8abf0ed231ea178c50d0842130c17884df15c10bc622a89ce85271ee426d961a847705dc149826f12ea148c0a4826b081a1bcc9f98de50f1a440c0f186a10d9208ea162c727167d08eeac482410f761fb4077850d0a7652ac280823b0e290a4e13789750a4609ac3939103167e310c3808cde84df1c5c3a5805f06ca368c38d86b104d617ec18f86f30eee365419e86a90bd2259c2ce826f16960bc431a82d7254e1892137c6b115662a1c089834705ae12e41b787b90f7a1e843ae82c5027e09bc07382928eef09ac2fd831f0eee14545a582f10c6a2374938477794ee2acc4808a868ed30b5c31a474b86d21c5c0c547198c4a2a1a38bc40d09891c563938cc08e0324746d4403f8686148c9fc803e8da7337c3938cda8da3099412e8ba28d8724143508b5c84af0c3413b82568d6f1e3c02345a184c2152223fc0bf00410b2e2988357022a1ad4afc82cb10ae0bd49d344138a2a05143f687b3082611e423f84b32add1526190854885f31454044966f0eca1e6c3a482cf04e20a2417c8dda8843115421044c59abe131432185a08c8b0d8c36184e528361c6432289108d4b0cbc34e939f2512541a34dd56d18851a1e54a8b7d0f2239720fbc1f727cd18d61358dda8c4b2dbc3c88bc4884b581c1a08d5f084a0ddc182862525ae26f4382462589ce182444a870112221a5a308cb3f18f62e9c7288e088bdf2df40448a948bdb029c99145cf910a11322d4cda51c7916962ee86110d09165e14d899e8b1f564c96786848afb09c44c74549a73e0b6c8a6453989d24fc2283c349059e09c43b481f089bb55fc3b044c59bca15043688634890314341c485f51186120214ac2952aad124690a924307a23d3a246d1a9235a105c7d3445f8b2e0aba208c4c90d8a2802122c1210046000c0c185388243008c00b85bd002e35c400182990066117c293848d09221dc43a384230976091400b4023802e000c019802309ba138c25d85070a7213141b28da30d6210443988321024231a2208c50b097631340898411182e34b45bc8da72a8a58aa29cc87d192a1cac649450795221cc455644e3991e1cc466444dd898a35c400b44d185ae0984a278d7e882338543b2875d0926104462644c580463f92248d65d09b91236597872f1621117e665872f191d115e087845e8047008c00b8003006605f428284910a4e12ec49e845708461234076849315e60d444d782cd0acd12465548b290a56130463282d91652274463242f79afe4ec4023402382fa005c1af8e370066000c00b82f70976) (ReplayFast.packedGroup 6 0x3766288c1b05a600fc1a08177012e148c2ad8b1501ce240c652857d0a62326425f89590a7612cc2d183ad128d02a601f80a9185e037430a828b14ee0c8428a92e7120a309407694d10d320e2426194310ec9037660682d7176a3a2c61f826501ba283c53b40dd807e1c9c4818c42815300fc1a082dd01521854a3392a10e0a4b9c07d80ef0a061a6409282c51c2a1d943cd87ef0546319c2058c5c815300fc21280a9063a3a2c1a080dd02b61bc43939607199e2fe463b8b3b157603ec077851504e2030ca6881451aae23743b086990f5a1c141178231045a3f8c7ee9343112d037681680a9807e025c2ad8de501ba148c0bb814906ee0d9c4b781ed007e148c1bb8203028e379434c831d1d1602a437887270a621db463b40a9807e148c1bb8203012e156c0738cd3015214344c686d28407080c0ad40a9807e25642918377015233a2162caab1542130c1c4906f0dbe416a145d467007d080e0bb87271675056e6698c4317fa33a459f834904ca05dc48d8abe81530d2c621831d05ba2ff4132836f0f761fb43ef8cd3007e025c2ad80e710ce02a438a84cb1c3a4c6c4a0946481530bc42618480807f02a401f833d28aa00fc05489bf02b600fc0548b7d1b2a51ac31b8b6f14aa51d45d382d729b21d843fb8273173652f40c885d70b6612cc2658dff00ee2e220adc03f015226fc054803f0c6e51ac0ad8c9118ce2aac5c284d882b7080c145808906560b141a9803f2206140c076815b0ec21fdc139832b011202a401f91030a0603b40ad87650eba365430686010d520deca5e84270322175c37286e3059a132cb0a8d5d190d0dee3478c9884e714b4139428b858a0a2c01f946b152a0b5c18f80a9007e51ac1018353220613942738d950c1a1804354837b156652f421381910bae1b8c25984cb1542099c03b836f0f7a1d740a081032c4d0dee16b852d0d6a044c93e87ff0e8e1f0c3d5885503e251ecafc8a65035e2192162c0a9007e440c27484e51b2a17d4a358c51150e37449f88bc48517258c01f4203815200fc88185030c6e51ac6698c7b157e022419580ed02b61d84935820302fa3294acf868e840718dca358abf18f62cfcae5810d0c22337c3a18164834b19041bf401d8c26147c38186a10c32562c41e829b012a007433e419d84ce15220c9c51f0c261c0c350945505f61864292825329be009201fc0a9007e05f4b42819316c22dbc5698b9305a609c408683510a1a067452a828b11220decaad8b890d6212cc20f4193807e05f4101819d081e064c53b8af7058a310a0c9c0a9007e05f4101819d081e03ecb4280ef04e20b4c19284df032658ac3b2879b0349064e1a986f101de09c416995fd066e28fc08695470ede57ac0c9842089bf2afc669850d1395103e07d83370ace35dcaf582cd2a6e047c26f8a770656103a26fc0ef033640521d7d2930545080e054803f2d0a319c0be8b07181a03bc0ce8a8701f63824044876124d617cc63d858718de18ec9358d61014e14c46338bc50d9631742c78389209e3de41198013144641120cec183007f080c5b0803f14aa2df40a28b6f04e20d1c16e831d0a224e7c3b087a1031606745d386f105121eb45cd81ed075e03041b082512a6653d20cec05f1b462e6c358819c840700fc1018c1b181a29dc1a384d985ae135618f962b0ec65a72207cc372c022772101c203007e2a5462885111395080e01f82e504050a2643a81130972103a101c2dd01f603bc133904c834b066c1444193864a1e64a04873c807f02a414f81931bca1a6401f8b7d16c22dbc5c9831d05ba09c4077850d051a1e5c3ce926b0f6e573c5cd817710d62b4ca428ba6807f02a456381770152064c01f8c1b181a2ed457b82d703e204343dc926b034a551c4358c42807f00fc10182e509b1080e9f985f505ba0b9426a820289b32f4c12d91588407080c58a44d59aaa31445e9810d0215131628f86130c3221fc381442181de353a205c4c314490ebe5b08b4f14aa0d242d042039aaa2bda080c0c3105902a6080820319d22e8c0548ca118ee060c0be8abb16760b160bc9484840704045d180a91942060c55d832b1aee336c0be84b91676043c63b81e785b232ba0a9c0c50a761b22080c0a902a604040be8b7c8203054c0be810082332ff40d88c7a8203054c37983af058a02a41018ca518a2054c1d780c103ce05dc54a833d192217ec70480890ec21d9c3fb87e3052e040c08c8c990842321c26584d9074e245c4038100823314b408c43af8152054c0f3820302ee2a545e987911922147c3b44203a54e02a40a98177152a2f4c3c88c91075e1d2a0f3c15302fa054c05486f303ce080c64882c58a3e08ea145c4c306f508ee1b080c10296150c14b84030b12102a101c5fb183605dc11d8a9483cf02a460d832502a62f4c0f781e7192205dc54a814518a209c41a795b505461a641018ca50de21eb43b0939e8407147c6d186190e06181c12941e78f2205dc54a41b3a362469c88741538152079c0a98b7d15a60cdc0d982e3299a2dbc5d38487169d06ce054828a82a7054c0d9835b1c6e080a0d9c1b315ca080ca359103147e147c3c88b2a8367054c10184f90406079ca3591030a3e131416294850ede1dcc3b187932c5606cc53244c597fa2afc3c88cd2858b1c6463342038016054e4b180a903ce329458a83591836)))) (q (q (ReplayFast.packedGroup 6 0x26bc22c82cd1916187c265821686ef0dfc37a833b0461079e29d94168327079c0c9837717721cac390854886ef0ddc0f381932d0a2edc392857117750dde0c9836903ce020c0cc8bb285335a1414c419383ce2ebc39887290e5e2edc5dd8bb9032604820f3c377010614340f384eb29c61c8429581831c6e2f2c5358345117514361bb808303ce13ac14c828d29c6300c198850d2a8e1dbc3b181831c6e0c1c9d585888a1b04345e444eb83ce0a34a7189f883cf0a344638d7713a613ac3958bf30976043c0c18d07065e079c5e344eb851a274c29588c71aee2fd425d810f0306341c3d18bc886ef020c1bb80171a9a0cf46ba437786ee151c286872f031618dc574850d17920b5c086852b02420cec26084eb1369143656e8bbd06a250ac5e8945d13250dde286828d06ed1436292850c8b43185c973840e8b1329a4b158b528acf291c1358a668a932edca718bba8a4b2f546a692ae8a1b000c5e7408382fa020a0cac0031861020e2928083032a143460e85490ae21cac60f450d8a1a14922a4c003182d14360bb850d004514960be8083032a351c0be8083032a005c00e89cc8a47311c3908c4489bf15e481f94c489631c9453e4481ad0a005a229ca7d0e4229ea205cb650e422d9a14ac4cb13b1061e265888881070a540ca808281431aac30f408382ee008c2a280c326fa19241b281010806112447d80830142061cb2a40a1a97a06b4050408386ca04040bb80230a8a030c9be84030892017c0be857100de23ec6b886f50296398c6bc808311e60c6c18c840b11050ad615a94d0881712ec229872b08163152229cc530817044c0f3437f9362147c26f4295832a0a540be801702ee353444c437b88ca523214ac195052a05f44d88017090258fc07694d10ec21d9442787f70eba0dec390837f071a322c6c08c5486ff030c2a1937d0c5a376464e437b82fa26c42a180c30c4e0e6c655837b0fc2244c0898c5686f705f41c68c8d1b02315a1aec35d1c6d06560ca840b06fe0484286840b032a0dea20fc7312209102e0ca841f0e5e102c0018c32883f107c1b28349032a148c0bb851f0e62280c6d8831b032629e42858259187212c42294523883e0654398872f188a14362a280c32a29107e00b841f032a1cc4394872f188e29f426cc29f1891107e00b832106920654394872f189234f4a688b670ec609743dd82e106dd103e04d86172c6a26020cac4d9032a107c286840f06ef1cc41bb450d9ae2107a26fd1031361107e6a6833d8e521cbc60140a18a7e030c31383ad0c1602820cac41f032a0cf46d8840a832b35c439784de8143026c06180a10329137e0bb84df0e622b0226fc3490642137c3988da318fa3384358811309a1137e1b4854715e113660bb802289630b5c08984bb195d125612e8d92883f0a541b4841f13620914240c09b0c2e4b9c5098117072e10d2210c9830049107e1b488f90e5e1ca420f824488270b340f884131901107e06194ef0c5a320416b81f108271adc3dc440f867a36c2205c0232a3a005a1bfc731176d0dee3948bba86ef1cbc5ff42f18e521cbc62442c58e5e311214acd4d002d0a3635491031bca147c011422f828e043424a8165046608bc9fd428ba18a4f1484b42738136185c6a5898084df145c46e42518366443c2e8903f22ca5312126c8ef08d9084613881b11c7a0454a96415984224bbc0ac42318a4209ba105c34b1ac5038607081ed83da271c24841ed87920f541eb8f3883533d3cacd83c31e810386b398f4c81bb01bc08e404380f601e4010403f807e34f402140c781b64c22021c03f06821bcc02180e1029603740fa838101820d844398e7f0352094493b8093029e171c0368895018e0a54272964a81bb03840be803f01c205dc021947301ee550c8818503084a0374126820b2b0e07b48208231278a3294650862f20ad07b6a6b80ed03d9093601f80e102ee010ca399543084a037488185030d5a03dc0739349036e082c8b38ffd049a08c6acf8230849b32446528ca1049a18bc5e9424d994a4d246ca86092206139427386ad0d5251cc12a8c99297a109c44a824d0996321c03b8389271209cc43b92ea849b1b8c2df824c84e712ac25886e10c463784886425584e64cf4afc423183da0c84691836e841704640d8958517a5080e85687af203204bc764411781263932070c043007e0d0437980e1022e07d4a90835b1245045e01f80e10306010ca398d9513d6261c171893d1c6e495c10e811f258e0c141a28d4901ce045c16c92c7023e2a1c5e28c6718ee2c1c63d8c6f04c614c4aa386f1132611947c2876f0d62104a08bd0b91f0e42946b5811683db566455d40dd81ba31420d5c5c30049045e667826317d103de07b826d04c22fe2070c0e1031503de5e9826319410386a358043807e010cb03800b0c2a1b0a054c00901ed010e021803f015207d40c5814b070203041b0887304a2171c08b80e102ea13942d14043815200fc04b855b03ea205c0218aed0355049606284f504a903761058c76815300fc0548c1b19223144169827101ba18541458a95064e03ac48292e70d32321c146838909861e743db847c81bb02a46288c9101ba2f4c0928ca518360b4c1388ca10c5e49a464c8a950a2a03ac19381570ec249aca428b1503da132c47f41ed990e0c9c169815b80ee0602092c425007d) (q (ReplayFast.packedGroup 6 0x12fe1428017013212ec0bb81830a4e0a7c2ad89b301ce12fc6e64285802e02640bb81830156136416e82850b6718ec4d844d98e5e1ca426c841e850b005c25d8527053e156c4d980e70509054e0a98a5a8507169414145a390da2f641a78c5688ff023c23f45678a22533a0f6c4b303d914ae13996288a1f143c429428d86960a3222cc09308b1079e05f81e684ff14ac13f41f783262ed20ccc27d0331061e13e818680071034001408f811e07da07ec0fd01f51506272894c8a1b15044b644958c5606f214ac337001e186496c86070bb60a52203c407276608247904407a2ae179c8eb437b86922ba216dc2db18b10cae9538b52851b0d641aa8bd884af50ac286421384e2541471e4153833629f208ac4950acd02f6062815303ce0c4ca8f40b9993a045462a4085a706171ca5440218dea0d8c93b833901360084b3f896480430ce40fa809b010a116411289d5017a0082055c2130242130410994770b4609f40cc84f90172270c0738257125a02ac146872f0e520d2c1bd832a851b09f40cc85a309f2270c073825728ee24b40558d330a0a0bcc1ac8dae815714aca3b8483051a1cbc39480ab19010a3629584f928ee0a341a88758865751dc12b8ce4851b1d6c62b8927189d095e1b1863f24ba16ca109c28d04fa06640fd92a7136107ee0c180b984fa06642d184f91fc9024619582132cdd02160fd80b9080e024404240bd817a095a2f7c5ef01a65312300c0c51a6d17bea62894f0af1170e4bb872f0e52331a2d1c27d0332168c37480168b4709f40cc93f502fa54f41bf45778aee1ca444c45a1878248d22c4c6db05590ffeb1292be812b034c9ec809507fd154699981b488b307d419c8e8e87ff00ec21942458aca1584366419983320a3412282e3030e064c041845907fe38dc18285510d4623342d9455186625a7caa59501224a1a12275cb0d0e422c2a22cc93d051a0b8c49283550306116410b4425884a31f222cc10f0976142c6d487710e8e1dbc3f68763048a120c2a384651326244ca6780ed0ade1ac41cd869908f2021c37386e5070e133c2ed8837264210d2212c72118fd108632a8ee687ff0cc471b830727550bae37a854126cd06660cc81870326020c175854703160d241ff872f024251dc25d8b0b02260b5c2108e2314851086a3b89c30b42039c56b813f0ebe07c2175c54703160bac1aa83ff8242270c073837b8a0a0bce6d487710eba1dbc3f689930d62120c2a38bbf28660b3434c86e50dce178426742eb8a8e062c0909477125a135c17987f905d50bce090852106761194a3b892d15fe135c241811f1632142437784bb0a4e1fb404c8d6d01ce11e41c3843307fe13c40d887b31b1e36b2175d45d1b4d06660c38193010606647f282910676091425d83551b521dbc3f685211ada0264073850506f64aaa148c4250e62226a0ccc083116d061e0cc8291030e38dc275812085332cdc3908b38830f0a440c381990326020c14c82eb05e614ac1aa893d080a108439088bb18e910865cf8c73082705e4462440590c22ada179c299166e1c8449e8b3885d7060c0cc42918106064c0cc8187051a0bac1488ce10e42338c171835f2922047c3d88c7085d70cc4395872519ca0b8ca7342918522000c59442919a9a193210bc88b0e560a420c3c1990066061c10b824ba97a18042d94247853616ca10bc193098200cc1aa8d771a9a060c29582170e561c8414888bb18fd085e019818306aa35dc6a68505297a14ac44580ed042e18b4123824b10de1a543b8875d1b0231f2125c3551aee00cc6a68ced0c5a060c445852b1a6e1b2c053876102d253443b982eb0f26092c0d88c7c848f35341aa8725048e029c69b886f08b2168c640424786aa14ac0b4876f0ee649ac3b18793101653442a882eb0cf2091a10bc1831116100c295936d05e652a4053886f075a05a43b7926b0ec6202cb15856f0aa2021c22c8ba9080a10820c3c1990326020c10b80331a9a35dc17181831c6e13ac0c384130e4251f42c445b38d021a0c2eb81728b132b5c585825b294d104e5a28a45161a2c9c6eb87650eba223a10bc0331a9a35dc49241998826000c0418217082616240cc85b30e5e332a2d9c6370e5233320ccc199191d16260198413842e104c6a685890e5e1ca42868ce48b13353464e87e10a1b100c4a8863d0a824c9c6af80bf088e1afc1bc85b28827143410b819328ee1624a5e85ef0e5e1ca4a15853b071a15dc207832111f2170c053936d0c4e18b414d84130bba40d424d89908bdf1624a3b942b071a226420794bd0bde029c9b686018c720a6c0b985a68bdf51dcb1f85c386aa14ac50f45b382e619f22d1c505136d162607a838d0a93148443c809913dd14963ca80468a1b085c04194770a1a2c4c3978b368a1b51dca15892c89d70c1c17d93aa835b52f4362886b10ba18c40d680250bba1b8a1bbc5090a16290a10bc1930106085c1bb8c9b0e5e0a34670437780660dfc6a68259068a10941bb872f18fa13ac560852b09820b5c48444eb8a56130416b810d1b8e26bc93580e70f723fe40f88ba886ef0dfc6a684250a5609641a28ca718a60ddc45d8a96884b226c3978b40842f1cc410b8287110651ac6a68a9309c61e442128b7a842f00cc395873106fe353412c885d113631541a2850506ee2a6429586c5297a130408680ed136e) (ReplayFast.packedGroup 6 0x1cbc00e819316aa300c14f88ad05ba29ac34c955b05de067200ec10b0122061c0b780330132007417840998132020c048818702de00cc139810b003a0d2447c81950aed02660858091030e05bc0198273053e23e4178819b0a56148404c80ef071a152495585c3007601146b7408382de00cc0858083032635d45de829f115a09c416995f114bd020e048818702de00cc13981e50106054c5778a6f180a104c5ac415383ca042c2d18091030e05bc0198273003a07f2041c1e50216168c048818702de00cc139808303fa515445680fb06361a6497682e502a61bc411d8b6901de083211dc50504760a1607683af2d0108ee1388505149a03bc16984c10585054e1728c5702a60b4caf241fd900a23e42bb893304e207bc0a2944b0ec21eb437886ef1955079608585a30122061c0b7803304e60a7c178880511f205dc4968147118a171c3b741958a16247a0b7c09102aa042c00e812082ab042c00b41218fc21f6a085c5f328560244001810b0e5e0482085c0030215048612b8cca8217095c647409183ca02440b78121090608ec1ad8e3702fa042c392819502aa11dc57e83370976008c087837501f6047c28f80ed07ba408a0cac10b012208ec0be835b03ca048439285270976065428581fd066e0dd4166828508ae2c320fec7250e560a14640419593b62912085c091047605f41ad8e3703ca05bc090810b02aa065423b8d3d03f9042e090816f047605f40f2828902164e7c7ec8761067a31fa11dc1e502de0b14398823b05a30dfc00b423b8242079416287310e4a2a6c285816f13621bcc04884b5002e147c11d89b305be115a162c12102de079414680ab058a512c3b0926b1362005c28f86f301220b44b2e823b13650b46090816f01560b42162c41f18390a365618729152d0796953809083330b1460e410b850a2c22048c1e5033202440b78121051a042c0c98083063107f66238af903fa2d8a18cc155066e0c643928c1315fa008c1a780ed0a3e587426c4319988e2be460783571ba505562588a7882a703ec0a980ef02a9042e048828d03ca0c6439284bb066e048408580230a3e1422085c33714d62a3401181131a7a4b6452d85f502150c66048828d066e07940b7812102fa148c011851f0e0e1a6418c45238a4e2b0c53384c114820d5c07782df021e26ba284d61d11190a26561828915110a360f2819902de0a3423bc5230e561c94624428d82de04840f282170a16231c0488bdb03f705f449241e5833205bc09081fb03ca303c39580230ae230420f2c1210b7a07ec2418083023e0664048816f0976044c041828d118a1dc43ae819306be52440d882d9212e42740a086e1212a079484f428d95f61cac57c41fb824217fc0fd828d15b6297425d810f0a1611da146c28515be28c20fdc1210b7a17fc0b7812103f60a343958509050b142c142428d83320a34108857d168107ee303872b151607ec58546078332149c584828d18fa0d5408783aa8bff05f4048457d8976238a284ca4304222a2a146ca6714f22a241088a40812305bc0908527051a066428487310e4a15f428585ff002e2f64610851f1a7a12ec7138bdb124219b433c8b1b03de1ddc04845ff824216f4146457d8b7a2a6a284c199051a05bc09085090e5215f428585bd002e300420f8d3d0692247c49045e784ba082a2dec57100450a1625d82848afb06645338ac314f20d2418e802305ba34f408a824104161ee452087a11b462a2435895ec8a1306640b7812105a3307454b84bb0a160b4218cc4b511190a360b78121051a142c0cc84bb063214243988c45050a31f2284c3190976142c25f828518a90c6625d850b0e561cbc60e82d1850a314a108c2d10421048e2a3893906321cc40914319934231f2146c3190e621cbc56041fb8a162f6a0b7c28d03f60484146816f2d0a008a0b7c12102de09cc011416f8c7605ba19ed26b0b0d0bce5228721148505be17985090242120c08f80230a5605bc08784bb067a0ddc285847718261c846084377951a1c84545433d821e12ec29388c506a20b643b78771135e1d8c3d2833d032606c449a947b05d2534453e433d85b2043c1b9857d01d629aa0b7c4bb06ee13ac0b7828515fa1c8457d42f382fa0a32108c355042105be5178a33146a28c40b7819b145d09ee0a9872104f50a36146801d05e50bc617889cc851b142409080230aee02ac13988f9143a53443b0876324d61eec146965d05c224b40f893f506790a3628481210aee12ec28580ab004609cc50e94d10eca1fbc4e682850519069632081a5018a596a284c25705e70484011428d8a1e3152142c113092509ee52c819b14f504860c182f30242379434c8343050a09ec00b81771ada26cc073828d09b314144c6427b84f60482179c121053e005c2de81218242060c25d82850332149c0bb8291021e0bcc26c8731097e2b7c62a44d9988a03bc65389e518890bce39585090e5e2f5460e80ef0d3a17fa091c72b18a904862d98285033204840c1827311f20bcc26c8123067a0b7412e820b02ee24b22e3c5c719562f5c6ac8c548b8f1bbc3908bd92c2e315a179c5b3050a06640c189cd0a0a03bc0bb892d051a0bca2d9c25702410a169538284897f307c3958c1c850b060c14285c7097e16ca2e3c01703060dfc14f85c70e4202ac61045c78156307a1bfc37f1a8d))) (q (ReplayFast.packedGroup 6 0x130c01b82268463000c1188ca303e24aea118c003194604fc64581f101a608c428c80030e6e328a118c4c3192a0e24113c0771e6d07c60018ca30a6604fc64584c303e2155a10ac73b008a234a09fc003194604fc26385331382000c09f83a71946131c0bf8b19042a275c99488db02061ac46559547265a14c41ac877513d22164068841b0e210856001813f1946131c29989f0827f000c65184cd0006328c0fd80031946327409f8537042a089c2ab41bb81da144425c84650a5e051c0dd42278006327425c810f194e328c28c8fdb21ce19cc336866121de43c487986431039085e9a4931e827f000c65582171632089c42c8ca3042a329c0c28a99027e18b43178bd7018a134a09fc3591b521dc43ae876f0fda043c29687110d6204fa113c7750b0d04fe25c856701da16bc09f4217800605fc65142158006328c29a821509d24fc45eb84e704262a642aa817f16320d540768217193a28141d389d729564ca4053895f020618b4358816519561dd429894fa842f000c65185031326263435886991261085600188bf1945084e0018185194508362008caa83e3000c651851924ae0e1c28e8a99192a0ecc1c99291259e564c01d8223170202247e98ebb07b207c20fec591107107ee0bf8b1883e3484c9488fc883db2c6438f8b1683a7327438f8c9a83271bdc37c80248173177c2ed84cd032606e49cb841d119e139c28e834506ca0d7c46d81f103a607b40fd8b19193a02e462a81b1023e12e484e41fb823e07ec53f8c4f15fe03b426b918283f706c416c9097021a044c58941ed83a6177c266939709ce07c428e88cf0bb6064c0dc826109ce236c2ef841d06be0d942f082e103da07ec5858a8b18e60c8410541fb8e5a26820f6c26125a5074e2ef84cd272e139c0f8841d06be0d94182851d119e064c46d811f0bb606e40e981ec83e3107418286d70dba007c34b861e83db2f245de8adb14ba2f0c0f3c32305c20796087862483a7236c16c81d311f603440f2810d02262b8a0f2d097214a072c76f41d38bbe176c01282530d2e089c35180fb03a641a482182bf2035074e09581351ace431c76f83e9090906ce191826105c255f20ced2831bad06660d891728327064c0cac3630e69064e47e941c830f0bec844417980ca0ec20b7c43f092d05a6001956682b3459c94e91aa82ab1c8c56140fd800603f20a9c0032a11038607081ed02a612441e6921c82a70f64ac1414380061a4c5be41239a6a07c2090c67b13d9042e00195a681fb4c4459f40e9896e322a060c5350a0102f63968723168502560018094815717e42fb8b78812b066c5b740918d1a11b2043c3630dea148419f88b903ea1de407e403386960dea00bc2cf002d008ea42810d296900760a38212802f0c74a9d400f81a202ba001c023002e00740018087006602440558477066e003c69e851f052a57ac96c83750e0e13041ad80950db6504c26f40918006005c01980870046007417184770de60cdc30c8d3d0a3e57ac38383dd0dba0244a3f835b0179021e0018087002e00cc060829509820cdc1ba835b0a3e1c1c13e8d3d0c32069c96c800f012a1b6ca0985ee812b1b1c375947f0b7e57cc9c180948183021c0018337002e00cc28f87070dbe1b741b8827d1a7a18640d386f3012202f4a3f4091866a153c4a94087804600740018183042e512c3b0926b010e008c00e8003118a07ea043c55f0849008e00180170066060cb42801d0156008c2298273081605f40bc80870e4230444628afa810f304c4628afc8047008c00180ab002e00cc29582732d0a0074a25876124d6021c0be8091118a2b643908ad681232dcc3908b74810f512c3b2879b0eba1d9c3c5876124d603ac16f83270a16000c00b80332d0a00740cd89cb021655940de82f505de152c2a7814300e601dc0be84eb02d2029c06a8087042a17d437e92e718c1008e00b8003006602ac295818304e65a1400e827b037a153c16f837704e205f4179810d118a0d443b8875d0f4a0504160807303a606bc0e595f303661b849df4017803a000c048802301d20cdc05580c1002e060c28f88e91ace1c1ca2586990eca1e6c69e887102170c940cd82df051d030661c87251879008e00e80030902024400e800303061014055810b28961d8493580232cca0a6497480c0821730f43908c3a818331d43908c72804705f4001401d804615c42d980031aee024405580c10122000c6bb85b303060074a25876124d605f42ba864c818330e43958c3a8047000c0c1802281330c9c04485fb02b100764728ab680070074090810b000602ac20f400380060264379812301820d0c11840c18242007408582dd0132048c69e8921063a1ca43988003051a512c3b187bb03e2300406089b304ce55f2060c50b0a7e0d84060817518fe040c26084928247042c00b4121803a048408582d08243000c04c86f3003a09f408580170a3e100c0f3853b12e20e149558387258a141407784c10ab6354ca2587650fde11f423c869908c64c14383410b800602642b880328007024400e82870132000c2b884e281330074048854712720264a14810b030e066439884be821700742a3809101322bc41488adf0245026644187310e5e338200ec01d013213140aa4099803a042c04881210066020e06289e6803b042c048818702de00cc13980830e52) (q (ReplayFast.packedGroup 6 0x11241b084b10d530cbc312419d8a9e0674507851c835306a4acd83db078a48b2118c63904611a6e1e0845c8b031c9c5624317831a4cea161c2c31296160418b449b89360f7c6a14695a4ae0abc2cd8d0c8d27043c549468fa1d243741da90ce8d1b3b3476883cb1da91a1e8f691f9082e3eea33ec4972ac51986211810d1651196617082d918990676191872d06de067414f4655817a2d02161c94b05860f341da8f4485873ce41e0920a82770b0c09d81891925193e2648780827704ec1618655165a196416184c91a0a332209dc13b19ae0b0c29a88f70c9d04ee16186590caa2cb41618c69021a0b5c330832101da5364657876509861d74658813b017201ccad54661858605fc66484b918d20b5c08982c3165a14bc4da80ed0cb30614556465582fe0b0a327c72319a9193625c82e11431192607780f68c8f00fc291414f829e281a31fc63f06f609942a3463f84be09ac162463982fe00fc148872d02fa10da26dd59312f50df601f838c86e312e43234293973a0dc456a8293045e06141bb429386ee054414980f7104e2ea4109835906aa2eac9538b5086e305fc1bb4293845e0a4c5ce8fd916e10a4e9cf8761064e0a4c0868b70852749acaa38bab28522dc45a8827105a64ba426d8ddc845f0dc408a817f145d06562988359296a059a08ac1150c72293208ac22f14ae04543938a5a822b08bc52b8371032a292c5299429148e045400b8a49104e1cb452c4017821a005c1498928845f0df431f8639149a0d2c1b8889d0a362964ac886ef0e46296c49381ad148e292c524810d04e20b5c11789288c7f18e4526834b06e2294c4c984b90d624c9c52d863f104e2924323c2dd01de28621bec3710aaa12cc31c8a4d06960df452989930d624c9c52d84cd149e191c16e8a49220618fa323c10f0c722934b2e87710eba01dc0a0437d89920dc20caca5706e2292c1a8852f2cba49ac3dc872d14b2209c524837d04821ac40ca81148c7f1c8c52c463983120dc231bc5612a4918c628c883c8c4743a48fb812920f1185e30b9027218604cc77546178c2e41940938f2e8c2f04b40948ed68843185c2108139026e3b0a30bcedf217e04d480d461594a217e4557436b94ae0dac5564613821e044c58446119b7a36622bec2d304e21a74946411d927218442be85630ce646cc8ed86d7023a1cb48a8947d06c70b140cc84c4823b4544a3e855b22e500861b181f50042025c19f811d1fe918462be856323a118362ca8848810f530404346098cd61d42303c2c5036213122ffd3df127117ce32c865f0cca19dc92f45ef88861a0a205c09b086a1264b4c408791d6147a010c021010d03de20580f702fe2be2109c52f021e224a07bc21314f203dc60e834b0bde30e46818da88bdf102c26480f7183a084c53c94d90ec249ac2f78c47290a303a2f7c0f7183a084c53c94d90ec249acb2e8c3906420d2c607810d05ae059465780a709861b1448b8c2681ef06242054003800603da08cc003023100fe001803e8bbf000c6d545db8006255a2e3c00310a1170e00195368b7b000c963400b8006002a2d9c0032ab916be00189748b47000cae5457d800654fa2bbc0032b3d15d600195428abf000ca72455b8006514a2a7c0031d15152e001945a8a93000c637454780062d3a29fc00315c9149e0018bfa88bb000c22e45238006339a28fc00319a114760018abc88c3000c230450b80061cca284c003178914160018a8689d7000c60644e38006319a26cc00318b913160018c508983000c63c44bf800631ea25dc003196912de0018b32896b000c55944b180063262249c00319b512460018cdc890b000c66f448180062c8223ec003147d11de0018b2a88c7000c583445b80062bda22bc0031629114e0018b3a8893000c651443f8006324221bc003190d10960018ca0883f000c5b0441b800630da209c0031835102e0018c3e880b000c62044018006310a1d7c00316dd0e360018ba4870f000c569437f80062e4a1bdc00316f90dde0018ba286e3000c52a436180062a5219ec003157d0c960018aa08633000c55542f3800629da178c00308b50bbe0018a6485a3000c5f842cf80062fe2162c00317a50b0e0018cce853f000c55d4299800631da14ac00316790a460018cbe851f000c652428d80062cfa144c00319d10a1e0018cd284f7000c675425380062ff211dc003174d08c60018cbc844f000c660421780062f7a109c003030a30fa106ca452cba2ae20fdd06d037741e41dc9072827f330c7be8c88823b07d4add928481d3000c65180e9023a132464e411d8006328c0fd8003021e14bc07484b3027e322c6518185153204743b787710fda1d743a381bb08ca14440768479077604f20ddc4b3286d04762c387a7041903a60dd81f1193a04fc074811c8377000c0f88c9d194605fc0878b18823b000c1098a99194614d40f88c9d02fe2c640768217023a4d241138d9f080606ec64a411d800607c4651817f027e084c54c80ed042e2c6429a8c9d023a37046e190231b8a06ec64a8519080610dc28080df0709047600180ed1632328c29a8c9d263e04746d08d9d1b3e038c0dd87cd1929089e9a480bf204601bc2244217a1ce085c83b41f18006328c09f8c8b02fe061458c8a9903e2130c0768231192a0e24837822725d643340868c54844f04fc6458c950712) (ReplayFast.packedGroup 6 0xfc0928449013e0a540108153092205dc6b8827b0a3a130435a832102260d1c31d84d10a4d06ce1158261036e4b4a0a9c09f06ad049604f803f02fa0a5204fc021013e00fc2608125080a538c13d962d081d049601f84c1024a054c01f82d9021a0d4429894850eea21640d986b10d6a124417186eb19e612cc0f582908367540c388412585c604920a9d4e304f5049601f84c105b20cc408694e704f6178413e409f804200fc07484c1036604941a3803f285612446d4877124d61e943dc809f04c2099c29393c70719027e08682d7068e00fc04f836f0a4e0ba449a4125807e130408680e905ae0d1c13d94850ee249ac3d287b9038a0dbc1748321063e263c16082b302a612440d78097297a284c092855a838b00fc07481c504ce0e320e2c03f01d2130413d810d05ae00fc13085271c4209f474e862d038a16a4a5e849084fb0a4403b84c3032906ce01f80e9004206cc01f840506e250ac24841b3807e03a4202831d098209c408682d7068e09ec29894850ee249ac3d287b9058255f407781cb29fd008601081b304fa002a0d9c0f70532008416c84f902fa114c0d98299059e06c414f8493023e1e9c3b887a51afe51ec3588289086218b4171828a853f0a640be845303060a7c3238d7705120bd629888bc83670a640868506804300fc0108493127206cc0418452836740b4212817708a606cc17a87b88367191c0d99429059d0bd614c8425068e191c16b86c508a6043419186ef0f1e50a4a0982cf000606c46ee909505ea090c316883a8043191c212832305320b5c01f89390a3e05dc229820b0006099c325802106ed147e14c81130c8e1094191803f12720d1c0c58da30d62134495382ce841f21143c4832d0dfe4b84107450782fa114a0d4c1a90d5a168434d8f42822f045c50644dd8cc643da23dc68f07960efc86444238cc2108c632446785be116a207c1830a390df68ed865723b90cee28d803e83d701dc0ca416186b25a2a08ed1b12356171c7ff40f3871a0ddc38f823a8183146420180c0813f0d2c4938d2111da124200bc449002e1244291826d05c203cc14a820b063e0e342ff809e81e701a4291409f8a46149c04f80bb80d20a5204fc4490692005c248852304da0b841058da9021e0ba43b887a5126a130200bc1eb00ee0a44039844905c2020c29187270a9609b40c5809f002e035404b811c802f112404185230e02149c393854b03d601dc148818b013e147c1d3827b04da02fc97c80bb019e005c202833b0ab603cc7cd916d02c2105c20c94a122d245cc32187ce802f1124041829504da005c26041eb83d6112429187010e4e09ec1368083052a149c224853b1b1e217412c84c10ab60bec18380171e06101406994bd13aa187a0f5c4490a4609b4170811d08920e3418f852304da0b8403482952afa1efc3c187b90f1e082c248834b06fa0a4403b85d303d61c042ad437d880652ac3008d370c5a17b4293435781060a521a6d2cf2c610be607680ef14dd0a8e3918ac0845b1c8c55341bb8722564c3a641a3834606ec92983b5244d06ee1df83b92435068e9199211079648f20cec17f010505a68f391f107763ca208bc623022e056e83681292195045e1dc83cb037604a486c410b82160b141ab828e82170d341a48252813b0cfc04e41018c1e26540b940c3882a41ba041c117007e01a4061817d02b606740b4864709821014085847b04e20c742a181770a3a051407580830a3e021c28a82f90ec21d9426e88dd071a1e843d6879b0a4e066411682a308ce1b0416086990d2e040c18281008107020c1be85270a0e0e320cec17d02b601a4452847b0aed05a60be815b022e00fc578847b02d200fc0be815b15e205dc23d857705661c8c31d826f04c2094a08bc05f007e05f4578819d28f2504ca5e81170bae0eb436387c8822f023c19c80c303f2075c0d18221022e0c1c45a437d9a6e103a0cec17d007e2bc41be817d02b600fc31d819d04a50df60bb817d02b615dc2cb8723007e1474260854506f9165e2bb833d097e08ec2a2c2d7115d150e37886ef04f5102e0a9837a86c31c8c14842b386c20cf4391851c843b06c40fb419d8e46149a0adc03f01d205dc1b0832f018601a42128633086e15d40ad41998b4a165a034c0c302fa1be4034863f007e194c49c8af102ee067415940698dee1c1420586f902fa194c0cc821d007e01a42ce88390e3501a603484c5087e0b1401f800303623e6c38d883903fa166c8b4841712a508760cc86f900d21c6c10e840b007e194c0be86f9058a07f406989e08333189c0be840b087e17dc37c82c50ca60662205c5430815066600184c500d206622a1c54506ca1c0c30e841c88171be432980c30a86180c20547058e5a189a381c0c308151c06953893889bb0514169827109ba3852313c6270df34a9c37bc17d007e194c49c462782fa00fc22485270692030c313827b02ee0acc28e81030642368c26086b109a1189e0be803f0e4e1122205c09b0c4e035489d83e308151ba61a58a0e8da7132446746d18e5a290a365c2e104151b261708a0e8d871c9c5a24355979a2a3c58780ed06aa3214547852f021e5a2a154c33904ee1a8c15446bf899a0fea34dc6ad077e3d5a026c04d1fda1a6a35bc1bd2ca657ec78546ad835216841ea83bd1e8916861ec83d70b4106762ba8103033a))))) (q (q (q (ReplayFast.packedGroup 6 0x5fc03482b1004101de03b803281930914064413f87f606a401941158c1a0e5a07fc6871f6a10547db409987ee0b0c0194085871200ce019813f086e06e46468085190a096417d830528522f3402f885d0d8a132408a80ff0132322c19794d10ed6213431e8e01082232249ea8c83131634fc35287912a0e046c60a8b770d3211ac4c482ae810b052c241813f0066026464581b9191a045407f808503222c3c71e876f0ec638245bb93df06a9052e09f8033190600cc09f84370a32120c08a80ff0132322c28b832f0372323429b86f501da12e4a6887610eca49ac3f781df0a1e052c1b28c1505d608e492e841d27aa1cd4236859d01be227a0efc13f00662c3c21b81b9191a14dc3d3842d179902660ef8033027e10dc08a809883bf00cc09f81b90ae232320dcc033027e02141a981b9190a1ad40c88993161d06e6019813f086e06e40bf8b0e837304fc0198531010a045407f81b9117a322a0dcc13f0066193c21b4191806604fc0bf8436827f062409f8653022a03fc0be8085013e12040c882f5044d0646a71813f807e0a44010813f0e3e089a09fc231090202141a8811501fe00fc148835f04b2084c25d4115830a00cc0c184368067077c0c28033027e045431c81df03ce209c04284c9110e03ec3a282d7023e2c7c80d403383be045431c81910e5a2f8c0198265037104fe08a813f03f61cb466341fb83be04fc0fd41e7919e077a08ac1150322077c93981b9830a08b208ac191027e04541308be4822b077c0f381150322061407f9279010a06e45f1896b0c6a2ec410b8bdc8373077c042811503ce061493c80ff04ba08a40dc896b0c6a2d6c5c38217899206b20f3c1df030a064413e8be0822b06440ef8013104e2f8407b825d1716061404293d1022a03fa0c8d2a7027e077c0c881e70c9e331a0fdc64f0321079e09f872d198a077c0c885330a72227209fc727027e004c0ef81e70a62077c0c280ff24f253443b0926b25d202120f3c17f0e462c9209fc70d03be0da409f864f104e05fc65b8c2706e22c8a0efc03f0522077c113872d0042079ca1584ba83cf077c11381e7254e085a0f3c0850226079c24081df044e368c01f82910d620c8c042834709a1079e01f829106460a2404241df807e0d8204cc8270132062460a409981fe144404c93d10d320a14042409981fe06240098c89190602645bb41b99716004c5c64191832203fc0c28226832332ec1138191198e209c61580eb064e12e4a68888d0ece1d9434c878b0f3600b49e88819191a2e3c2fa82da8323089c0c881891919064665d822703ce21a20c0c4e722c505c61c8959302e1045e346811720da0f64838411787a60f3483c40138df6194c04f851b272e1bec329809f104e146c00983dd066e0b92009c6fb0ca6027c28d811700261c1c36d86828027045c34186fb0ca6027c413834301f60cdc17f831b05f61334327817f023e4f2c08b85dd0bae469c36d88ad07223fd40dc8191002606940fd848d26c2077c58f810f021a01dc6278181181507ee211865903be42920c8c6fb0ca6027c36a82fd0db6175c40c81910d2e13bc27b81170c9e0de422341dfa10a070484b41a585c20b7c16c8c0483470b3c0fd411d938a00fa08bc03f0a364e5c08b867b0db6206208bc4cd0c9e4f2c413851b053e22b46f28819005a1c1c07d831b27fe047408b80ff0e8a05fc08f84cd0966209c0bf82b70a2a055c3b2875d163e409480a81df027904769d78065002633ba08bc4cd053e22b440c95930c9e0b0c0bf8317099a0a7c45688192b260b0c0bf882727964ffc1d48de501f600b4327865305ba045c16781291ace043c0d2936101a20b9408e411785ba243408b86d9034607ec6b381d9091648b2167c2cf20ea0ed483842cf877e0b3a16ec47b05b906060c0822f14ba2a0c12e838901de413a16ed0e921960ee486c42cf879641aa15bcc8318462c741b88cac853f1a84353829a8517206401f427d84c20d24116c0ff010a0b5c50741158d32355a07fc27d147208b4552832505162a9c29b80ff151e0a7c15b8aa327960454a0f825d14c10ade1168aa5064a03fc547826b04ca293c3228a6085170a7c1458a8f056e1c9c55142b784fa28e41168aa5064a4f2c1338114853f0c9414f8189151d0a7e13e8a39045a2a94192882714e20c7416e820b0c9e2a7a14cc49921f508b61168a8f05170624192422d810a08b43968aa30df649e413e8a39064a36e4530828928562a7a144c2d704c2082a13ec17f064902161448c4b04fa021426c817f160206141448c4b119e12cc413864f180e1d1415b8c5a810b0a2462584d902fe0212144c18909b109f6630827d1f320a246b88b00851313647cc8db924e650ac99388ed18b509f63968c5e810b021463141718d4e2062042c4d902e2301c413808482e32c0426c872318c2193c1b88c5a810b1c8c6304019a6f200642e685cb0109006694e811f02e209f48a5801907f618e2036c06d271e454cb41940082e3452c0368289271e05c2144c17f023d05c634180208033452c03693b9291e396408f938f27820534071801902fe0fcc034803f00420e0433f83151ae605c4164427da2960ecc9e081a8848f194c04f41eb8b4e091a0e2c5150fda1d8ca6880ed097211941768bc10f65054e88d86fd223d0496191832d06f5025604a84ea813f) (q (ReplayFast.packedGroup 6 0xa161e3803285030f14019427d878600ca13dc3c1006509a61df803284cb0ef40194263877600ca12fc3b9006509761db803284b30ed4019423987b600ca115c3d9006508961ea8032803b0d4400e4001877e0002026c3c10099040629d810084134a4426d41fd8cf607f20f8c4a30d2106de0bf8068835b209c01f40c38e3e315a055c0ab096a05fc51e40ab82ee061425b40a991b23382052c0150151017e59a801b156a31c40db8c9a8037082429e84c91046082402f8d5b099206b429e86c501f609ec2ab8a010a324cb4234942b0456597c01993e1003604ec32480a501a6130c0b540a584c60974061907a803708246ad827b0a7a13242ab8519285608ac9f086c51402017c69f811b003611a4019932d2cbe140c0d6823904b20c1c17d94291aee029411280d304d102962b180a5143a50bc13e826504be07c417c8b5916d202ac2be427d84fa09ac24a8455179d09f61178b4d06561a945a3427b8da60822134c6790cde49147a883d1242d08e6104805f1ab613240d6853d1aee1b142088e01285608ac256855709ce4ca469f92b10471098e83b906d07a23b4211cc033265a597c17286eb03fa08e212ec3d707923b3211cc84701a608e4828904f0792414a11cc3f9091a04dc0b5422d879200ca115c209099206b46bb86c505ca1b9a104d42b034506b6a1581ac83eb099c1308546835b068c36284c9035a017c29e85410aad06b636284c9035a096418282fb1ab652f40fa80b90b76178c355845e83eb028437141b7836e08ac9ef81f4836f04340db832100420b5c3578e2317e612cc261818111b600ca0fac2d706a24a9c26a8b50836f09840db41bb898600ca0dbc2d706a2283a0d1c003004105be2f9865f03460df2071c16f01c5068e32f865d0cd247820b7c22d084105a62f7809882bf003400a807c81e703b454d40e3884234c4095812f1d9501b6036813902bd024e4f18093025604d477240e182d200ca049d077204204bc768409181c20ff40194017812234f401f833b0682005c45f81ba812300fc29a93d10db623da00bc017012602441668341034602648a094c4812702441668341002e068c01f80090a6a00e49e8864f11ee1b6c00781b7088902461a0803f0a6a0cec2ab83dd007e0d0400b8093012200e410f830709120cec068803b006e01ec38392a10a6a155c0d18d3d031206149e581a10066038c8a086db0af1038e225865101c502461a0833b0e0e00fc29a8557002e024c0048029001a34f437980d503ea02440798033037605a2048c44102de02420fac03f0a6a0cec2ab834107b9068e0498459250a07d4abd849e822f11540194017807e14d419d8557002e133401f40bf817e19d433991ac817f47dc33c91b0802f00fc29a833b06822e5c01f85350676155c19d8341007e082405f80331a7a035400b8189030a4f2c41383dd01f64cd4071c1a307f2192417c8455121a0db450640bf841259fc00b803f0a6a34f40c2833b06821bcc05f847f01a208e441393d10c9e23dc26683dd01f61b6c019811701320fe4220845501c634ea11cc03f01a202fc00b8535030a4f2c413864f11ee133407d8649022d08c658b810f193508b60948131025a3b4a113c4192785082600b80d30411085e2dd88a2841300fc1a0833b0e0e14d42ab86db0dbe132426681fb81322044a6241178066045c404828083cf16ec22540f38e2600fa00bcd3d002e186c1cc406d9e9a04c47724017868200fc69e965f0e15000e0368653007e03cc0f3893900065a0c36b885d00d2047c2de80168007194c01f80f31272079c42e8069023e16f40018017802e19d426e4017a166196c85740038ca600fc079893903ce217403485bd023e000c9a38017212a1cb430341e780da194c01f80f3127207ec36e86d70b76079ca148259142e000c182893f0412005c396860722ea1bf48b9860b03f90826329803f01e6005c329803f01e624e40f3942903f634740018a1704b21cb4104836283cf03cc329803f127201a408f85bd002e1cb40f393df00064f14102c6072129079e0798653007e005c39681fb00d234741bd85f904d2079a0fdc65300d200fc0798217002e1cb4113811f040a115c08681fb0ce642aa113c0f30ca600fc49c9429142e181c8b8867322d9085e329803f01e624e4001826d04d24f7c1bd420981e61cb42fc85f706f610fc04d8186840b03cc01f84c50e5a13020fdc11f0b7a42ba0f3c11f0b7a42c20efc59b25ed01b6329803f01e624e40ef872d00da4a9c162406d8ca603cc03481df0e5a115c115803f12721314086857500064294303806d22cd077e329803f002e03ce0798653127a002a079c65301e60b8c00540f38306079c079833319fe0dd40ef825281e7194c01f818303ce07ec07941e780d200fc38f81e709820a5428e85272c5a0d6c71b840483f709a40c18069007e09ec25f828d067a17e408682d90a2e42948d989cb265a5034200898b10c5079e034803f0e3e1304243829483bf098c329800b045601a41af82e303be1c7c25f8119051a5294a00810d05b242920efc65300160d7c1718263045601a401f84c10ab609ec14a862f05961244a0994a480030bc42ed87e7000215620dcc60d073106a63078173032657720c8c7cb03223e4c1038fc683230814104914682d305a4a1c8f25078247920a5c17f0106) (ReplayFast.packedGroup 6 0x51e7a68bef1eb104d609a803304720a4483692cf20f104e658880ed0a620582098c4e909ca4fc4a3f41018122451417f404d809a46ec8e6829f1e3903c60fa82c504b60dea00ec2610a4d002e01f801d045e002c0d18229056500762828003003a002c0c5401d8016052c17786fb05661c6c6d1801b0c5a1ac425a811305ed002e00582ef0c76068a005c0f105e600fc28e800b063a08bc3778505003a05f423e401d84e207bc1a78147003a572425a876f0036521419e40f19c6e0b8c0be847d0662002c282830506be0cf40d18131290a1dc43d2876f0202092c07884b4820308bc0f7803f0a3a0c6484885fd04b6083a046c10103d5002e00581870345002e0be82f300160bbc046833d0a0a11f40989485279a0dca046c00b05de0bcc282801b02fa12d4108847c8017023419e93c700150236282814b08fa0d4409882f305a609c4a4287710f4a0b040d7808d0c82068a09bd1f723ce097c8f840038006027a098c505021a11f2097c4510cde19b471240db9ae2068a063c4cd138102de12d819b000102be05c86be811709dc35183fe80ff1a5c01240758ea624ec41e4061a01e0abc802405d9e9209647a940598e46094a026c04d052208b478b404d9e3600cc8dc4011830214cc1649592800301647788011210600040979116802301647788001222e04e4887805d2232000488b8011222211bc36e911e8023017488c859500b23bc40009117002204d4686902e802301647788001222e004414881bc8023103402e911900b23bc41f0838f222606f403090fd039e16e488780110dae4482008c0591de2000488b936f026a01d43e8902f009a1d3c063934f1fde05447c6801100fe022a030c0591de2000488b8135205e031c0bb940680bb016400085d100324efa02cc05d00b20f8c88983ef223216b401d81bd0002445c030902f015e1f4c3f48473223e597c206867305d1018603080b701f6060c1724061816e017402c83e322260fbc88c85ad037a000488b82a1223e160c03090831c221f5c410867305d901860308058816f01640009117221e04c409b9083205e018603080db261205dc958405980b24442057c0af0586017202cc0af037a017400780d101a63fbc7c6841700b20e9c889405980b20aec15b40af8906003a02ec001222e01748898265037901760de8001222e08b411291111a024462029c18109510006154800122260f9c0a9929d277d00060299111037a054c1cd8099016e02bc16381532232105c02e824f1fe2000202ec153223207a43e392f10b5a0aa487e805d05950b1e0668f8c816f132c15440538552054c88c83df07da444c7788053221e04b40999083205e011416384cb016d014e15483ed1de20f7c889805302a644642d681bd0db2132c36f9121058e447c2c1867305da206c97882cf0916420c22793be858f06f47f785c701aa19a4217911a8553054c88c82a91de208ac0de42a982a644640de829504d244449f5911282a70aa477883f102a6444c370910f037a0964888935326ea40bc094908285530aa40de42bba5fe0baa154c153222609ec26681a302a6444c2f0827a82a706f4997908307ca0aa40a984c91ed10aa6778829f024e44449a9902e82a74cbc84186e10daa1b6c8879121223e068c00182bb0d120aa488e867b02a6027a154c0030b621c3c35d883310b60b8428542a5961a1c7c585423f836201dc76d4235846a1b9211bc32d03360b7c077869d277a143a11ac245257d087e36d830507fd074e0e9821f046e08cc850421f9fce08d47f541d3a12a42cc11f8fe88153087c0e987270151087e67288d9193d07767a784191d79075e0718ded0121068626383a70f09061e17184f91c6e0d7418293710312060c12381d7034211f40ee8a0b030e4b9c06982c683bb118c16c832f0c0a087c19541a189f2075c71b82e3060a4dc40ee86050342087e2f081aa83430b8c27c8e3703060ccc18393ab03ae07740c48247068a0c14270835d14220d0425f85050a62068419a82a901ce087cb4582a50b7a153437341a19c6e18140eb82e3060a4dc40d0434185c613e471b8333060e075c0ee8605060a4dc41ae8341034303440d0807d00ca0d1c0d5c6ed0dd606ac34143478cf6112a1a0d3ab14220cd4154821f054a1bb49a38346855316341548999012107760c48333060e4eac9c38a0b030e4b9c0ee80d306820d1e4b0807705aa0b641a1c22d1e550d06271896100ee0b5420a822d1eb1075e1998e370312091c0c182e3060a4dc41a284e106ba13e40eb92e7099e0cdea5e8b5c858f118c29f8077292d075e0eb868303ae12cc31688cd05561b9407386b10a9a16f419b94c10ec249ac42782c70e22551c29684b6866f11f4a6e84b483af1b6c36a85d70556552c0eb964525850cd615580e30d46047c2a694bf03ad0cae0dd80771bfd0c9e917825d242d02ee01f80bb013d0c962e29654863b0cbc196822e858f121414687a704a5011e3c787a1008e1c3c16341ab8d1606aa18dc26904be486218ac495080e09940c842ff866a254c112822d05e3462c8de81c1226d0bb61d985d485d70ecc22e42e987660bc216ec3b308c10b6e1d9838a859f0ecc1d142cb87660e82161c3b307390ade1d9839e80670f4401942b187a600ca157c3cf00650a7e1e68032852b0f2c019429187ae00ca144c4bd0065))) (q (ReplayFast.packedGroup 6 0xb640d890970dc24272011c6831d3a18ec00e82d10b7a047c9a38549047e03440e940218c76194c00e862d0042027c2de8023059a0b8c0c1800b0452157c0238043096e106cb16854880870074296804308c60eac27540438362010a023c01d051a100413f83aa8087528cafc40238042008c0c383311c6e0c1402185dd0cf6022c5ae4043919a08d2011c63b278a008c1998375060e048403486848047060c31d93c50c5a016426f40218c5a011c33d80210ad2010c17187dc8043011c2f4803f0042061c1718e370c5235cc2ce8a288043011c316802327fe060c0104023808e19ec31d93c5004601a62bc95792989008e329809f0306002c19780470a9a19ec166802301061b8a011c653013e060c005832f2122011c2fa8022808f18b434285dd0bae011c0c18059066627b418683070be213ec1ba84271baa009202cd1a70041011e34285dd066d010e0c1852b04e60086005863b0042090411d83af2c5a107a010c00b008607dc27585250041010e00e80b70336016429f40238d321bfc421884b24d61d24ab48021803a1004275948508b5001612d9166800700740c581a30c7651f40028095003a000c2de811f00420812001c1490346000c43c8521011a15b40524003800a00fc205800305e6068c31d947d012a04942ba8069003a008c14784570c0e0b1421f810d212a45b402385fd265a1e1ca128417037245a2011c72306de046414382530f7245b42fe81ef02461e3c12184170c5a45a474e834c800b068c00e818b0c7651f42ba8003003a010c03b8199000a0b94a5e85bd023e06ec267802302324272002c00305e6010c03b80970c7651f42ba800519de3c140d98606800b169400182f30146010c03b8097029218eca3e801d06ce15d40af808f00fa0e5423f80650896201c45c80e7017603fc49d85792af2086400240bb803a11dcaf48286811f000c17980a3008618eca3e8575001200ec0e24043867e025c051863b28fa010c06a81990bc24b9ca62816905ca1a8c13b86948087007431d8367011e010c03d80970a52052431d947d003a06642f089fd25ce09e408f821b01ca0b942bc40a5880614ec0d440218006049400e803f01fa1c8c205802104a6179c24240958c7603c2043c8090012456a034c087003b058c05d801d02fa05dc005832f0aea01a4163808389960caa034c17d00d100760be8069003a058c05d817700160cbc1668083058d01a606d8163017605dc005814b0289008614782d7097d007604a80db003a01a40108083019206aa04ac17d0aea01a4010814b268e17840be80db012a45fc8be8265052208b48bd8f051a0245e204ac1630176052c08c87230c0d007604a817d029601a40108283021616cc13980a502c602ec0bb800b003a131415e8412803b00fc130801d03ed02960348021012a05dc00581630176052c0be85b305ca0a0c08581f501d609bc8268607014a534a04ac14b02fa03c42d9806905ca46b4128809502b2517c2e39362812b052c0788163017605dc0058517028602542a788dd04390d0612c8ee2854b044c1528612867b42ac33990ae866b119425c88e0865b32543938cd8864f0a441168ef503823c1a17dc2fb059d0c761488265045a3cca17dc291045a3cf20d5cd8d0355098e1c3808908ed09060be8386846f060c005402385e61c8c0118456845314240fb825302fa58b429f41c5838a06cc21f41c585e602140d9860722f1021e2d185af08ad01661298a210a11007e31e801f003602e436a88c0803b03ac04387630f76090400e826100b10516085872304a60984364413d8972144407684650a5a051408783590b0e5a244c9898d0ede1dc435987630fda1d743a3856f08f204f424781c50b1600c413182db0e821a7a0fac4010e46104a015c22900564c9c94d948726b20c1417d86d70d9e5402015c02b030616cc6b8801b023e16f4114824705ca429411b863b03e908de2588413046e0dea015d4e300550c662c2908e858f131435784b0837f45040df42c385860b1a0d9c7230366094a179c4c50e4612fa0eac2f319f6034c21a8223037605ac203915723ae0dfc0c28189045e2de40ea8ac906550bde119939a85e70bcc193822d04ca4832179d245243e096491b42ef85de0bcc91c825924990bce14a825f245d0bbe911920d04d2485a175c4cd0dd90b4e8f391f500663ca2167c2cf24310b2e16591b885030b4c9098f350502481a169c2d30066098c91542d39e8209747a642c7858e485a167cf5300664922165cf1b04c6470a163d22f04c63d42161c2c304b209ec79d42c3a41a0a7c7a342c19626043462742bb845607a49679258827304e454842b79daa09a476742b3856e0acc14f82951e590ade8f38f29056247da159cf25045647aa154d0e9053e433a150d0db21ce09ec77342718dc21622125c72d146d02f605e86c30ca907b60f68b1a844f098c86c405d80ba48c47a982632431084614a82b11ea5083e926829f1ec107ae14a82b11ea107760ee91f883d30a7c148921e83bb3cbc14f91ec80bb0174907827b1e79017614f805c81ff1a1c11380fe839f0dac11785fb0c2905861ef839282a703b453d415181da08ba09ac0fb07f2564c41883910ac2054409a858f0c9104d608b960d026a049c1428667248a48bcb3c90ea82a320c49489593259e0fe403b81dd1ec1) (q (ReplayFast.packedGroup 6 0x484c8cb92c10b8245240ca85e30ea2023401a862b140e10d40b580ad847a2de2052d0072016096480640938126041408385508127063c39f87390efe1d540da810d015901be03780d302620292037c0e700de040402381db012616fc06588092caa4d240718139053e3b4c36e8475035104e68378f37024e4332037c0e7014a04c4069806f012502960c181da80df0a4411680d31a12076c052806f2696243c77040a5820216fc1d880cb012e029400140938202076c2df804701962024b2a9349012504c608081ed026203540658f688263040406881db01962212080c09103360194341864126020402079c05701020bda065c0f3019216fc051804f0bba04e40a081310dae05ec037817f030207e45ae80cb265a50320c0c46b023505fe027815f295d05062ee80c901461b9c0d586c1028104e62ee80c9014616fc16686e7229e1b0494e8139028303446a04139859a038c0fc92a5019503ce06486cf014613a49f8932703761b3c0bd81030302032436e81bf01e604e40bf95470ee21d7403b82e1028105fe02382e123d2388c0428ab08273013c023817f02720b843918e23148904e652182e11c4503ce081804f011a011c0bf80e90272325c0798085131641ba09cc139010a46ec8c481c923d109060af819e847f3bec0ec8f5680ff1b6c2ee807e8477044c0868a3c84731bf4074423799c22d0450c80e880d701ac54e8440846b41c41158ecc8453031c1494205840a08a414a8259247508a690782692449087e8dc91bd04d246da0e1c1c320f10876864821b84d2433a10ccee51dc20a5477442119eca084479e4215a386097c8dc4205a4a20c6c9184201a466494c12f921a83ef464c12f918683eb192408b83f8838741cc12f906c834f490c8e681cd232d066e0e1819a8343069c0d041ef81a204820f6c097086613c405141e1a69e41da0c1c0d10305076e140831d0502076c79b82591e85076e140827b053e48220e2c6630345018e03185e28387071411281c2838b0714132822d241507160e2921483a70cb4396871f192d071612e922c8387066c13e82af240d06e617493b51bf1032e02680cb064e57ca0d9c0c90302129a0d8c0c901d6163a0d5c2d303560a7c1a141ab9e4a0a448f441a9859e0bec7ae829f2441069e0d38265045a46da0d3d1c304ba46e2031c59300c61b9a0d1c085027506868e291cd04b246ea0cdc19b24264824134921c8337066c915825f2485066e12c8295246906560de82592285000e318800283170bac001401f803e000a008c0110005014e0298002815f02bc00141898342000a0c3cdb5000506169e7800283071e1400141818302000a0bfc781000505f6981800282f7280400140c18182000a0b8c171000505de327800282e7176400140b98172000a0b1c8f70005056610a8002829722c4001414591a6000a0a1c887000504969ea80028247217c00141219056000a08cc9310005042e9cb8002805b00b400140fd9c0a000a078c4d3000503ae4e0800281cf380400140e59bfa000a06dd3d1000503369898002819314cc00140c78992000a062c4c7000502f629a8002817714dc00140b782f6000a051c5570005027e2aa8002812f1464001409583c6005c335408f8aa6000a03ac0030a32100c0628e0526060f9403a408d8312000a045c0030a324aac066882a80d3000c28c8069105612bc0698dc880d301a403580d10116020e041808d1eaa0a547b3408d85620a7c929408b8006100c28c808b011a025475692531d5e0a44047925a812b000c2018519047208ac74b924b1d32023e24b9662811b000c0458f551ece08947af84c92cc5022e00184030a3200340458f551ece34a46958225018219f47af408b8006100c28c808b1d5a494c75780c1052219f492d408b8006100c28c823904563a5c9258e990cfa0302041d2271e7e08ac90d406980d248f4919822b01a23d2a034c06901a20162034d25304f601a203ec0030a6a031c28c867b107a59a46fe406981a23d9a02cc269050a3d52027c17f0005011e0c2800280871334001403fa19e489c245920a8057432c86c825f21d1008e05e81ec804322fc001401d99e2234468d400ba576000e00181a2800b002c00080051a71002e4aa81e1009d00160e181db1e05000e002802b00050016a718653003a00fc01086810d063a742fa85dd0bae008c0028043297a060c0c382e3066238dc012817300160c141a2809f0bd60cbc28b83ff0d3252c42ef820104c61dbca378e2c8087008474e8077000a007412381830016010c233824908b5010e46b840105ea13aa002c0210d0618ec9a38653013e1a042fa801d0086118c29f82d90362001422d8329008e09cc0c19091001603ac2be4047803a116c31d853f00421a0c2ee81a7016e0902002c63b003a14fc0c382e3000a0902021c6530046027c01086830bae1a0431d810d0a12010ca5e8183030e05cc00583af0e3a138a021c0211d3a13ac11b8653013e0ca416f832a8047010c010802300b2043c0218059008e12fa02cc01d08c5011e0108e9d00ee011c021802305121a0c31d801d023e4d1c0e98885032a3a7434182cd05be13ac0688187066238dc10f82a0808f010c31d85088087008474e8023051218ec00e85c3008614fc129807705b20652021c0210d0618ec9a3801d023e170c74e80230512) (ReplayFast.packedGroup 6 0x10c45388010932023424d85c900120e5c9e981450aca1864013934b113e40f40568149034a1b3404d8d8b04ae022a0b0cecd052a3b520a9c1532196089c7724153832209ec14f90c882a3021416a413d852a096486e40ef818e063402192010339032607681f28117192403085f902a10186077815280bb41e433a905080b32b04676813d1681003e0d680bd001e04e404c86db0daa1b8402e808d01c20db407486fd0066164435c893b0246111c304862909ee4b0c0cc400f818e06b4039808b02be067c01c819d019204dc17186d90dbe016403090c9240e013c06980d108463ef40be883f0896106420492c305de05fc007859d05361882030c4b302b6122c02782c1006a01846ff415b843600aa064c0a502b604a410e40398db61b84138953902c200e4809827708fe066422585bb2599028e06480c5014506c608782a480e301a40388d3b024e04cc13d90ba829f3ba41348ee480e301a40a78d3b02523ba41348ee280d301a4038907504f641e2038c06900e208ac83941af8852564a0d5c42b019e05f20cec19d0356031c6bc8393028a033c09041ab893a06a6b2a8325114e158407e8397001a38320cec19d013212740d0c04f023d067602780c7062d029605281c28337066c68d82951a15066e115829f1cc9065610c82a9056208ac865419186823b820c0c27b050a43a20b5c3030181053e7948f2704d23cb209bc14f026d04e609c82ca811305ac044417f843e0764905416b843e096414a91c6812743a48078fcb242a48b48cc85b9010208cc0188092828f01940a3414f829e096414a91f282c30aac156833920fd053e8f5826923c9051e7b48141a75e1a0a09cc13904b20a7c78c41399e2e09ec8db41318cf2476a08dd1d10cea4932082c66f0209041e0328973275d041633391ce81c709648e340cb85f219241358150810f1fa416e40338586038c01940278066009c07182c28067009c0198f471ea209a47b04033806608ac13d923880674934142922e804f00cc01381eb041d00ce013808700663d44116809f1eb100ce013808700660a7c04f9244810f021c404810b265e032c30b8101808e4d22065c6e10215021e063810a804f009c0658101010e039c0018403012e125c05640878196021c080cea51cd216542bd4087810e040490b81e90196488c99790d1025a1b840ee40878202032c0138087114e4b3c92682910576027c24b40879df2041440880871bbd0416274810101960eb408596790e764b3c83e812721e904060658f3b1ec2038e2ca83910b2a58f407240cb80ee3cec00880c71a3e174401380ad10223be46ef40ad81ca030402083970aca158448a846c80770a5413490d121be00ec0b040a5814a09a414a906a814b41d412c907080d30adc768404d87da013202cc0a500b2080414a82692421016602c80691061016605280591e9608ac91940a5a47a02947b3827b24a50296052923d015a489c12c8200815b00ec9e940a58376496c929843b23be19c404f80d30d0a3f5c20c938d0275022610a91ce80e30a141348ed080df064424a808904b209a413d8ebd10623f0a030c32306422ada01ac23b150900460088035009b00ec41880d30289004601a801101aa01340854011837600d4008813f0b2a039c1c8401180ee3c7401a8011110a0182008c0c9006a033c03b8f1d1e9a110c7ad866500de03ac68b8d15027600440a3406f836200d2030c499047d013604b9290806b06ec030803500de023402680d301a23db40529007201a3da420b81770036002c031c1d3027501360dd8035009a401c806829f1d7d0136030806f03b616fc02681bb019e002c031867902761d440b5406383b6110c90981c5248d018601a809100c60184116822501a24022030c063012200d4068806080c7024401a8709012200d40689011052a401a01ac035035e01c417f807100c64cdc0cd407180de018c0568f6902ee01c40dd80a701e2039c06981fd02d60754336813a815b01bc05692cd037600d40d080cb038244d2065c1a100de02b496681bb006a07040ca40ad814e085a038c0ad00de018c0dd8071006902b601a81bb239a07349214071814e01c40f391cd259a518a038d1cd19f6518a031c1bb006a013403181cb1e9901b668e80fc80c701bc053804d037600d408e809101e2039c33c81fd0276018c14f84151eb1018e0e58f36806f011c12040358376029c0568063232e204401a809101aa3d3408281ab026607840364035808e1734038806f1aca032c8a485e30ea2057c01a8037029e101c0a89076819735940de91cd03b2490a031c0ad01960a54031929d2335018e05380ad01960a7c07180651ed2018c36b815f033a046c0bd4063815a16fc037806281c701bc04880d51e1a345c68a8047102202f408280e309424d3c0608ed303ea52f4a9c838309ea4502071c0e3007a59141f584aa819702b405391891022032c04880d51e6e04040d58105a2961b5c0bd4101825a04cc866934f20dd032e2e691bb1aca44d406581d92439032e6b2804700de45242f1875102be067c01a8a07086a05ac2038e8720dd02b6037819b03b606840659189258217048a485e30ea2023401a8a07086a05ac18a80ac8197032c0ed81a1033601bc12c9195258217048a485e30ea2023401a8a07086a05ac0c880ac8197076c0d0819b00de)))) (q (q (ReplayFast.packedGroup 6 0x10c063800f002a007c05280cb0111007e0bc801f03c5005600a81610c92032caa6401580e60a7c1158235019646f2007c00500061b7c09786e10086003c0398035016e0652007c003000a0cec1ee83010dbe379409780db035a00b437986e10086003c027802700ba005406591ce804f02dc00286df025e06b40638649004a408200ac6750cb6085408391d2801f084479a84751da1000e02780430006003c0638027013e0052013c179003e19aa00ac0030bea010c063800f004e4f4c0468451011e02dc00286d90dc2065404586f51cc24ebc221843d002a0354280846d11de026c93040278086031c00680092ac60ec49d785610ad618dc33580fd0bca025c955855d00d5003e001800f00860014370809927a6011441781af085e031c0478033009e010c00286e10132011403484990dbe1b64063818d0072009c17196130362359a013c0270116504499840398212046a019c00d013a093495e400f8006077c00740278c92018439682f8801f034c04680d1009e010c00286e101121b6406383170056022c7309151004a4c0433c8675201e01540494003801e013400286e10006003c07a86df0086031c10282ef009e1bf418b8b4119c2043c015400f800a1b840018099001e06ac072400f808600143708099093200cc9488047041203d411481cf00de04ea001c0050dc2010c063800300ca05e400f80d3228a4ebc6af822302de08a409d8495011a011c02780a9062e01640a285fd007643d2001c043018e001436f8027001e19b400188a7007206a40208d270dfa3494056404199c201040898c7c8083229c67b8cf5015900e602180768007010c013866d000a1b7c37082cd018e12cc001822b00820842001c043004e001436f86e1018e000c336813b011a011c20a92250dfa338407483351581003e0218027000a1b7c37082cd018e12cc00780030072012490a81050345012615886672432010637e808d008e013c11b80ed158100e67a78f350cce068a01ac12720f20ac4836400f8086031c40880050dc2126435b4005800a010402180c7001e000c01c807d006a15c403a8650806b003c0028041006900e620180bd0b9e048a01ac003001605cc067806c801f010c0638041001e07ea00fc065275e034407e400f81a601040058005813e001402180c7001e2044a628043018e003c01c801f000a00d4027802500ca4ebc0bc809502dd00963098c71021a2cd200fc0050086031c0078811028e5312002c039006a010c063800f1022023436d86d51ed222142df8809017a002400f8e610b9e02d420480490bba01fc01282772aea0012024c04f0092009434b82fd030a022a024cd7b0115007e0078043018e202400a80bd00723da436d8049006a0104046843d010a07f407083090a0211b400f80ef0846022c0808d3b269603fc0968eb88203031c2118043022e011c309805e81df383c14b9342803f023400f8641009e0d9a070c043018e003c4088039110a3da401a8041105a0544211408581b64e4c1454049807200d402180c7001e010404686f50de60c2c2798085275e110c2e2806502ea064c02485dd011706c405440858086003c01c80c709fa13cc01a80410b9e3e54024c2b3033604b468940398086003c997819c806b010c063800f007220247b486db006a011c9a48d3b053e3b0c23a8eec8073010402181950086003c0638065275e3fdc01a8811007242f414a90c0807339840218039052a427c87c90f705721c3c0428c6c807343a40e8909a806b010c063800f1022010485c9099006a074486740358086031c7b488091dc204cc080901c801f010c02080b7006a00e409886db21aa022c070808d001e03bc145823921a1003e36a804121ae1b6c86a808d0086031c00980e90dfa434433d8e6121a61c3c0248047001d00e60218131016e010401a81530116038436a86db011a04a401c82590cf2438c87281a3002603a437e90df0cf63984870870f010a325a01cc04302be011c0cf902100720be2094d0ab04b242a2070c36d215642a412c90a6811742f485d8259217100d60208043018e12cc09a804701c2013c09b808b00e600d412083211bfe04a41b6904e826f043c08983351469038602780c700860214211408b8116038209ac04f011a135c04680c7058104c60208043016e00ac04c8137025200dc052402b805604f40ad90c8809330840248c9e825f06b46f280fa81df164430485e301b6078a05bc0c70341022e1b6813880e3031c02193c08083010c045804110624b3cb19873b00d201c409a80b701dd046e0a78ee28213060486e822b21b1010604581ef008103d607a86730cda04c207ac1050235010602080f5025e022c021807102120562097c08b029203ba07ac08b0082010c07a819d00e103d607a8043025e0114984964504ea05ac14c40f58116010402180c7013e02dc07a80ef072e01c42b29035048a0574286414982da0482020c043011648040208123127603920a2c10f004504be0218499061e0c0421c82a708720c4c1808043093211442fa8221028a1a140978649045235f41038d84828b13fc276920127ba4b3a045c1490116010c0a2808b018e010c453809710120ec49d7856d0ac203f40288dcf08820c443724149818e010c4538149275e2a7407e41498086022c0a2c009102a4804372408b818e) (q (ReplayFast.packedGroup 6 0x1b2a008c00b097200cc135804703fe044407d8653235e00fc20381ad0ac5002e0278483023e09ac00580010405002e02384b904d638a4715800b0181001e010813f0b2a013c003818d0021001e0d980070026013c9968968800f048409f80210b2a004c2cf819303e2019c0034011819a042a003c027018100060018033002201ec06980d103060fa41f18001000e02fc7dc91f723d6400c20b803103720ba489587e7253e1d3c16d857f1051001e008807b01a603440c1804300020fa41f180470216039c19d801f003200a4015802f242a490c807919921d200c40c782330256001c83c80d701f100be33c841705ba40248c580f30fc900ae0238fa51fa63e240958f7f007e07047cb40298022060c1f483e31c62068200cd1cf1f62105c8de40018022060c1f483e301a2034c02780190ce6010c01c8001005221048b490012376413c0c78057010200bc09590a71c620b7406e87e701ae1ce2014cfa91f5e11c47ba40018022034c06881830052010c01c804707c600fc00c83e901ce0004085833b003e387c20b802a80730044069818307c600e401e8029008e07347d181d91f1600fc2388f72807b07347cf4039803200e40e6803d0022060c1f19189005200643398047009e076488092d5007e463c822858302560bb484c85ab0082464201ec011003219cc043881e80530064339801103060f8c0698033007a00a40228039039a45e2014c0291f4d01160e68f9c807b4a740c140198022060c03c8019007a1734965401981a20064021d3a301e100fe14e80fa80330064008818307d20f8c023803f01f60a744a9403f807e42ac8e6812b20a10066008818307c60fa4023807b25d6006401f91b9239a11c48284041894a047a01fc1a7039a461c2389046807b00cc8d681cd22f900e633b8840806700d4019803b007a0234054804f01160b340468003009e008c02382e101d2220401f832f0d621b9c34c8038807f14bc0748881065e0ad201ec003009e0044166808d017604940a580b909d2062c95b811f03ae034422680a1034900ee001811c806705dc01a801b011a0b8407482d905c2030c01940399192159a01bc693146d00d6001800d002100ce17091a4805b135c160402b85e2071c8b44029908246a2013c14d070a00a2010c3f503b5007e0468013001a04ec031801b017206dc211801d823e005619e86790cea43a2009c0030021002e06f9645261200f4005400f811a013c011834b0042140c0ab876124d659740b280a9014e0622006c00d0bc2521a006c00d0bc2000c973800f0b3638c2007ce9d25ce061c00989fd2631003605e8047009e000c07580150026023474e862d001a27f400780e9003a339456289790c69007600e8ab70b52290a00ec321003a27eca42401d84aa2cda007c9fd001a3a74316808d00260074391800f04aa2c4a007c5310b52003a00ec9fd0006065c16685e12b4a023400f801d193e2c6c54d810f0d51007e28b85131561007619189fd001a4b9c2fa801d157208ec522820d0a5e1dbc3b888450e8e1bfc34c81190d6249f200ec323125e27f40068003032e0b3400e86af167100760018197059a084c31d8bf704c2283a006c0031d3a18b40468013003a003462b8b0d151a24bc4fe821318e900363918aff14fe0d64298801f24d6213c2c3816711ce0034627401f8ec2375a00ec00301d22c2c5458c81125e0c84495853124d6213c2c3816711ce0034639401580264b9c74e8d730ae64c6436685990231003e0748b13152622f4627400d82061ac40bd40098006058a002c0e70007010c00286e10012031c001800d001e0054408801d003e07344ef82951e2d007e78582951e0d007611582b12372072c8c340158086002400286e1018e000c006800f1022005479c918b039646f200ac0430012001436c86e1018e000c006800f0106204436f868302d24ebc192804b032a00547a791cf0396466200ac29f04223c3c78f8ec10d1216dc15f8233036a1dec3be8757100602cc08786bc801f01940a0400d801200143708043001a003c10f80e3239d003e0048043000a1b8404c800f014a1b7c1028475000a1b8400480430132003c05280710056036400686d9018e482c913803f0b6a016c04680d101a640247e18081005e0e943e887d30e721d5c4cd82610161003e0218036801b001402180090dc202640068269042a07640e681bd1aca07da006c0050dc200240218099001a0a548e181d9039a06f46b29192801b026410f81d9039a44c46b291848013003c02180050dc2000c00a8499018e01dc0068811114e33f400e808f0011003624c8077001a009ca81801e804f01dc24c8ef71e8a076478c401f84d23d8c1278685085e0352006c00d04d23c3c77e81c1277d00364838ef68013025c05682c927a606bc00680090cf9003e02180050dc2000c00a800f008a045200ac1df0d09003e00286e10086031c00780691b36366404f88a7002a02b2007c003000a1b8434280b7003e003c3088d10803f344c0938dbe801f010c9e980092b26166c24c80050dc2031c04782c900a215b496586b68007001436f86e10086000c379833b07ba00b40d68143051604bc6f28301001e05c400a82f90c921c9c0644015a7a60024006859b25ee06bc034808f0cfa0b22007c0050dbe000c6f2812f0516036c0d6802d0dc2) (ReplayFast.packedGroup 4 0x552002c001008e023454b82e1035a2b04191800b156a00841058ac304c24a9c5334001800a023405e8001000e003c00a800901510056000808d009e0054009400f8066002c0878625017a0014046832f001203a2003c00100660014005808d009e03b41188c9b0a5e189425c82e7135d00060008013018a0e9c0038052800b001413680330dd2002a002c0050036004c051833b003e0c8400580ed001e043463f40058066007c190800b000a07946714005800200cc190800b000a0234023804f0026000c05c80af004a017c08f8091253a082c92b8318803f1c34190800b0026007c0bb872301da003c0868c7c80431c34023804f0e46016200fc70d001603b4326800b0696023401980a9141e005c13382928017023402780350006002c08e8022801700d400580210642007c027801b166a18d45844021803e013c0468013001a2c5a00fc01f0ca6023402780130076008c00d80158172047c0168014803f000c396811d003e013c0058321166e18d4585401f809e194c046801b02ee008a005c04f011a011c51b801f045e00d45208003001602ac0bb86d0803f011c0278013003e0034520401f809e011c00b8a43011a092a008c72d0b01002e25c826b0ca607fc02780470016004482980ed003228ec2fd91d7023a158a00cc26b063e))) (q (ReplayFast.packedGroup 2 0x13c009800701720072003c00b0006011c0008005003208bc00b80108007001c0018001008e047455b40078e5a00160008047011a2a5c0048ac3000a05dc1514005808e00040468a97000a03dc003800a8013001407b8001008e023454b800b0036001e1b88ab4800b00140008047011a2a5c0d68ac10036) (q (ReplayFast.packedGroup 1 0xc0468007153600140278013003602e401b801c800f0004023808d00061c3401d88808007001400080470006006c0bb8010800700140058003021e) (ReplayFast.packedGroup 0 0x4c00680470002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40158 : (runProg 6 (evenMask 217) (s40158,get4 s40158 0) p40158).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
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
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [12] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [12] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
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
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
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
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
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
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h12 h20 h42 h64 h72 h76 h80 h88 h91 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s40158 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3733,(R Z7108 u88 88),(R u1 Z3 1)⟩,⟨Z1096,Z4688,Z7716,Z1096⟩,⟨(R u45 Z1880 45),Z5583,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2762,Z6422,Z2762,Z2762⟩⟩,⟨⟨(R u1 Z195 1),Z4152,Z7307,(R u1 Z195 1)⟩,⟨Z1321,(R Z5128 u91 91),Z1321,Z1321⟩,⟨(R u42 Z2162 42),(R Z5707 u91 91),(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),Z6588,(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4350,Z7491,(R (R Z511 u76 76) u106 106)⟩,⟨(R u93 Z1487 93),(R Z5248 u91 91),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2328 109),(R Z5982 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3201,Z6803,Z3201,Z3201⟩⟩,⟨⟨(R u80 Z813 80),(R Z4500 u91 91),Z7582,(R u80 Z813 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5462,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2523 49),Z6182,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3506,Z6918,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3799,(R Z7180 u104 104),(R u65 Z31 65)⟩,⟨(R Z1143 u88 88),Z4718,Z7751,(R Z1143 u88 88)⟩,⟨Z1947,Z5607,Z1947,Z1947⟩,⟨Z2781,(R Z6458 u88 88),Z2781,Z2781⟩⟩,⟨⟨Z292,Z4187,Z7328,Z292⟩,⟨Z1349,Z5152,Z1349,Z1349⟩,⟨Z2230,Z5743,Z2230,Z2230⟩,⟨(R u124 Z2973 124),Z6640,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R (R Z562 u76 76) u91 91),Z4387,(R Z7510 u88 88),(R (R Z562 u76 76) u91 91)⟩,⟨(R u29 Z1503 29),Z5272,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2364 109),Z6014,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u64 Z3267 64),(R Z6824 u88 88),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z926,Z4532,Z7618,Z926⟩,⟨(R Z1788 u39 39),Z5498,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2557 113),Z6208,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3572,(R Z6963 u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R Z7215 u88 88),(R u65 Z68 65)⟩,⟨Z1169,Z5069,Z7789,Z1169⟩,⟨(R u103 Z2021 103),Z5645,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2823 103),Z6494,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u72 Z334 72),Z4215,Z7347,(R u72 Z334 72)⟩,⟨Z1381,Z5188,Z1381,Z1381⟩,⟨(R u42 (R u12 Z2255 12) 42),Z5782,(R u42 (R u12 Z2255 12) 42),(R u42 (R u12 Z2255 12) 42)⟩,⟨(R u124 Z3028 124),Z6742,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4434,(R Z7531 u104 104),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1535 93),Z5308,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6058,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3326,(R Z6848 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u20 Z990 20),Z4565,(R Z7649 u88 88),(R u20 Z990 20)⟩,⟨Z1825,(R Z5523 u91 91),Z1825,Z1825⟩,⟨(R u113 Z2605 113),Z6266,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3618,Z6994,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4123,Z7241,(R u65 Z116 65)⟩,⟨(R u20 Z1206 20),Z5105,Z7835,(R u20 Z1206 20)⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z5670 u91 91),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u64 Z2848 64),Z6542,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u65 Z446 65),Z4248,Z7366,(R u65 Z446 65)⟩,⟨(R u20 (R u12 Z1430 12) 20),Z5226,(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨(R u45 Z2308 45),Z5858,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 Z3098 124),Z6769,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z722,(R Z4471 u91 91),Z7555,Z722⟩,⟨(R u93 Z1593 93),Z5438,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2506 113),Z6118,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3451,Z6869,Z3451,Z3451⟩⟩,⟨⟨(R u20 Z1006 20),Z4604,(R Z7678 u88 88),(R u20 Z1006 20)⟩,⟨Z1847,Z5547,Z1847,Z1847⟩,⟨(R u124 Z2671 124),Z6382,(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3674,(R Z7045 u104 104),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,Z7131,(R u65 Z19 65)⟩,⟨Z1111,Z4694,Z7734,Z1111⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5589 u91 91),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2769,Z6430,Z2769,Z2769⟩⟩,⟨⟨Z267,Z4167,Z7311,Z267⟩,⟨Z1328,(R Z5134 u91 91),Z1328,Z1328⟩,⟨Z2199,Z5713,Z2199,Z2199⟩,⟨(R u49 Z2895 49),(R Z6604 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z516 12),Z4356,Z7495,(R u12 Z516 12)⟩,⟨(R u93 Z1491 93),(R Z5254 u91 91),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2332 45),Z5990,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3208 u128 128),Z6809,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z4510 u91 91),Z7590,(R u80 (R u72 Z823 72) 80)⟩,⟨(R u42 Z1723 42),Z5468,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u49 Z2529 49),Z6189,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3528,Z6926,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3817,Z7185,(R u1 Z36 1)⟩,⟨(R Z1147 u88 88),Z4730,Z7761,(R Z1147 u88 88)⟩,⟨Z1956,Z5615,Z1956,Z1956⟩,⟨Z2785,(R Z6466 u88 88),Z2785,Z2785⟩⟩,⟨⟨Z314,Z4198,(R Z7334 u88 88),Z314⟩,⟨Z1355,Z5159,Z1355,Z1355⟩,⟨Z2237,Z5749,Z2237,Z2237⟩,⟨(R u124 Z2985 124),Z6660,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u12 Z568 12),Z4404,Z7515,(R u12 Z568 12)⟩,⟨(R u29 Z1507 29),Z5279,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2385 45),Z6022,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u64 Z3274 64),(R Z6831 u104 104),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R Z932 u84 84),Z4537,(R Z7633 u88 88),(R Z932 u84 84)⟩,⟨(R u103 Z1797 103),Z5504,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2576 49),Z6218,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3578,(R Z6972 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z87,Z3876,Z7220,Z87⟩,⟨Z1173,Z5089,(R Z7800 u104 104),Z1173⟩,⟨(R (R u103 Z2025 103) u104 104),Z5652,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u103 Z2830 103),(R Z6504 u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z343,Z4220,Z7353,Z343⟩,⟨Z1385,Z5209,Z1385,Z1385⟩,⟨(R u124 Z2274 124),Z5803,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3037,(R Z6752 u88 88),Z3037,Z3037⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4448,Z7537,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1555 29),(R Z5419 u91 91),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u64 Z2441 64),Z6068,(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨Z3337,Z6853,Z3337,Z3337⟩⟩,⟨⟨(R u20 Z994 20),Z4571,(R Z7655 u88 88),(R u20 Z994 20)⟩,⟨Z1829,(R Z5530 u91 91),Z1829,Z1829⟩,⟨(R u113 Z2615 113),Z6278,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3633,(R Z7009 u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4134,Z7246,(R u65 Z126 65)⟩,⟨(R u20 Z1214 20),Z5113,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u109 Z2122 109),(R Z5676 u91 91),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2852,Z6552,Z2852,Z2852⟩⟩,⟨⟨(R u42 (R u12 Z463 12) 42),Z4314,(R Z7371 u104 104),(R u42 (R u12 Z463 12) 42)⟩,⟨(R u29 Z1469 29),Z5233,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2315 109),Z5865,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3102 124),Z6773,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4478 u91 91),(R Z7568 u88 88),(R Z748 u16 16)⟩,⟨Z1606,(R Z5443 u91 91),Z1606,Z1606⟩,⟨(R u113 Z2510 113),Z6132,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3456,Z6876,Z3456,Z3456⟩⟩,⟨⟨(R u20 Z1013 20),Z4615,Z7690,(R u20 Z1013 20)⟩,⟨Z1854,Z5554,Z1854,Z1854⟩,⟨(R u113 Z2708 113),Z6394,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3691,(R Z7056 u88 88),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,Z7152,(R u65 Z23 65)⟩,⟨Z1118,Z4703,Z7739,Z1118⟩,⟨Z1928,(R Z5596 u91 91),Z1928,Z1928⟩,⟨Z2773,Z6438,Z2773,Z2773⟩⟩,⟨⟨(R u72 Z277 72),Z4172,Z7317,(R u72 Z277 72)⟩,⟨Z1335,Z5139,Z1335,Z1335⟩,⟨Z2212,Z5720,Z2212,Z2212⟩,⟨(R u113 Z2933 113),(R Z6612 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z520 12),Z4367,(R Z7502 u88 88),(R u12 Z520 12)⟩,⟨(R u93 Z1495 93),Z5259,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 (R u42 Z2336 42) 45),(R Z5998 u104 104),(R u45 (R u42 Z2336 42) 45),(R u45 (R u42 Z2336 42) 45)⟩,⟨Z3237,Z6813,Z3237,Z3237⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4515,Z7595,(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1759 u106 106),Z5475,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2549 113),Z6193,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3538,Z6949,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3852,Z7204,(R u1 Z42 1)⟩,⟨Z1152,Z5059,(R Z7773 u104 104),Z1152⟩,⟨(R Z1971 u104 104),Z5621,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2815,(R Z6474 u88 88),Z2815,Z2815⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4204,(R Z7338 u88 88),(R (R Z323 u8 8) u39 39)⟩,⟨Z1359,Z5164,Z1359,Z1359⟩,⟨Z2241,Z5757,Z2241,Z2241⟩,⟨Z2999,Z6676,Z2999,Z2999⟩⟩,⟨⟨(R u12 Z575 12),Z4420,Z7522,(R u12 Z575 12)⟩,⟨(R u93 Z1527 93),Z5284,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2398 45),Z6035,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u64 Z3284 64),Z6836,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R u20 Z941 20),Z4546,(R Z7637 u88 88),(R u20 Z941 20)⟩,⟨Z1815,Z5511,Z1815,Z1815⟩,⟨(R u49 Z2586 49),(R Z6246 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3593,(R Z6976 u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3881,(R (R Z7230 u88 88) u104 104),(R u1 Z91 1)⟩,⟨(R Z1195 u88 88),Z5093,(R Z7805 u104 104),(R Z1195 u88 88)⟩,⟨(R u103 Z2029 103),(R Z5658 u91 91),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2835,Z6514,Z2835,Z2835⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4234,Z7357,(R u80 (R u72 Z384 72) 80)⟩,⟨(R u20 Z1415 20),Z5216,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u45 Z2298 45),Z5809,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3081 124),(R Z6756 u104 104),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z671,Z4454,(R Z7543 u104 104),Z671⟩,⟨(R u29 Z1565 29),Z5427,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2457 u16 16),Z6076,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3375,(R Z6858 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u20 Z998 20),Z4583,(R (R Z7662 u88 88) u104 104),(R u20 Z998 20)⟩,⟨Z1833,Z5536,Z1833,Z1833⟩,⟨Z2628,(R Z6356 u88 88),Z2628,Z2628⟩,⟨Z3644,(R Z7014 u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4139,Z7251,(R u65 Z130 65)⟩,⟨(R u29 Z1255 29),Z5117,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u42 Z2151 42),(R Z5694 u91 91),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z2856,Z6564,Z2856,Z2856⟩⟩,⟨⟨(R u42 Z478 42),Z4327,Z7378,(R u42 Z478 42)⟩,⟨(R u29 Z1474 29),Z5237,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2319 109),Z5958,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6794 u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 Z757 80),(R Z4491 u91 91),(R Z7572 u88 88),(R u80 Z757 80)⟩,⟨(R u80 Z1638 80),(R Z5450 u91 91),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2514 113),Z6150,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3463,Z6903,Z3463,Z3463⟩⟩,⟨⟨(R u29 Z1056 29),Z4620,(R Z7697 u104 104),(R u29 Z1056 29)⟩,⟨Z1864,Z5572,Z1864,Z1864⟩,⟨(R u113 Z2720 113),Z6406,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3712,Z7084,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3773,(R Z7176 u88 88),(R u65 Z27 65)⟩,⟨Z1128,Z4708,(R Z7745 u104 104),Z1128⟩,⟨Z1940,Z5602,Z1940,Z1940⟩,⟨Z2777,(R Z6450 u88 88),Z2777,Z2777⟩⟩,⟨⟨(R u72 Z288 72),Z4182,Z7322,(R u72 Z288 72)⟩,⟨Z1344,Z5146,Z1344,Z1344⟩,⟨Z2220,Z5738,Z2220,Z2220⟩,⟨Z2946,(R Z6624 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z556,(R Z4376 u91 91),(R Z7506 u88 88),Z556⟩,⟨(R u93 Z1499 93),Z5266,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2357 109),Z6006,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3260 u128 128),(R Z6820 u88 88),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z883,Z4520,(R Z7606 u104 104),Z883⟩,⟨(R Z1763 u106 106),Z5480,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2553 113),(R Z6202 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3564,Z6954,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3856,Z7208,(R u65 Z64 65)⟩,⟨Z1160,Z5063,Z7782,Z1160⟩,⟨Z1975,Z5639,Z1975,Z1975⟩,⟨(R u103 Z2819 103),(R Z6482 u88 88),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u72 Z329 72),Z4210,Z7343,(R u72 Z329 72)⟩,⟨Z1369,Z5182,Z1369,Z1369⟩,⟨(R u42 (R u12 Z2246 12) 42),Z5777,(R u42 (R u12 Z2246 12) 42),(R u42 (R u12 Z2246 12) 42)⟩,⟨(R Z3020 u60 60),(R Z6723 u104 104),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u12 Z585 12),Z4427,Z7526,(R u12 Z585 12)⟩,⟨(R u93 Z1531 93),Z5302,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2412 109),Z6050,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3319,Z6842,Z3319,Z3319⟩⟩,⟨⟨(R (R Z984 u84 84) u91 91),Z4551,(R (R Z7644 u88 88) u104 104),(R (R Z984 u84 84) u91 91)⟩,⟨Z1821,Z5519,Z1821,Z1821⟩,⟨(R u49 Z2591 49),Z6256,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3614,Z6986,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3885,(R Z7236 u88 88),(R u1 Z101 1)⟩,⟨(R Z1199 u88 88),Z5100,Z7818,(R Z1199 u88 88)⟩,⟨Z2047,(R Z5663 u91 91),Z2047,Z2047⟩,⟨Z2844,Z6534,Z2844,Z2844⟩⟩,⟨⟨(R u1 Z408 1),Z4239,(R Z7362 u104 104),(R u1 Z408 1)⟩,⟨(R u20 (R u12 Z1421 12) 20),Z5221,(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨(R u45 Z2303 45),Z5816,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3088 124),Z6761,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R Z695 u16 16),Z4466,Z7549,(R Z695 u16 16)⟩,⟨(R u29 Z1569 29),Z5432,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2490 49),Z6084,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3432,Z6864,Z3432,Z3432⟩⟩,⟨⟨(R u20 Z1002 20),Z4599,(R Z7670 u88 88),(R u20 Z1002 20)⟩,⟨Z1837,Z5541,Z1837,Z1837⟩,⟨Z2660,Z6368,Z2660,Z2660⟩,⟨Z3651,Z7029,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4146,(R Z7266 u104 104),(R u72 Z174 72)⟩,⟨(R u93 Z1299 93),Z5123,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u42 Z2158 42),(R Z5700 u91 91),(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R u64 Z2860 64),Z6578,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4334,Z7386,(R (R Z507 u76 76) u106 106)⟩,⟨(R u29 Z1483 29),Z5243,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2323 109),Z5974,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6798 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 Z806 80),(R Z4495 u91 91),Z7578,(R u80 Z806 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5455,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2518 113),Z6170,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3496,Z6907,Z3496,Z3496⟩⟩,⟨⟨(R u93 Z1077 93),Z4679,(R Z7707 u104 104),(R u93 Z1077 93)⟩,⟨Z1868,Z5577,Z1868,Z1868⟩,⟨Z2749,Z6414,Z2749,Z2749⟩,⟨Z3718,Z7088,Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3735,Z7122,(R u1 Z8 1)⟩,⟨Z1101,Z4690,Z7724,Z1101⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5586,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2763,Z6424,Z2763,Z2763⟩⟩,⟨⟨(R u65 Z232 65),Z4155,(R Z7308 u88 88),(R u65 Z232 65)⟩,⟨Z1322,(R Z5129 u91 91),Z1322,Z1322⟩,⟨Z2189,Z5708,Z2189,Z2189⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),Z6592,(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z512,Z4351,Z7492,Z512⟩,⟨(R u93 Z1488 93),(R Z5249 u91 91),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2329,(R Z5984 u88 88),Z2329,Z2329⟩,⟨(R Z3205 u128 128),(R Z6806 u88 88),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z4506 u91 91),Z7583,(R u80 (R u72 Z817 72) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5463,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),Z6184,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3512,Z6919,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3811,Z7181,(R u65 Z32 65)⟩,⟨(R Z1144 u88 88),Z4719,Z7754,(R Z1144 u88 88)⟩,⟨Z1948,Z5608,Z1948,Z1948⟩,⟨Z2782,(R Z6460 u88 88),Z2782,Z2782⟩⟩,⟨⟨Z293,Z4188,Z7330,Z293⟩,⟨Z1350,Z5153,Z1350,Z1350⟩,⟨Z2231,Z5745,Z2231,Z2231⟩,⟨(R u124 Z2976 124),Z6654,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R (R Z563 u76 76) u91 91),Z4399,Z7512,(R (R Z563 u76 76) u91 91)⟩,⟨(R u29 Z1504 29),Z5273,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2365 109),Z6016,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u64 Z3268 64),(R Z6826 u88 88),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z927,Z4534,Z7619,Z927⟩,⟨Z1789,Z5499,Z1789,Z1789⟩,⟨(R u113 Z2558 113),Z6210,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3574,Z6964,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3873,Z7216,(R u65 Z69 65)⟩,⟨Z1170,Z5071,(R Z7797 u104 104),Z1170⟩,⟨(R u103 Z2022 103),Z5646,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2827 103),Z6496,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z4216,Z7348,(R u103 (R u72 Z335 72) 103)⟩,⟨Z1382,Z5189,Z1382,Z1382⟩,⟨(R u42 (R u12 Z2257 12) 42),Z5784,(R u42 (R u12 Z2257 12) 42),(R u42 (R u12 Z2257 12) 42)⟩,⟨(R u124 Z3030 124),Z6748,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4435,Z7532,(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1536 93),Z5309,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6062,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3327,Z6849,Z3327,Z3327⟩⟩,⟨⟨(R u20 Z991 20),Z4566,(R (R Z7652 u88 88) u104 104),(R u20 Z991 20)⟩,⟨Z1826,(R Z5526 u91 91),Z1826,Z1826⟩,⟨(R u113 Z2612 113),Z6267,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3619,Z6995,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4124,Z7242,(R u65 Z117 65)⟩,⟨(R u20 Z1208 20),Z5106,Z7844,(R u20 Z1208 20)⟩,⟨Z2083,(R Z5671 u91 91),Z2083,Z2083⟩,⟨(R u64 Z2849 64),Z6546,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u65 Z447 65),Z4250,Z7367,(R u65 Z447 65)⟩,⟨(R u124 Z1452 124),Z5229,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2312 45),Z5859,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R u124 Z3099 124) u128 128),Z6770,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z724,(R Z4472 u91 91),Z7558,Z724⟩,⟨(R u93 Z1594 93),Z5439,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2507 113),Z6120,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3452,Z6870,Z3452,Z3452⟩⟩,⟨⟨(R u20 Z1007 20),Z4606,(R Z7680 u88 88),(R u20 Z1007 20)⟩,⟨Z1848,Z5549,Z1848,Z1848⟩,⟨(R Z2677 u84 84),Z6384,(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3675,Z7049,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,Z7138,(R u65 Z20 65)⟩,⟨Z1114,Z4695,Z7735,Z1114⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5592 u91 91),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2770,Z6432,Z2770,Z2770⟩⟩,⟨⟨(R Z269 u8 8),Z4168,(R Z7312 u104 104),(R Z269 u8 8)⟩,⟨Z1329,(R Z5136 u91 91),Z1329,Z1329⟩,⟨Z2209,Z5715,Z2209,Z2209⟩,⟨(R u113 Z2921 113),(R Z6606 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z517 12),Z4362,Z7496,(R u12 Z517 12)⟩,⟨(R u93 Z1492 93),(R Z5256 u91 91),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2333 45),Z5992,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3209,(R Z6810 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z4511 u91 91),Z7591,(R u80 (R Z826 u76 76) 80)⟩,⟨Z1735,Z5469,Z1735,Z1735⟩,⟨(R u49 Z2530 49),Z6190,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3531,Z6946,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3823,Z7186,(R u1 Z37 1)⟩,⟨Z1148,Z4731,(R Z7769 u104 104),Z1148⟩,⟨Z1957,Z5616,Z1957,Z1957⟩,⟨Z2786,(R Z6468 u88 88),Z2786,Z2786⟩⟩,⟨⟨Z317,Z4200,(R (R Z7335 u88 88) u104 104),Z317⟩,⟨Z1356,Z5160,Z1356,Z1356⟩,⟨Z2238,Z5752,Z2238,Z2238⟩,⟨(R u124 Z2987 124),Z6664,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u12 Z569 12),Z4414,Z7516,(R u12 Z569 12)⟩,⟨(R u29 Z1508 29),Z5280,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2386 45),Z6024,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 Z3278 64),Z6832,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R Z933 u84 84),Z4538,(R Z7634 u88 88),(R Z933 u84 84)⟩,⟨Z1799,Z5505,Z1799,Z1799⟩,⟨(R u49 Z2577 49),Z6238,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3579,(R Z6973 u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z88,Z3878,Z7221,Z88⟩,⟨Z1174,(R Z5090 u91 91),(R Z7801 u104 104),Z1174⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z5653 u91 91),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2831,Z6506,Z2831,Z2831⟩⟩,⟨⟨(R u103 Z346 103),Z4230,(R Z7354 u104 104),(R u103 Z346 103)⟩,⟨Z1386,Z5211,Z1386,Z1386⟩,⟨(R u124 Z2276 124),Z5805,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3042,Z6753,Z3042,Z3042⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4450,(R Z7539 u104 104),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1556 29),Z5420,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u64 Z2443 64),(R Z6070 u104 104),(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨Z3339,Z6854,Z3339,Z3339⟩⟩,⟨⟨(R u20 Z995 20),Z4572,(R Z7657 u88 88),(R u20 Z995 20)⟩,⟨Z1830,(R Z5531 u91 91),Z1830,Z1830⟩,⟨(R u113 Z2616 113),Z6350,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3635,(R Z7010 u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4135,Z7248,(R u65 Z127 65)⟩,⟨Z1216,Z5114,Z1216,Z1216⟩,⟨(R u109 Z2128 109),(R Z5678 u91 91),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2853,Z6556,Z2853,Z2853⟩⟩,⟨⟨(R u12 Z471 12),Z4318,(R Z7372 u104 104),(R u12 Z471 12)⟩,⟨(R u29 Z1470 29),Z5234,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2316 109),Z5868,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u124 Z3103 124) u128 128),Z6774,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨Z750,(R Z4479 u91 91),(R Z7569 u88 88),Z750⟩,⟨(R u64 Z1621 64),(R Z5444 u91 91),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u113 Z2511 113),(R Z6140 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3458,Z6887,Z3458,Z3458⟩⟩,⟨⟨(R u20 Z1014 20),Z4616,Z7691,(R u20 Z1014 20)⟩,⟨Z1858,Z5555,Z1858,Z1858⟩,⟨(R u113 Z2713 113),Z6396,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3707,Z7064,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3764,Z7165,(R u65 Z24 65)⟩,⟨Z1119,Z4704,(R Z7741 u104 104),Z1119⟩,⟨Z1931,(R Z5597 u91 91),Z1931,Z1931⟩,⟨Z2774,Z6440,Z2774,Z2774⟩⟩,⟨⟨(R u72 Z285 72),Z4174,Z7318,(R u72 Z285 72)⟩,⟨Z1341,Z5142,Z1341,Z1341⟩,⟨Z2214,Z5721,Z2214,Z2214⟩,⟨(R u113 Z2934 113),(R Z6616 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z522 12),Z4368,(R Z7503 u88 88),(R u12 Z522 12)⟩,⟨(R u93 Z1496 93),Z5262,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2337 45),(R Z6000 u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3255,Z6814,Z3255,Z3255⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4516,(R Z7597 u104 104),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1760 u106 106),Z5476,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2550 113),Z6194,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3540,Z6950,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3853,Z7205,(R u1 Z45 1)⟩,⟨Z1154,Z5060,(R Z7774 u104 104),Z1154⟩,⟨(R Z1972 u104 104),Z5623,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u103 Z2816 103),(R Z6476 u88 88),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R Z4206 u91 91),(R Z7339 u88 88),(R (R Z324 u8 8) u39 39)⟩,⟨Z1362,Z5178,Z1362,Z1362⟩,⟨Z2242,Z5760,Z2242,Z2242⟩,⟨Z3011,Z6680,Z3011,Z3011⟩⟩,⟨⟨(R u12 Z579 12),(R Z4422 u91 91),(R Z7523 u104 104),(R u12 Z579 12)⟩,⟨(R u93 Z1528 93),Z5298,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2409 109),Z6038,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u64 (R Z3289 u60 60) 64),Z6839,(R u64 (R Z3289 u60 60) 64),(R u64 (R Z3289 u60 60) 64)⟩⟩,⟨⟨(R u20 Z943 20),Z4547,(R Z7638 u88 88),(R u20 Z943 20)⟩,⟨Z1818,Z5512,Z1818,Z1818⟩,⟨(R u49 Z2587 49),Z6250,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3594,(R Z6977 u88 88),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3882,(R Z7231 u88 88),(R u1 Z92 1)⟩,⟨(R Z1196 u88 88),Z5096,(R Z7806 u104 104),(R Z1196 u88 88)⟩,⟨Z2041,(R Z5659 u91 91),Z2041,Z2041⟩,⟨Z2840,Z6518,Z2840,Z2840⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4235,Z7358,(R u80 (R u72 Z390 72) 80)⟩,⟨(R u12 Z1416 12),Z5217,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2299 45),Z5810,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3082 124),Z6757,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z692 u16 16),Z4456,(R Z7544 u104 104),(R Z692 u16 16)⟩,⟨(R u29 Z1566 29),Z5429,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u80 Z2468 80),Z6078,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3382,(R Z6860 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u20 Z999 20),Z4584,(R (R Z7663 u88 88) u104 104),(R u20 Z999 20)⟩,⟨Z1834,Z5537,Z1834,Z1834⟩,⟨(R u20 Z2647 20),Z6358,(R u20 Z2647 20),(R u20 Z2647 20)⟩,⟨Z3645,Z7016,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z141,(R Z4142 u91 91),(R Z7257 u104 104),Z141⟩,⟨(R u29 Z1261 29),Z5118,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u42 Z2152 42),(R Z5696 u91 91),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u64 Z2857 64),(R Z6570 u104 104),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z491,Z4328,Z7379,Z491⟩,⟨(R u29 Z1476 29),Z5238,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2320 109),Z5962,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6795,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4492 u91 91),(R Z7573 u88 88),(R u80 Z758 80)⟩,⟨(R u80 Z1644 80),(R Z5452 u91 91),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2515 113),Z6154,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3464,Z6904,Z3464,Z3464⟩⟩,⟨⟨(R u29 Z1057 29),Z4675,Z7699,(R u29 Z1057 29)⟩,⟨(R Z1865 u104 104),Z5573,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2731,Z6408,Z2731,Z2731⟩,⟨Z3713,Z7085,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3793,Z7177,(R u65 Z28 65)⟩,⟨Z1139,Z4714,(R Z7746 u104 104),Z1139⟩,⟨Z1943,Z5603,Z1943,Z1943⟩,⟨Z2778,(R Z6452 u88 88),Z2778,Z2778⟩⟩,⟨⟨(R u72 Z289 72),Z4183,(R Z7324 u104 104),(R u72 Z289 72)⟩,⟨Z1346,Z5147,Z1346,Z1346⟩,⟨Z2223,Z5739,Z2223,Z2223⟩,⟨(R u42 Z2956 42),Z6632,(R u42 Z2956 42),(R u42 Z2956 42)⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z4378,(R Z7507 u88 88),(R (R Z559 u76 76) u91 91)⟩,⟨Z1500,Z5267,Z1500,Z1500⟩,⟨(R u109 Z2358 109),Z6008,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3261 u128 128),(R (R Z6821 u88 88) u104 104),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u20 Z894 20),Z4529,Z7612,(R u20 Z894 20)⟩,⟨Z1765,Z5494,Z1765,Z1765⟩,⟨(R u113 Z2554 113),(R Z6204 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3566,(R Z6959 u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3857,Z7209,(R u65 Z65 65)⟩,⟨Z1161,Z5064,Z7784,Z1161⟩,⟨(R Z1976 u104 104),Z5641,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2820,(R Z6484 u88 88),Z2820,Z2820⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4211,Z7344,(R u103 (R u72 Z330 72) 103)⟩,⟨Z1370,Z5183,Z1370,Z1370⟩,⟨(R u12 Z2249 12),Z5778,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z3021 u60 60),Z6724,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4428,Z7527,(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1532 93),Z5303,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6052,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3320,Z6843,Z3320,Z3320⟩⟩,⟨⟨(R Z985 u84 84),Z4552,(R Z7645 u88 88),(R Z985 u84 84)⟩,⟨Z1822,Z5520,Z1822,Z1822⟩,⟨(R u113 Z2602 113),Z6258,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3615,Z6987,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3889,Z7238,(R u1 Z103 1)⟩,⟨(R u20 Z1202 20),Z5101,Z7821,(R u20 Z1202 20)⟩,⟨(R Z2051 u39 39),(R Z5666 u91 91),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u64 Z2845 64),Z6536,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u65 Z434 65),Z4240,Z7363,(R u65 Z434 65)⟩,⟨(R u20 Z1424 20),(R Z5223 u91 91),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2304 45),Z5853,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u124 Z3092 124),Z6766,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z696,Z4467,Z7550,Z696⟩,⟨(R u93 Z1581 93),Z5433,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2492 49),Z6090,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3433,Z6865,Z3433,Z3433⟩⟩,⟨⟨(R u20 Z1003 20),Z4600,(R Z7673 u88 88),(R u20 Z1003 20)⟩,⟨Z1838,Z5542,Z1838,Z1838⟩,⟨(R u124 Z2662 124),Z6374,(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3653,Z7039,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4147,Z7273,(R u72 Z180 72)⟩,⟨(R Z1304 u91 91),Z5125,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u42 Z2159 42),(R Z5701 u91 91),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨Z2867,Z6580,Z2867,Z2867⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4336,Z7390,(R (R Z508 u76 76) u106 106)⟩,⟨(R u93 Z1484 93),Z5245,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2324 109),Z5976,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3158,Z6799,Z3158,Z3158⟩⟩,⟨⟨(R u80 Z807 80),(R Z4496 u91 91),Z7579,(R u80 Z807 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5458,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2519 113),Z6171,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3501,(R Z6909 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u93 Z1082 93),Z4680,(R Z7709 u104 104),(R u93 Z1082 93)⟩,⟨(R Z1869 u104 104),Z5579,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2750,Z6416,Z2750,Z2750⟩,⟨Z3719,Z7089,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3737,(R Z7129 u104 104),(R u1 Z10 1)⟩,⟨Z1107,Z4691,Z7725,Z1107⟩,⟨(R u109 Z1905 109),(R Z5587 u91 91),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2764,Z6426,Z2764,Z2764⟩⟩,⟨⟨Z244,Z4156,Z7309,Z244⟩,⟨Z1324,(R Z5132 u91 91),Z1324,Z1324⟩,⟨Z2197,Z5711,Z2197,Z2197⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),Z6596,(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u12 Z513 12),Z4352,(R Z7493 u104 104),(R u12 Z513 12)⟩,⟨(R u93 Z1489 93),(R Z5252 u91 91),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 (R u42 Z2330 42) 45),Z5986,(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩,⟨(R Z3206 u128 128),Z6807,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z4507 u91 91),Z7588,(R u80 (R u72 Z818 72) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5464,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2525 49),(R Z6186 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3514,(R Z6920 u88 88),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3813,Z7182,(R u65 Z34 65)⟩,⟨(R Z1145 u88 88),Z4720,Z7756,(R Z1145 u88 88)⟩,⟨Z1949,Z5612,Z1949,Z1949⟩,⟨Z2783,(R (R Z6462 u88 88) u104 104),Z2783,Z2783⟩⟩,⟨⟨Z298,Z4194,(R Z7332 u88 88),Z298⟩,⟨Z1353,Z5155,Z1353,Z1353⟩,⟨Z2235,Z5746,Z2235,Z2235⟩,⟨Z2979,Z6656,Z2979,Z2979⟩⟩,⟨⟨(R Z564 u91 91),Z4402,Z7513,(R Z564 u91 91)⟩,⟨(R u29 Z1505 29),Z5275,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2382,Z6018,Z2382,Z2382⟩,⟨(R u64 Z3272 64),Z6829,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R Z930 u84 84),Z4535,Z7624,(R Z930 u84 84)⟩,⟨(R Z1791 u39 39),Z5501,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2574,Z6212,Z2574,Z2574⟩,⟨Z3575,Z6965,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,Z7217,(R u65 Z70 65)⟩,⟨Z1171,Z5072,(R Z7798 u104 104),Z1171⟩,⟨(R u103 Z2023 103),Z5648,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2828,Z6498,Z2828,Z2828⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4218,Z7349,(R u103 (R u72 Z336 72) 103)⟩,⟨Z1383,Z5192,Z1383,Z1383⟩,⟨(R u12 Z2260 12),Z5785,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u124 Z3031 124),Z6750,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4446,Z7533,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1553,Z5312,Z1553,Z1553⟩,⟨(R u109 Z2424 109),Z6064,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3328,Z6850,Z3328,Z3328⟩⟩,⟨⟨(R u20 Z992 20),Z4568,(R Z7653 u88 88),(R u20 Z992 20)⟩,⟨Z1827,(R Z5527 u91 91),Z1827,Z1827⟩,⟨(R u113 Z2613 113),Z6268,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3620,(R Z7001 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4130,Z7243,(R u65 Z118 65)⟩,⟨Z1210,Z5110,Z1210,Z1210⟩,⟨(R u45 (R u42 Z2084 42) 45),(R Z5674 u91 91),(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨Z2850,Z6548,Z2850,Z2850⟩⟩,⟨⟨Z455,Z4251,Z7368,Z455⟩,⟨(R (R (R Z1460 u76 76) u84 84) u91 91),Z5230,(R (R (R Z1460 u76 76) u84 84) u91 91),(R (R (R Z1460 u76 76) u84 84) u91 91)⟩,⟨(R u109 Z2313 109),Z5862,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u124 Z3100 124) u128 128),(R Z6771 u104 104),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4474 u91 91),Z7559,(R Z745 u16 16)⟩,⟨(R u93 Z1595 93),Z5441,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2508 113),(R Z6124 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3454,Z6871,Z3454,Z3454⟩⟩,⟨⟨(R u20 Z1008 20),Z4608,Z7688,(R u20 Z1008 20)⟩,⟨Z1852,Z5550,Z1852,Z1852⟩,⟨Z2681,Z6386,Z2681,Z2681⟩,⟨Z3689,Z7054,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R Z7145 u104 104),(R u65 Z21 65)⟩,⟨Z1116,Z4696,Z7736,Z1116⟩,⟨Z1924,(R Z5593 u91 91),Z1924,Z1924⟩,⟨Z2771,Z6434,Z2771,Z2771⟩⟩,⟨⟨(R Z270 u8 8),Z4170,Z7313,(R Z270 u8 8)⟩,⟨Z1330,(R Z5137 u91 91),Z1330,Z1330⟩,⟨Z2210,Z5716,Z2210,Z2210⟩,⟨(R u113 Z2927 113),(R Z6608 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z518 12),Z4364,Z7497,(R u12 Z518 12)⟩,⟨(R u93 Z1493 93),(R Z5257 u91 91),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u42 Z2334 42) 45),Z5994,(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩,⟨Z3211,Z6811,Z3211,Z3211⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4512 u91 91),Z7592,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1750,Z5471,Z1750,Z1750⟩,⟨(R u49 Z2531 49),Z6191,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3533,(R Z6947 u88 88),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,Z7202,(R u1 Z39 1)⟩,⟨Z1149,Z4732,(R Z7770 u104 104),Z1149⟩,⟨Z1967,Z5619,Z1967,Z1967⟩,⟨Z2787,(R Z6470 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R Z321 u8 8),Z4202,(R Z7336 u88 88),(R Z321 u8 8)⟩,⟨Z1357,Z5161,Z1357,Z1357⟩,⟨Z2239,Z5755,Z2239,Z2239⟩,⟨Z2990,Z6666,Z2990,Z2990⟩⟩,⟨⟨(R u12 Z573 12),Z4415,Z7517,(R u12 Z573 12)⟩,⟨(R u29 Z1509 29),Z5281,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2394 45),Z6032,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u64 Z3279 64),Z6833,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨Z934,Z4539,(R (R Z7635 u88 88) u104 104),Z934⟩,⟨(R u103 Z1808 103),Z5508,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2578 49),Z6241,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3589,(R (R Z6974 u88 88) u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3879,(R Z7227 u88 88),(R u1 Z89 1)⟩,⟨Z1190,Z5091,(R Z7803 u104 104),Z1190⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z5654 u91 91),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u103 Z2832 103),Z6510,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u72 Z380 72),Z4231,Z7355,(R u72 Z380 72)⟩,⟨Z1413,Z5212,Z1413,Z1413⟩,⟨(R u124 Z2285 124),Z5806,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R Z3051 u91 91),Z6754,(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4451,(R Z7540 u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1557 29),Z5422,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u64 Z2449 64),(R Z6072 u104 104),(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3372,(R Z6856 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u20 Z996 20),Z4575,(R (R Z7660 u88 88) u104 104),(R u20 Z996 20)⟩,⟨Z1831,Z5532,Z1831,Z1831⟩,⟨(R u113 Z2617 113),Z6352,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3639,(R Z7011 u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4136,(R Z7249 u104 104),(R u65 Z128 65)⟩,⟨(R u20 Z1219 20),(R Z5115 u91 91),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R Z2133 u106 106),(R Z5679 u91 91),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u64 Z2854 64),Z6560,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u42 (R u12 Z472 12) 42),(R Z4322 u91 91),(R Z7373 u104 104),(R u42 (R u12 Z472 12) 42)⟩,⟨(R u29 Z1472 29),(R Z5235 u91 91),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2317 109),Z5871,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R u124 Z3104 124) u128 128),Z6776,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4480 u91 91),(R (R Z7570 u88 88) u104 104),(R u80 Z755 80)⟩,⟨(R u64 Z1624 64),(R Z5448 u91 91),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2512 113),Z6144,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3460,Z6894,Z3460,Z3460⟩⟩,⟨⟨Z1042,Z4618,Z7692,Z1042⟩,⟨Z1859,Z5557,Z1859,Z1859⟩,⟨(R u113 Z2714 113),(R Z6402 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3708,Z7082,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3765,Z7174,(R u65 Z25 65)⟩,⟨Z1120,Z4706,(R Z7742 u104 104),Z1120⟩,⟨Z1936,Z5598,Z1936,Z1936⟩,⟨Z2775,Z6442,Z2775,Z2775⟩⟩,⟨⟨(R u72 Z286 72),Z4175,(R Z7320 u88 88),(R u72 Z286 72)⟩,⟨Z1342,Z5143,Z1342,Z1342⟩,⟨Z2215,Z5723,Z2215,Z2215⟩,⟨(R u113 Z2939 113),(R Z6620 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z531,Z4370,(R (R Z7504 u88 88) u104 104),Z531⟩,⟨(R u93 Z1497 93),Z5263,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2338 45),Z6002,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3258 u128 128),(R Z6818 u88 88),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4518,Z7598,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1761,Z5477,Z1761,Z1761⟩,⟨(R u113 Z2551 113),Z6198,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3542,Z6952,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,Z7206,(R u65 Z62 65)⟩,⟨Z1155,(R Z5061 u91 91),Z7776,Z1155⟩,⟨(R Z1973 u104 104),Z5624,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2817,(R Z6478 u88 88),Z2817,Z2817⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R Z4207 u91 91),(R Z7340 u88 88),(R (R Z325 u8 8) u39 39)⟩,⟨Z1364,Z5179,Z1364,Z1364⟩,⟨(R u42 Z2243 42),Z5774,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3018,Z6692,Z3018,Z3018⟩⟩,⟨⟨(R u12 Z580 12),(R Z4424 u91 91),Z7524,(R u12 Z580 12)⟩,⟨(R u93 Z1529 93),Z5299,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6046,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3317,(R Z6840 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z962,Z4548,(R Z7641 u88 88),Z962⟩,⟨Z1819,Z5516,Z1819,Z1819⟩,⟨(R u49 Z2589 49),Z6252,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3595,Z6982,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3883,(R Z7233 u88 88),(R u1 Z99 1)⟩,⟨(R Z1197 u88 88),Z5097,(R Z7808 u104 104),(R Z1197 u88 88)⟩,⟨Z2042,(R Z5661 u91 91),Z2042,Z2042⟩,⟨Z2841,Z6522,Z2841,Z2841⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4236,Z7359,(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u20 Z1418 20),Z5218,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u45 Z2300 45),Z5812,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3086 124),Z6758,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R Z693 u16 16),Z4462,Z7546,(R Z693 u16 16)⟩,⟨(R u29 Z1567 29),Z5430,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u80 Z2474 80),Z6080,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3384,(R Z6861 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u20 Z1000 20),Z4587,(R Z7667 u88 88),(R u20 Z1000 20)⟩,⟨Z1835,Z5538,Z1835,Z1835⟩,⟨(R Z2649 u60 60),Z6362,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3647,Z7017,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),(R Z4143 u91 91),Z7259,(R u20 (R u12 Z155 12) 20)⟩,⟨(R u93 Z1286 93),Z5121,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u42 Z2156 42),(R Z5697 u91 91),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u64 Z2858 64),(R Z6572 u104 104),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z502,Z4330,Z7383,Z502⟩,⟨(R u29 Z1477 29),Z5241,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2321 109),Z5966,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6796,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z776,(R Z4493 u91 91),(R Z7575 u88 88),Z776⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5453 u91 91),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2516 113),Z6156,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3465,(R Z6905 u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u93 Z1070 93),Z4676,(R Z7705 u104 104),(R u93 Z1070 93)⟩,⟨(R Z1866 u104 104),Z5575,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2734,Z6410,Z2734,Z2734⟩,⟨Z3715,Z7086,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3794,Z7178,(R u65 Z29 65)⟩,⟨Z1140,Z4715,Z7748,Z1140⟩,⟨Z1945,Z5604,Z1945,Z1945⟩,⟨Z2779,(R Z6454 u88 88),Z2779,Z2779⟩⟩,⟨⟨Z290,Z4184,Z7325,Z290⟩,⟨Z1347,Z5148,Z1347,Z1347⟩,⟨Z2224,Z5741,Z2224,Z2224⟩,⟨(R u42 Z2965 42),Z6634,(R u42 Z2965 42),(R u42 Z2965 42)⟩⟩,⟨⟨(R Z560 u76 76),Z4379,(R Z7508 u88 88),(R Z560 u76 76)⟩,⟨(R u29 Z1501 29),Z5268,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2359 109),Z6010,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3263,(R Z6822 u88 88),Z3263,Z3263⟩⟩,⟨⟨(R u20 Z897 20),Z4530,Z7613,(R u20 Z897 20)⟩,⟨(R Z1786 u39 39),Z5495,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2555 113),Z6206,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3569,Z6960,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,Z7210,(R u65 Z66 65)⟩,⟨Z1164,Z5067,Z7785,Z1164⟩,⟨(R u103 Z2015 103),Z5642,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2821 103),(R Z6486 u88 88),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u72 Z332 72),Z4212,(R Z7345 u104 104),(R u72 Z332 72)⟩,⟨Z1374,Z5185,Z1374,Z1374⟩,⟨(R u12 Z2251 12),Z5779,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z3023 u60 60),Z6725,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4430,Z7528,(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1533 93),Z5305,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2420 109),(R Z6054 u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3321,Z6845,Z3321,Z3321⟩⟩,⟨⟨(R (R Z986 u84 84) u91 91),Z4555,(R Z7646 u88 88),(R (R Z986 u84 84) u91 91)⟩,⟨Z1823,(R Z5521 u91 91),Z1823,Z1823⟩,⟨(R u113 Z2603 113),(R Z6262 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3616,Z6992,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3958,Z7239,(R u1 Z104 1)⟩,⟨Z1203,(R Z5103 u91 91),Z7825,Z1203⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z5667 u91 91),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2846,(R Z6538 u104 104),Z2846,Z2846⟩⟩,⟨⟨(R u65 Z440 65),Z4246,Z7364,(R u65 Z440 65)⟩,⟨(R u12 Z1425 12),Z5224,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2305 45),Z5855,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 Z3093 124),(R Z6767 u88 88),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u80 Z708 80),Z4468,Z7552,(R u80 Z708 80)⟩,⟨(R u93 Z1582 93),Z5434,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2498 49),Z6092,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3434,Z6866,Z3434,Z3434⟩⟩,⟨⟨(R u20 Z1004 20),Z4602,(R Z7674 u88 88),(R u20 Z1004 20)⟩,⟨Z1840,Z5545,Z1840,Z1840⟩,⟨(R u124 Z2665 124),Z6378,(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3671,Z7040,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4148,Z7278,(R (R Z191 u76 76) u84 84)⟩,⟨Z1307,Z5126,Z1307,Z1307⟩,⟨(R u42 Z2160 42),(R Z5703 u91 91),(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R (R Z2887 u104 104) u128 128),Z6584,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4347,(R Z7489 u88 88),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1485 93),Z5246,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2325 109),Z5978,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3169 64),Z6800,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z4498 u91 91),(R Z7580 u104 104),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5459,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2521 113),Z6178,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3503,Z6910,Z3503,Z3503⟩⟩,⟨⟨Z1091,Z4686,Z7713,Z1091⟩,⟨(R Z1870 u104 104),Z5580,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2754,(R Z6418 u104 104),Z2754,Z2754⟩,⟨Z3722,Z7092,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3741,Z7130,(R u1 Z18 1)⟩,⟨Z1108,Z4692,(R Z7733 u104 104),Z1108⟩,⟨(R u109 Z1906 109),(R Z5588 u91 91),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2768,Z6428,Z2768,Z2768⟩⟩,⟨⟨Z247,Z4166,Z7310,Z247⟩,⟨Z1327,(R Z5133 u91 91),Z1327,Z1327⟩,⟨Z2198,Z5712,Z2198,Z2198⟩,⟨Z2893,(R Z6602 u104 104),Z2893,Z2893⟩⟩,⟨⟨(R u12 Z515 12),Z4354,Z7494,(R u12 Z515 12)⟩,⟨(R u93 Z1490 93),(R Z5253 u91 91),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2331 45),Z5988,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3207 u128 128),Z6808,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u80 Z819 80),(R Z4508 u91 91),(R Z7589 u104 104),(R u80 Z819 80)⟩,⟨Z1712,Z5467,Z1712,Z1712⟩,⟨(R u49 Z2528 49),(R Z6188 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3527,Z6921,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z35,Z3816,Z7183,Z35⟩,⟨Z1146,Z4729,Z7757,Z1146⟩,⟨Z1950,Z5613,Z1950,Z1950⟩,⟨Z2784,(R (R Z6464 u88 88) u104 104),Z2784,Z2784⟩⟩,⟨⟨Z300,Z4195,(R Z7333 u88 88),Z300⟩,⟨Z1354,Z5156,Z1354,Z1354⟩,⟨Z2236,Z5748,Z2236,Z2236⟩,⟨(R u124 Z2983 124),Z6658,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u12 Z567 12),Z4403,(R Z7514 u104 104),(R u12 Z567 12)⟩,⟨(R u29 Z1506 29),Z5276,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2383 45),Z6020,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 Z3273 64),Z6830,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨(R Z931 u84 84),Z4536,Z7625,(R Z931 u84 84)⟩,⟨(R u103 Z1796 103),Z5502,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2575,Z6214,Z2575,Z2575⟩,⟨Z3577,(R Z6971 u88 88),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,(R Z7219 u104 104),(R u65 Z71 65)⟩,⟨Z1172,Z5088,(R Z7799 u104 104),Z1172⟩,⟨(R (R u103 Z2024 103) u104 104),Z5649,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u103 Z2829 103),Z6500,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z340,Z4219,Z7351,Z340⟩,⟨Z1384,Z5208,Z1384,Z1384⟩,⟨Z2273,Z5788,Z2273,Z2273⟩,⟨(R u124 Z3033 124),Z6751,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4447,Z7534,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1554 29),Z5418,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2435,Z6066,Z2435,Z2435⟩,⟨Z3333,Z6851,Z3333,Z3333⟩⟩,⟨⟨(R u20 Z993 20),Z4570,(R Z7654 u88 88),(R u20 Z993 20)⟩,⟨Z1828,(R Z5528 u91 91),Z1828,Z1828⟩,⟨(R u113 Z2614 113),Z6270,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3632,Z7004,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4131,Z7245,(R u65 Z125 65)⟩,⟨(R u20 Z1212 20),Z5111,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u109 Z2121 109),(R Z5675 u91 91),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u64 Z2851 64),Z6550,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z459,Z4252,(R Z7370 u104 104),Z459⟩,⟨(R u29 Z1468 29),Z5231,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2314 109),Z5864,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u124 Z3101 124) u128 128),Z6772,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4476 u91 91),(R Z7567 u88 88),(R Z747 u16 16)⟩,⟨(R Z1604 u91 91),Z5442,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u113 Z2509 113),Z6126,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3455,Z6872,Z3455,Z3455⟩⟩,⟨⟨(R u20 Z1009 20),Z4614,(R Z7689 u104 104),(R u20 Z1009 20)⟩,⟨Z1853,Z5553,Z1853,Z1853⟩,⟨(R u49 Z2682 49),Z6388,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3690,Z7055,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,(R Z7146 u104 104),(R u65 Z22 65)⟩,⟨Z1117,Z4702,Z7738,Z1117⟩,⟨Z1925,(R Z5594 u91 91),Z1925,Z1925⟩,⟨Z2772,Z6436,Z2772,Z2772⟩⟩,⟨⟨(R u72 Z276 72),Z4171,Z7314,(R u72 Z276 72)⟩,⟨Z1333,Z5138,Z1333,Z1333⟩,⟨Z2211,Z5719,Z2211,Z2211⟩,⟨(R u113 Z2928 113),(R Z6610 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z519 12),Z4366,(R Z7501 u88 88),(R u12 Z519 12)⟩,⟨(R u93 Z1494 93),Z5258,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R u42 Z2335 42) 45),Z5996,(R u45 (R u42 Z2335 42) 45),(R u45 (R u42 Z2335 42) 45)⟩,⟨(R u64 Z3216 64),Z6812,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4514,Z7594,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1751,Z5472,Z1751,Z1751⟩,⟨(R u49 Z2532 49),Z6192,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3536,Z6948,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3848,(R Z7203 u88 88),(R u1 Z40 1)⟩,⟨Z1151,Z5058,(R Z7771 u104 104),Z1151⟩,⟨Z1969,Z5620,Z1969,Z1969⟩,⟨Z2796,(R Z6472 u88 88),Z2796,Z2796⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4203,(R Z7337 u88 88),(R (R Z322 u8 8) u39 39)⟩,⟨Z1358,Z5163,Z1358,Z1358⟩,⟨Z2240,Z5756,Z2240,Z2240⟩,⟨(R Z2997 u106 106),Z6668,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u12 Z574 12),Z4418,Z7519,(R u12 Z574 12)⟩,⟨(R u29 Z1510 29),Z5283,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2395 45),Z6034,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 Z3280 64),Z6834,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z936,Z4540,(R Z7636 u88 88),Z936⟩,⟨(R u103 Z1809 103),Z5510,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2579 49),Z6242,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3591,(R Z6975 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3880,(R Z7228 u88 88),(R u1 Z90 1)⟩,⟨Z1193,Z5092,(R Z7804 u104 104),Z1193⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z5657 u91 91),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u103 Z2833 103),Z6512,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4232,Z7356,(R u80 (R u72 Z381 72) 80)⟩,⟨Z1414,Z5213,Z1414,Z1414⟩,⟨(R (R Z2290 u76 76) u106 106),Z5807,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u124 Z3080 124),Z6755,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4452,(R Z7542 u104 104),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1564 29),Z5426,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u64 Z2452 64),Z6074,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3373,(R Z6857 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u20 Z997 20),Z4576,(R (R Z7661 u88 88) u104 104),(R u20 Z997 20)⟩,⟨Z1832,Z5533,Z1832,Z1832⟩,⟨Z2626,(R Z6354 u88 88),Z2626,Z2626⟩,⟨Z3642,(R Z7012 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4138,Z7250,(R u65 Z129 65)⟩,⟨Z1254,Z5116,Z1254,Z1254⟩,⟨(R u42 Z2150 42),(R Z5693 u91 91),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u64 Z2855 64),Z6562,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u42 (R u12 Z475 12) 42),Z4326,Z7377,(R u42 (R u12 Z475 12) 42)⟩,⟨(R u29 Z1473 29),Z5236,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2318 109),Z5954,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6793,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 Z756 80),(R Z4490 u91 91),(R Z7571 u88 88),(R u80 Z756 80)⟩,⟨(R Z1627 u16 16),(R Z5449 u91 91),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2513 113),Z6148,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3462,Z6901,Z3462,Z3462⟩⟩,⟨⟨(R u29 Z1044 29),Z4619,Z7694,(R u29 Z1044 29)⟩,⟨Z1860,Z5558,Z1860,Z1860⟩,⟨(R u113 Z2719 113),(R Z6404 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3710,(R Z7083 u88 88),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3767,Z7175,(R u65 Z26 65)⟩,⟨Z1121,Z4707,(R Z7743 u104 104),Z1121⟩,⟨Z1937,Z5599,Z1937,Z1937⟩,⟨Z2776,Z6444,Z2776,Z2776⟩⟩,⟨⟨(R u72 Z287 72),Z4176,Z7321,(R u72 Z287 72)⟩,⟨Z1343,Z5144,Z1343,Z1343⟩,⟨Z2217,Z5724,Z2217,Z2217⟩,⟨Z2942,(R Z6622 u104 104),Z2942,Z2942⟩⟩,⟨⟨Z551,(R Z4374 u91 91),(R Z7505 u88 88),Z551⟩,⟨(R u93 Z1498 93),Z5264,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2339 45),Z6004,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3259 u128 128),(R Z6819 u88 88),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4519,(R Z7605 u104 104),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1762 u106 106),Z5479,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2552 113),(R Z6201 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3563,Z6953,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3855,(R Z7207 u104 104),(R u65 Z63 65)⟩,⟨Z1158,Z5062,Z7777,Z1158⟩,⟨(R Z1974 u104 104),Z5638,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2818,(R Z6480 u88 88),Z2818,Z2818⟩⟩,⟨⟨(R u72 Z328 72),(R Z4208 u91 91),(R Z7341 u88 88),(R u72 Z328 72)⟩,⟨Z1368,Z5181,Z1368,Z1368⟩,⟨(R u42 Z2244 42),Z5775,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3019,(R Z6719 u88 88),Z3019,Z3019⟩⟩,⟨⟨(R u12 Z581 12),Z4426,Z7525,(R u12 Z581 12)⟩,⟨(R u93 Z1530 93),Z5301,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2411 109),Z6048,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3318,Z6841,Z3318,Z3318⟩⟩,⟨⟨(R (R Z983 u84 84) u91 91),Z4550,(R Z7643 u88 88),(R (R Z983 u84 84) u91 91)⟩,⟨Z1820,Z5517,Z1820,Z1820⟩,⟨(R u49 Z2590 49),Z6254,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3613,(R Z6984 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3884,(R Z7234 u88 88),(R u1 Z100 1)⟩,⟨(R Z1198 u88 88),Z5098,(R Z7810 u104 104),(R Z1198 u88 88)⟩,⟨Z2044,(R Z5662 u91 91),Z2044,Z2044⟩,⟨Z2843,Z6526,Z2843,Z2843⟩⟩,⟨⟨Z406,Z4238,Z7360,Z406⟩,⟨(R u12 Z1419 12),Z5220,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2302 45),Z5813,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 Z3087 124),Z6759,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z694 u16 16),Z4464,Z7547,(R Z694 u16 16)⟩,⟨(R u29 Z1568 29),(R Z5431 u91 91),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2482 u104 104) u128 128),Z6082,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3385,Z6863,Z3385,Z3385⟩⟩,⟨⟨(R u20 Z1001 20),Z4588,(R Z7668 u88 88),(R u20 Z1001 20)⟩,⟨Z1836,Z5540,Z1836,Z1836⟩,⟨(R u124 Z2659 124),Z6366,(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3649,Z7025,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R Z4144 u91 91),(R Z7265 u104 104),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u93 Z1287 93),Z5122,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u42 Z2157 42),(R Z5698 u91 91),(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨Z2859,Z6574,Z2859,Z2859⟩⟩,⟨⟨(R Z506 u76 76),Z4332,Z7384,(R Z506 u76 76)⟩,⟨(R u29 Z1481 29),Z5242,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2322 109),Z5968,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6797,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z4494 u91 91),(R Z7576 u88 88),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5454,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2517 113),Z6160,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3467,Z6906,Z3467,Z3467⟩⟩,⟨⟨(R u93 Z1076 93),Z4678,(R Z7706 u104 104),(R u93 Z1076 93)⟩,⟨(R Z1867 u104 104),Z5576,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2748,Z6412,Z2748,Z2748⟩,⟨Z3716,(R Z7087 u104 104),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3795,Z7179,(R u65 Z30 65)⟩,⟨(R Z1142 u88 88),Z4716,Z7749,(R Z1142 u88 88)⟩,⟨Z1946,Z5606,Z1946,Z1946⟩,⟨Z2780,(R Z6456 u88 88),Z2780,Z2780⟩⟩,⟨⟨Z291,Z4186,Z7326,Z291⟩,⟨Z1348,Z5151,Z1348,Z1348⟩,⟨Z2225,Z5742,Z2225,Z2225⟩,⟨(R Z2968 u60 60),Z6636,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R (R Z561 u76 76) u91 91),Z4386,(R Z7509 u88 88),(R (R Z561 u76 76) u91 91)⟩,⟨(R u29 Z1502 29),Z5271,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2363 109),Z6012,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 Z3266 64),(R Z6823 u88 88),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z908,Z4531,Z7615,Z908⟩,⟨(R Z1787 u39 39),Z5497,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2556 113),Z6207,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3570,Z6961,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,Z7212,(R u65 Z67 65)⟩,⟨Z1167,Z5068,Z7788,Z1167⟩,⟨(R u103 Z2016 103),Z5643,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2822,(R Z6488 u88 88),Z2822,Z2822⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4214,Z7346,(R u103 (R u72 Z333 72) 103)⟩,⟨Z1380,Z5186,Z1380,Z1380⟩,⟨(R u42 Z2253 42),Z5781,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u124 Z3026 124),Z6741,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4432,Z7529,(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1534 93),Z5306,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2421 109),(R Z6056 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3325,Z6846,Z3325,Z3325⟩⟩,⟨⟨(R Z988 u91 91),Z4556,(R Z7647 u88 88),(R Z988 u91 91)⟩,⟨Z1824,(R Z5522 u91 91),Z1824,Z1824⟩,⟨(R u113 Z2604 113),(R Z6264 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3617,(R Z6993 u104 104),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4122,(R Z7240 u104 104),(R u65 Z115 65)⟩,⟨Z1205,Z5104,Z7833,Z1205⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z5668 u91 91),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2847,(R Z6540 u104 104),Z2847,Z2847⟩⟩,⟨⟨(R u65 Z441 65),Z4247,Z7365,(R u65 Z441 65)⟩,⟨(R u20 (R u12 Z1427 12) 20),Z5225,(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨(R u45 Z2306 45),Z5856,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3094 124),Z6768,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z714,(R Z4470 u91 91),Z7553,Z714⟩,⟨(R u93 Z1583 93),Z5437,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2505 49),Z6106,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3437,Z6867,Z3437,Z3437⟩⟩,⟨⟨(R u20 Z1005 20),Z4603,(R Z7676 u88 88),(R u20 Z1005 20)⟩,⟨Z1846,Z5546,Z1846,Z1846⟩,⟨(R u124 Z2668 124),Z6380,(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3672,Z7042,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z194,Z4151,Z7285,Z194⟩,⟨Z1316,(R Z5127 u91 91),Z1316,Z1316⟩,⟨(R u42 Z2161 42),(R Z5704 u91 91),(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R (R Z2889 u88 88) u104 104),Z6586,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R Z510 u106 106),Z4348,Z7490,(R Z510 u106 106)⟩,⟨(R u93 Z1486 93),(R Z5247 u91 91),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2326 109),Z5980,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3183,Z6801,Z3183,Z3183⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z4499 u91 91),Z7581,(R u80 (R u72 Z812 72) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5460,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2522,Z6180,Z2522,Z2522⟩,⟨Z3505,Z6911,Z3505,Z3505⟩⟩,⟨⟨Z1095,Z4687,Z7715,Z1095⟩,⟨Z1871,Z5582,Z1871,Z1871⟩,⟨Z2757,(R Z6420 u104 104),Z2757,Z2757⟩,⟨Z3724,(R Z7107 u88 88),Z3724,Z3724⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40158 ok40158)
