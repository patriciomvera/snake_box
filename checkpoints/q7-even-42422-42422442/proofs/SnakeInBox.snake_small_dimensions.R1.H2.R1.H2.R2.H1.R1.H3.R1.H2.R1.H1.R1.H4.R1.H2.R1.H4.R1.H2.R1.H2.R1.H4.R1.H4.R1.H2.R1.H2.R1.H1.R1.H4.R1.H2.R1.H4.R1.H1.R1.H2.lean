import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def s12250 : Store4 := (node (node (node (node (node (lf 57349) (lf 106114751783057) (lf 892977) (lf 864785694777147436)) (node (lf 95118293049477) (lf 1548459) (lf 3375405) (lf 1071971067906097184)) (node (lf 100066162565266) (lf 614411) (lf 107212987154456) (lf 100066162565266)) (node (lf 125906229502117) (lf 6510338079) (lf 98964368424984) (lf 125906229502117))) (node (node (lf 2483101701) (lf 64324987412517) (lf 1024123) (lf 819754096549871668)) (node (lf 783713206245908614) (lf 12684992669) (lf 3277113) (lf 783713206245908614)) (node (lf 18143888187405) (lf 6376005647) (lf 107215269625920) (lf 18143888187405)) (node (lf 11745468587) (lf 8929278100447367282850) (lf 10469998620) (lf 11745468587))) (node (node (lf 4765048839) (lf 9002857885867424759956) (lf 1024097) (lf 1144019866925105216)) (node (lf 114910844559501) (lf 17114325151) (lf 3490133) (lf 114910844559501)) (node (lf 855771350710796430) (lf 133055068520594) (lf 9664380944) (lf 855771350710796430)) (node (lf 97318390292621) (lf 7449927719) (lf 819742000042917918) (lf 97318390292621))) (node (node (lf 11476787339) (lf 1405154423445291032) (lf 3195157) (lf 675618011578810382)) (node (lf 83418980840614172431630340) (lf 11953940561512599404548) (lf 3252619) (lf 83418980840614172431630340)) (node (lf 53328528777241) (lf 2056415) (lf 810733698323546136) (lf 53328528777241)) (node (lf 97318524510351) (lf 130307833233580) (lf 12885688384) (lf 97318524510351)))) (node (node (node (lf 1138821) (lf 864788446912544912) (lf 663601) (lf 94566322274348)) (node (lf 1171471) (lf 4362575901) (lf 3408175) (lf 9076861025044543668262)) (node (lf 13745439023113) (lf 44535388872717) (lf 878288799225069596) (lf 13745439023113)) (node (lf 1026919682161262724) (lf 1040479) (lf 105561438289944) (lf 1026919682161262724))) (node (node (lf 2483200005) (lf 93089501971846011145191444) (lf 2056427) (lf 98964368785460)) (node (lf 18143082831885) (lf 8523341879) (lf 3506491) (lf 18143082831885)) (node (lf 85837127663781805736280076) (lf 12322920488879407054862) (lf 702640708586242064) (lf 85837127663781805736280076)) (node (lf 15772016811) (lf 7047258149) (lf 819740902410338332) (lf 15772016811))) (node (node (lf 11208351879) (lf 93696104730989123407855638) (lf 3195139) (lf 139646433460310)) (node (lf 1543675923) (lf 106115557171377) (lf 3391835) (lf 1543675923)) (node (lf 18144022470681) (lf 12544308438262509879316) (lf 774698309066784784) (lf 18144022470681)) (node (lf 103915728511117) (lf 16577847527) (lf 864777998195752990) (lf 103915728511117))) (node (node (lf 42333143965709) (lf 12416639157) (lf 3440925) (lf 8781587005880947834894)) (node (lf 810733704834072708) (lf 126457193447558) (lf 3391869) (lf 810733704834072708)) (node (lf 53328528744465) (lf 6510321749) (lf 810734797835190296) (lf 53328528744465)) (node (lf 131403519221903) (lf 1040495) (lf 13691224140) (lf 131403519221903)))) (node (node (node (lf 1597575) (lf 3691421747) (lf 2023543) (lf 810743598760230958)) (node (lf 3154370575) (lf 4094009373) (lf 3244337) (lf 9076861041537218084932)) (node (lf 31337759285257) (lf 114912724033677) (lf 12080021539) (lf 31337759285257)) (node (lf 10847144912192639614982) (lf 843877) (lf 139646433230872) (lf 10847144912192639614982))) (node (node (lf 11074183301) (lf 134702322573477) (lf 1148555360443547838) (lf 864791192335286326)) (node (lf 18143082815497) (lf 12953575599) (lf 3547567) (lf 18143082815497)) (node (lf 990895282651873420) (lf 5436448785) (lf 79173158895632) (lf 990895282651873420)) (node (lf 24741897609229) (lf 16443613413) (lf 85770229170204) (lf 24741897609229))) (node (node (lf 13356032135) (lf 9076653869361651925158) (lf 3178761) (lf 1108015261108060268)) (node (lf 12013723795) (lf 106115624304816) (lf 3375457) (lf 12013723795)) (node (lf 18144022437905) (lf 12617996332616565440534) (lf 819734303461523472) (lf 18144022437905)) (node (lf 8707709974640019669132) (lf 16040960235) (lf 1144001175227432990) (lf 8707709974640019669132))) (node (node (lf 81000833945388945089052676) (lf 499763) (lf 3359007) (lf 8707655917696434176020)) (node (lf 30238650343447) (lf 15638077639) (lf 3441023) (lf 30238650343447)) (node (lf 319523) (lf 6241820749) (lf 86869740339224) (lf 319523)) (node (lf 8781505959783715651726) (lf 140203773452463) (lf 1015904) (lf 8781505959783715651726)))) (node (node (node (lf 7158066364012550996100) (lf 12282388627) (lf 2023609) (lf 95665833902126)) (node (lf 96217938911367) (lf 12953559213) (lf 3359031) (lf 9076861048134287851600)) (node (lf 253979) (lf 5436432455) (lf 1335392) (lf 253979)) (node (lf 1035927981061849222) (lf 1925351) (lf 711654509474201628) (lf 1035927981061849222))) (node (node (lf 2617319431) (lf 103915996881045) (lf 8523849825) (lf 105561438453824)) (node (lf 82209907429036952849055752) (lf 12819292319) (lf 3457357) (lf 82209907429036952849055752)) (node (lf 86441664369572614550798358) (lf 6510223437) (lf 702640715028725776) (lf 86441664369572614550798358)) (node (lf 90673421184014633310388236) (lf 9003074085041038983332) (lf 10604216350) (lf 90673421184014633310388236))) (node (node (lf 1188963496839159814) (lf 1515577) (lf 3293449) (lf 9076861008551869251592)) (node (lf 46731190542357) (lf 581699) (lf 3178857) (lf 46731190542357)) (node (lf 53328528793617) (lf 679963) (lf 79173159485456) (lf 53328528793617)) (node (lf 34637770711055) (lf 8389500973) (lf 12080382004) (lf 34637770711055))) (node (node (lf 112710479093899) (lf 417835) (lf 3178789) (lf 8781587010278994346006)) (node (lf 47832447049751) (lf 1908945) (lf 878288798419763216) (lf 47832447049751)) (node (lf 1466531) (lf 8389369885) (lf 94564442800152) (lf 1466531)) (node (lf 35737416605713) (lf 909417) (lf 810742497369554988) (lf 35737416605713))))) (node (node (node (node (lf 155659) (lf 106114751766673) (lf 860241) (lf 918828888426643500)) (node (lf 112710479093893) (lf 1564851) (lf 3391789) (lf 1108015258624950304)) (node (lf 100065692762246) (lf 15772262603) (lf 1597464) (lf 100065692762246)) (node (lf 810742502000967812) (lf 778327) (lf 100062001020952) (lf 810742502000967812))) (node (node (lf 4630585349) (lf 31339638464533) (lf 1040507) (lf 864790092823658548)) (node (lf 783713206178758790) (lf 4362592287) (lf 3359035) (lf 783713206178758790)) (node (lf 33537050976269) (lf 5033746447) (lf 13087244384) (lf 33537050976269)) (node (lf 11611234443) (lf 1876069) (lf 774704906136551452) (lf 11611234443))) (node (node (lf 9597689991) (lf 1499191) (lf 1024065) (lf 112158508318796)) (node (lf 936845489248256136) (lf 1581121) (lf 3359063) (lf 936845489248256136)) (node (lf 999903581552459926) (lf 64327135158293) (lf 9664462864) (lf 999903581552459926)) (node (lf 95119232770189) (lf 6912794663) (lf 819742001921966110) (lf 95119232770189))) (node (node (lf 1155085) (lf 1405158271937331224) (lf 3424537) (lf 8559964868217642598414)) (node (lf 83418980840616371656237060) (lf 11953940565910645915652) (lf 3449251) (lf 83418980840616371656237060)) (node (lf 53328528777233) (lf 1826971) (lf 864776894657298456) (lf 53328528777233)) (node (lf 105015240155303) (lf 130307833036972) (lf 12885917760) (lf 105015240155303)))) (node (node (node (lf 1204357) (lf 105564995960976) (lf 16577880243) (lf 1144008871808598060)) (node (lf 25840603766799) (lf 4094074925) (lf 3457327) (lf 9003074054247129382960)) (node (lf 18143619768329) (lf 51132727140365) (lf 13087506460) (lf 18143619768329)) (node (lf 8412526040113556504708) (lf 778271) (lf 112158508154904) (lf 8412526040113556504708))) (node (node (lf 10000343173) (lf 93091568025198314593337364) (lf 114852565098911132447113276) (lf 1144013269855109172)) (node (lf 18143082831881) (lf 4228243487) (lf 3522875) (lf 18143082831881)) (node (lf 846763051944411276) (lf 1712209) (lf 711647907975200784) (lf 846763051944411276)) (node (lf 8633859947400709554314) (lf 6778560549) (lf 864776896805077020) (lf 8633859947400709554314))) (node (node (lf 13355835527) (lf 101717107957927) (lf 3219847) (lf 139646433460320)) (node (lf 5570207763) (lf 869299194305118384) (lf 3473755) (lf 5570207763)) (node (lf 18144022470673) (lf 65426781003847) (lf 783705506442493968) (lf 18144022470673)) (node (lf 103915460010125) (lf 16040911047) (lf 86867861749790) (lf 103915460010125))) (node (node (lf 42334217707533) (lf 12953526455) (lf 3473693) (lf 8781713106670514438158)) (node (lf 98966046916740) (lf 1630405) (lf 3416479) (lf 98966046916740)) (node (lf 53330676293657) (lf 6510321741) (lf 819741997224149016) (lf 53330676293657)) (node (lf 131403384971407) (lf 909359) (lf 1015892) (lf 131403384971407)))) (node (node (node (lf 1204363) (lf 12282405043) (lf 69826975031351) (lf 819750798014988334)) (node (lf 87420906365067) (lf 8389107757) (lf 3375413) (lf 8781713137456840015942)) (node (lf 31338296188937) (lf 130306960662733) (lf 13087703092) (lf 31338296188937)) (node (lf 100617059360903) (lf 827459) (lf 139646433460248) (lf 100617059360903))) (node (node (lf 13221666949) (lf 103916265447589) (lf 1148555359906676926) (lf 100062001283126)) (node (lf 44531361882121) (lf 12953575583) (lf 3195205) (lf 44531361882121)) (node (lf 8117414155484147122316) (lf 794705) (lf 5829873768000938803216) (lf 8117414155484147122316)) (node (lf 26941055082509) (lf 15906676901) (lf 1144000075715575836) (lf 26941055082509))) (node (node (lf 9739988966106397196292) (lf 9076653869361651925142) (lf 3211529) (lf 1108015258960576620)) (node (lf 14161207443) (lf 106115624272048) (lf 3408225) (lf 14161207443)) (node (lf 35736342749209) (lf 12618104422856248672278) (lf 819734305340571664) (lf 35736342749209)) (node (lf 1433647) (lf 16040943819) (lf 11543511084) (lf 1433647))) (node (node (lf 81000834017446539126980612) (lf 499755) (lf 3408159) (lf 9076861015148939018260)) (node (lf 47830836387863) (lf 1908935) (lf 3473791) (lf 47830836387863)) (node (lf 1351843) (lf 6241820701) (lf 12214255640) (lf 1351843)) (node (lf 1450033) (lf 131407344877742) (lf 17046683744) (lf 1450033)))) (node (node (node (lf 1089541) (lf 16308953267) (lf 2007273) (lf 1144009971320225838)) (node (lf 711647915559436422) (lf 12953559197) (lf 3408183) (lf 9076861061328427384936)) (node (lf 1286299) (lf 6376005703) (lf 1597536) (lf 1286299)) (node (lf 1400875) (lf 1892547) (lf 711654511353249820) (lf 1400875))) (node (node (lf 4764803079) (lf 134702859460773) (lf 1040481) (lf 105561438470208)) (node (lf 97316511015053) (lf 17114325175) (lf 3359055) (lf 97316511015053)) (node (lf 86441664369572614550798350) (lf 6510223377) (lf 7084261372214724771856) (lf 86441664369572614550798350)) (node (lf 90673421238059478307651596) (lf 7047274567) (lf 774706005648179230) (lf 90673421238059478307651596))) (node (node (lf 1188963496839159812) (lf 31339772813337) (lf 3195149) (lf 792710503452639244)) (node (lf 46732801155093) (lf 1614019) (lf 3309929) (lf 46732801155093)) (node (lf 53330676293663) (lf 104576584825608356753915930) (lf 1143993478645809168) (lf 53330676293663)) (node (lf 61026049777679) (lf 7315497005) (lf 12080611380) (lf 61026049777679))) (node (node (lf 86321394720901) (lf 94905178124558540946620442) (lf 3195173) (lf 9076861016248450646038)) (node (lf 100615985488019) (lf 1712265) (lf 107212048089104) (lf 100615985488019)) (node (lf 10773132750418740527108) (lf 14832738461) (lf 94566321848344) (lf 10773132750418740527108)) (node (lf 3288702993) (lf 909393) (lf 810742499248603180) (lf 3288702993))))) (node (node (node (node (lf 77978150488493595035746308) (lf 105564995961004) (lf 860209) (lf 918828890305691692)) (node (lf 112711552966797) (lf 9224227824150015983770) (lf 3457325) (lf 8707655926492527198244)) (node (lf 100066162565254) (lf 1679437) (lf 107214597963800) (lf 100066162565254)) (node (lf 1026919682631049378) (lf 8523604055) (lf 100063880069144) (lf 1026919682631049378))) (node (node (lf 2483134469) (lf 64325255864357) (lf 2089211) (lf 98962489655348)) (node (lf 1187857) (lf 4228309039) (lf 3391803) (lf 1187857)) (node (lf 85837127537679366701088780) (lf 7449665551) (lf 139651063988320) (lf 85837127537679366701088780)) (node (lf 15772000427) (lf 7852597349) (lf 783712105391308828) (lf 15772000427))) (node (node (lf 10134560903) (lf 31339772796967) (lf 8389402689) (lf 1144026463994871884)) (node (lf 936845489248239752) (lf 4362543137) (lf 3490135) (lf 936845489248239752)) (node (lf 999903581552459918) (lf 64327672045589) (lf 9664692240) (lf 999903581552459918)) (node (lf 103915728511141) (lf 16040927463) (lf 7527136360068471586846) (lf 103915728511141))) (node (node (lf 42332338626571) (lf 1405158271937314840) (lf 3375389) (lf 8781325797102559870990)) (node (lf 99516339626131) (lf 1026932878448541828) (lf 3187075) (lf 99516339626131)) (node (lf 53330676293661) (lf 9224371956932425629850) (lf 85768349646872) (lf 53330676293661)) (node (lf 97318524477583) (lf 130307430383788) (lf 139650862661696) (lf 97318524477583)))) (node (node (node (lf 1138823) (lf 105564995944592) (lf 68727329169461) (lf 1144008871808827436)) (node (lf 2080514063) (lf 4094074909) (lf 3506479) (lf 9076861030542101807152)) (node (lf 31337759301641) (lf 100344827939109294114947084) (lf 13087522846) (lf 31337759301641)) (node (lf 10846928735012479320070) (lf 17114587295) (lf 8322187288) (lf 10846928735012479320070))) (node (node (lf 10000375941) (lf 101716973740197) (lf 115457101795695841518534718) (lf 1144013269855338548)) (node (lf 26939175854089) (lf 8523341871) (lf 3375425) (lf 26939175854089)) (node (lf 990878240020267148) (lf 6510223437) (lf 864770297587499024) (lf 990878240020267148)) (node (lf 1417261) (lf 15906709733) (lf 864776898684125212) (lf 1417261))) (node (node (lf 11208417415) (lf 105015777091751) (lf 3482023) (lf 96767425511456)) (node (lf 10134659219) (lf 869299194305118384) (lf 3539291) (lf 10134659219)) (node (lf 35736342749213) (lf 47834326425623) (lf 783705508321542160) (lf 35736342749213)) (node (lf 6936768500368374268044) (lf 16040911015) (lf 86869740797982) (lf 6936768500368374268044))) (node (node (lf 42334217805837) (lf 12953526453) (lf 3490077) (lf 9076861011850404134926)) (node (lf 810733704834072708) (lf 15637995717) (lf 3539325) (lf 810733704834072708)) (node (lf 53330676293649) (lf 8389402717) (lf 864777994168942616) (lf 53330676293649)) (node (lf 131403384938639) (lf 8523735087) (lf 786518) (lf 131403384938639)))) (node (node (node (lf 1597579) (lf 12148170899) (lf 17114783927) (lf 864786794288775214)) (node (lf 87420906365063) (lf 8389107741) (lf 3424565) (lf 9076861042636729712710)) (node (lf 10330428900450345598996) (lf 121509793800333) (lf 13087719478) (lf 10330428900450345598996)) (node (lf 1035927981531652258) (lf 1892581) (lf 7084261378811794538524) (lf 1035927981531652258))) (node (node (lf 13221798021) (lf 101716973625493) (lf 9408965512754617893054) (lf 100063880331318)) (node (lf 44533509398537) (lf 17114341567) (lf 3162439) (lf 44533509398537)) (node (lf 18144022421519) (lf 6510223377) (lf 85771570872336) (lf 18144022421519)) (node (lf 33538124849165) (lf 16443547813) (lf 1144000075715805212) (lf 33538124849165))) (node (node (lf 1188959098322862084) (lf 9076626847213796245654) (lf 3227913) (lf 1130538762238869612)) (node (lf 46731190509587) (lf 106115490054320) (lf 3473761) (lf 46731190509587)) (node (lf 53328528793625) (lf 761931) (lf 918813495263854608) (lf 53328528793625)) (node (lf 26941189316623) (lf 16040943787) (lf 11677728814) (lf 26941189316623))) (node (node (lf 86321394720907) (lf 516139) (lf 3473695) (lf 936831191234117654)) (node (lf 47832447000599) (lf 1712325) (lf 3506559) (lf 47832447000599)) (node (lf 1368227) (lf 8389369933) (lf 786456) (lf 1368227)) (node (lf 26941189365777) (lf 139654017663150) (lf 17046683772) (lf 26941189365777)))) (node (node (node (lf 872488965) (lf 8929043885775664726162) (lf 1908921) (lf 1144009971320455214)) (node (lf 783705509597364358) (lf 12685058221) (lf 3424567) (lf 9076870070726705397868)) (node (lf 1302683) (lf 7449747527) (lf 1335420) (lf 1302683)) (node (lf 3154485291) (lf 1925315) (lf 9371657643955939688476) (lf 3154485291))) (node (node (lf 2617368583) (lf 134702322458773) (lf 1040449) (lf 105561438552128)) (node (lf 114908697059469) (lf 12819226783) (lf 3457359) (lf 114908697059469)) (node (lf 86441664369572064459407374) (lf 14027423888) (lf 711647912404434960) (lf 86441664369572064459407374)) (node (lf 90673421238059478307602444) (lf 7047274535) (lf 810734800788160542) (lf 90673421238059478307602444))) (node (node (lf 1006739467) (lf 35737953558553) (lf 3408145) (lf 8707800028486463782924)) (node (lf 46732801187861) (lf 1630403) (lf 3285391) (lf 46732801187861)) (node (lf 18143888220177) (lf 1827037) (lf 1143993478646038544) (lf 18143888220177)) (node (lf 91277957943850287122169870) (lf 68726792233005) (lf 12214599734) (lf 91277957943850287122169870))) (node (node (lf 95118293082253) (lf 1564861) (lf 3162407) (lf 828759092217905184)) (node (lf 100615985488007) (lf 1908873) (lf 107212048400400) (lf 100615985488007)) (node (lf 10773348923200854310916) (lf 6510338135) (lf 95663954444312) (lf 10773348923200854310916)) (node (lf 11215908654132681342992) (lf 7449747505) (lf 819749698503360556) (lf 11215908654132681342992))))) (node (node (node (node (lf 1106053) (lf 97318457409680) (lf 7047094321) (lf 94566322192428)) (node (lf 6346382602072256233604) (lf 4362575917) (lf 3359023) (lf 9076861023945032040484)) (node (lf 819742003734659206) (lf 44535388921869) (lf 13086933016) (lf 819742003734659206)) (node (lf 1026915284114751620) (lf 6376054815) (lf 105559559241752) (lf 1026915284114751620))) (node (node (lf 4630618117) (lf 64325255864341) (lf 2056435) (lf 98964368703540)) (node (lf 9346855575561) (lf 4228309023) (lf 3473723) (lf 9346855575561)) (node (lf 85837127663781805736280084) (lf 12322920488879407054918) (lf 139651063988348) (lf 85837127663781805736280084)) (node (lf 11745452171) (lf 7047258181) (lf 810733703155580956) (lf 11745452171))) (node (node (lf 10134610055) (lf 31339772698647) (lf 794689) (lf 139646433460308)) (node (lf 1204243) (lf 96716463925156082222497824) (lf 3359067) (lf 1204243)) (node (lf 8191210140077751713934) (lf 64327135043605) (lf 774698307187736592) (lf 8191210140077751713934)) (node (lf 97318390243469) (lf 15638257831) (lf 864777996316704798) (lf 97318390243469))) (node (node (lf 24740957921293) (lf 106115288719541) (lf 3391773) (lf 936826793187606542)) (node (lf 99516339626117) (lf 12027736550504384708614) (lf 3219847) (lf 99516339626117)) (node (lf 35736342700049) (lf 1810525) (lf 85770228695064) (lf 35736342700049)) (node (lf 131403519221927) (lf 1957999) (lf 13690994764) (lf 131403519221927)))) (node (node (node (lf 1204359) (lf 1466419) (lf 16443547829) (lf 810743596881182766)) (node (lf 3154255887) (lf 8389107765) (lf 3522863) (lf 9076861034940148318264)) (node (lf 18143619751945) (lf 112713566560397) (lf 107212987924510) (lf 18143619751945)) (node (lf 10847144907794593103878) (lf 12986944728738600452128) (lf 6443155480) (lf 10847144907794593103878))) (node (node (lf 11074117765) (lf 99517816152213) (lf 1148555360443678910) (lf 864791190456238134)) (node (lf 44531361898505) (lf 12953575607) (lf 3408193) (lf 44531361898505)) (node (lf 990895282651873428) (lf 663629) (lf 79171279847440) (lf 990895282651873428)) (node (lf 26941055131685) (lf 15638241445) (lf 85770229153820) (lf 26941055131685))) (node (node (lf 13355901063) (lf 135802102669463) (lf 3547567) (lf 1108015258624950299)) (node (lf 12013707411) (lf 106115624304824) (lf 3318163) (lf 12013707411)) (node (lf 53328528793629) (lf 52232641372183) (lf 810727104206766096) (lf 53328528793629)) (node (lf 8707709976289488486540) (lf 197919140266084) (lf 1144001175227203614) (lf 8707709976289488486540))) (node (node (lf 80999653353768227677749252) (lf 516157) (lf 3522845) (lf 792714901499150356)) (node (lf 1237015) (lf 1712327) (lf 3383707) (lf 1237015)) (node (lf 303139) (lf 6510321693) (lf 86867861291032) (lf 303139)) (node (lf 7010555477762724118670) (lf 140203773485231) (lf 1015894) (lf 7010555477762724118670)))) (node (node (node (lf 1597587) (lf 16308936883) (lf 2023657) (lf 95665833820206)) (node (lf 96217938927759) (lf 12953559221) (lf 3506485) (lf 8781713142954398154832)) (node (lf 237595) (lf 8707854109071898132620) (lf 1597526) (lf 237595)) (node (lf 1035923583015338118) (lf 1925349) (lf 711654508803112988) (lf 1035923583015338118))) (node (node (lf 1006706695) (lf 134702591025317) (lf 1040509) (lf 918839883542921280)) (node (lf 82209907429036952849072140) (lf 12819292335) (lf 3391821) (lf 82209907429036952849072140)) (node (lf 86441664234464075638292494) (lf 663569) (lf 702640713149677584) (lf 86441664234464075638292494)) (node (lf 90673421238059478307651620) (lf 15369543845) (lf 10603986974) (lf 90673421238059478307651620))) (node (node (lf 1188963496369373188) (lf 9076653869361651826838) (lf 3260681) (lf 8781587002582412951560)) (node (lf 29139004497941) (lf 565315) (lf 3514795) (lf 29139004497941)) (node (lf 35736342749201) (lf 680011) (lf 79171280338960) (lf 35736342749201)) (node (lf 25841409253391) (lf 8389501005) (lf 11677958190) (lf 25841409253391))) (node (node (lf 95118293049483) (lf 1007679) (lf 3490079) (lf 1062931982679539734)) (node (lf 47832446984211) (lf 1908933) (lf 107212047581200) (lf 47832446984211)) (node (lf 1400995) (lf 6241755165) (lf 1015832) (lf 1400995)) (node (lf 3288719405) (lf 139654017630382) (lf 783720901484331052) (lf 3288719405)))) (node (node (node (lf 1409359877) (lf 1482805) (lf 135256306679992) (lf 819754094670823476)) (node (lf 783713206245908618) (lf 12685058205) (lf 3178809) (lf 9076897092324469669996)) (node (lf 1269907) (lf 5436399631) (lf 107214598225974) (lf 1269907)) (node (lf 3154468875) (lf 1990851) (lf 10469769244) (lf 3154468875))) (node (node (lf 2617434119) (lf 9002857885867424759972) (lf 8523620417) (lf 1144019866924875840)) (node (lf 114910844559503) (lf 17114325167) (lf 3539279) (lf 114910844559503)) (node (lf 105014031999119) (lf 5839167571) (lf 711647914283483152) (lf 105014031999119)) (node (lf 97318390292645) (lf 7449927751) (lf 810734802667208734) (lf 97318390292645))) (node (node (lf 9597722763) (lf 35737953542169) (lf 3457297) (lf 9076861010750892507148)) (node (lf 83417800140907063963435012) (lf 1728707) (lf 3482023) (lf 83417800140907063963435012)) (node (lf 35736342732825) (lf 2056413) (lf 711654505045000216) (lf 35736342732825)) (node (lf 97318524510375) (lf 130307497500845) (lf 12214829110) (lf 97318524510375))) (node (node (lf 112710479126669) (lf 1548467) (lf 3309863) (lf 1062946276330831904)) (node (lf 86871553228934) (lf 630859) (lf 107212852920344) (lf 86871553228934)) (node (lf 10773348927598900822020) (lf 794719) (lf 95665833492504) (lf 10773348927598900822020)) (node (lf 106114751783085) (lf 893009) (lf 864785692898099244) (lf 106114751783085))))))
set_option maxRecDepth 524288 in
private def p12250 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x11b2058c0b10d21006e00d868d0d3a0bc41fe869883b70ebc11a818883930bdc3484197858a1a0a058c3ab0611006e1f2869905f6196400d865f05e21a54058869d077e0bec32c801b0cbe0074353805508a20c941cc866d03ca1a241f5818e807f0bcc34a401b85f6196401f801b0042065c343403f8a6a1a9c17d86590d521a2401f845100ad00fe34e83c1083a1a3c1fd80c10d4e0e6401f818f0cf6074c0ed82070cda071c0e4804703451aa61fd869d03ca19b419286688d4f0bec32c8039006e1a240f2866c8cd30bc434a4535846613be17d865909d7044c34143fb8d320f961fd869c821f043c34140b181621a0a126c6d50d3d042617d8659021a042434782350ce508ce20e868e837f06fc14240ab81561a0a0efc2fb0cb2072e0858682832f071c0e541838306071c0c383e5072a0e5c116819703be00340ba8177049a0a120c1c233030506ce20e869a804b00940d9817c8837106c34f403f807e091c1744405880a1a320e5c3af030d060e0e581828153197c3398683025602a429a44e78d2a138e18f869885fb0c7c34a42fb85fa0bec34d840388061a6226fc68d03d20162254c49b04910eee06683bb0cd107b60f684a889b30acc16844d785620b3a266c2c1071a0512265c3a7079d127e1d283ce804f009c24f44c9826a15aa263c29b025d13061598140828f0e340a3430986120b8201ec03d0da512e61de818e896f1a84166449f8612127a258c075003112a61e686be829b161c2b7814d0ac9041601c810488bb0a4422e442d85261aa21b2c0370da50106020836482df05bc3604127822e049a09dc1190275020e1bd808288571084215417b82de05ea0bfc16f02fd04a608b8128824b045c092413d823204f209cc119027104de08c8136831b05c40c642e785b20b9a0c7c171031d108e211842c88df12c423744a789ae1302252c4df0971117e26f845e892b138c24a443189d610c21a0c4eb0681126627584b6889313bc224447d89de126222dc4e708b50d6e266835a88db132c1ad4449898e0d6a218c4c906b509ee253827a8683129413d42e580821af20d5c38b0891065615886b082ef05dc0d5418b884a10c20bac175032904ae08d812a825b046c0964133823604ca0b9c173031506260b98188830b05cc0c2418782e6061a16dc2db05c908760bc821c85bf0b7c1a0418382e6060a0a3c11d028d050608e814083cb01240f24433884a10ca1ddc093003106461dd819109b21b3218ac2b70d4d092e236827b09ae12a20c8c17108fa0c540c841998206004c04e419782ea06640cb824b03bd01e61bd80788dab0d1c171c2d705c50ba60b88190814f029c02a42dd85ba014417446d3877a0f1a251c4ef094609ea267c3d507e50f1e0b884ce86cb091c35e43158486040a187c39707e507960f283c680b70c54187836480b3017c05d809c80030164000805a8da30f441f946cf88ce11ca0d4c1a905091af60b883c3032113860ba8198899f07540c7445983ce0f1a222c2c1071a050a141c1c903820a1201dc6cd0076136c02b8257899e116212ac2550506095a014c16f005110fe0e980a085a7001c07f410582e2063c270805682030b4c222843f0be9003e082800f02010fd620a86bc87cb05cc017818281d303340744079802601e41fa43e387ca0e5c1f1448589be1212366c3bb079d1b2e0ce81dc8d93017c0434669819a03fa2c4c337011e0fac33444f185660b3a075c0cd01d512ae02f809c893b1abc142840b0439034e08e80d306c9068e04e81a300be074221ec4410b11052e21e814a82db09ec25884aa82cf092427884e30939052e0b38565029615ba0b3c15102ba16620abc16702ae05b40ac856c82af059c2b781570b0d059e0a8816902ce171a098c11b02611b1e15882ca8d8b079c1f946c384260a12325c175079a0e82270c39908a1124627084908c7f003c009809a89cb06840f742e185ae0b8225ac4e5096905f60b7817c8a6b048429a449f85ae0e9c170402984460ea4014817e84c3098423e84e5093d18f616082bd014110ce1c682c10865112e08c82a701e204e2224c1190556024409d4143823a050a21ec16902c605642af42d585a618fc21b863c85a710f4221864a84fb0b5413e82d2800b001422584488d6307fc358446389c6118a360c3a902f91afe0ba81968d7b0aec21743c782ea0f1c0cb44d989ca136226ec0cd020510d621284348943137425046bb85b605cc01a801888f708c411d828488c3139c23041e389ce11ea067c0cf0509077e0f181df050911c623884ef09a11ae616e82e88d6b046c35a46b785360b4225dc4ef097512ce27384b2898713bc26144bd88ce134a226c44d0979120e2758482898b135c26246b586f60a6c098408586f60212217c425085d1ace1e883e08d630a641654083810604c2357c17702f20a120e7c1a1039d02de226845f016d119e275846681a7034c0a146ad85260de422e46ab867e0d4a354c3d903751a9e109848f83420a7414243f7822e0de409343f5826204b414f80ea8733139423e40a187ea0e641fb409f813e0034050444f889e123a279c1dd09e6122e26f848a890f13bc24346a5819a00620a2c11d028913a627584e88d4713bc238447789ae11da350c27f04a1021608d8085054204c222ec11700ce04a405b846709d61172097c11b025d) (ReplayFast.packedGroup 6 0x193c329832b009211fc17280410002114c22884b505ce0d3c1a680f7007e0146259803902e2008c1d3800505c60b841808371065211342364041803600a4019868900961a5417d86590072011c33d80370d36012423f82e500820cac17d865907860b6401c81710c9e194c02b845308a212cc25a82e7069e03dc17a80050d220c041d381e500ca0b82024c2fb0cb2095c02b8041804600fe17a8690807b006c01480330d1219ec17d86590d1e095408682470ae500de00d802900661a240258695008e19ec00383af0312087c084841d0d1e01041238260806701240f6402985f61964336803700661a44011830f00aa095c26d803d0052132c34d4029883a00a201ec02900a21a241de81b280530bec32c866d006e00cc3488023061e0154228839900a21a24014824305d20b940544029807a00fc0078145001e00a406682fb0cb219b401b80330d22008c187805508a20e64028868900360e34081804f0d2a0f0c21f818e807f1a3c02886890cf6091c17d8659021a00f433686830282132201ec68f05f61964336803700661a44011830f00aa11441cc80510d12006c3418113007a014c33d8247026a06342b581d3007d014e01e801b0c7a003a01fc2c1014100f600d82b702e900ce028868905f6196433680370c9e194c01982f70d3600f43438021058a0ea401083bd006e114c22881e3073205bc0bf836509720ba4108828b03ae07642518481037500f6019865f0cda0714175831109cd00ce028868905f6196417b869b077a19b40538451073200dc174825709b600cc01e868e8067014434483bd005200cc123867b079e03341d183a9074a1a1c34f823d02e6071404280ec807b014434482fb0cb219b417b869b077a029c12b84db05b900a60288689015619b417d8659006e01443448673003e0bf43478111007a029402984510732114c23083c70d1a00a434d805d0d2201c401f869880e30bec32c8111003e0304341865f0242106c1a3822701c50176028868905f6196417e868f0ce6007c3368037022200f4052805308a20e641e3868d00521a6c02e8687032e01ca02ec05d05ae1a62014c2fb0cb219b433982fd0d1e0144344803d006e007c08880a500a611441cc83c70d1a114c0f180290d0e02b4348840300bb0edc01a82fb0cb2007c01b8111014a014c229845b01821a0c32f812100ba01c418282da815b0bec32c82fd0d1e19cc00f866d006e044401e80a500a6095c26d84ca81570f0c054c3bd0d2a01be179869a807b0bec32c866d015619cc01e806f05860bec32c82fd0d1e044400f866d006e014c22b84a100e61a1c132821f044e1a7c1da818480e7115c25082fb0cb204441118264807b01bc33982fb0cb20bf43478111003e19b401b81ad053202a434c803d0d1a08cc029845303c605ec0398686815306b403782c30ce60bec32c82fd0d1e04440288689003e19b401b80af00a6115424880a90d1a07540fe40a98ce60bec32c801f05fa1a3c0d6866d006e0444057805308a6078c0bd868700de0a64039c1c7015101be33982fb0cb20bf4347811100a21a2400f866d006e02b41c88393063a1a64057805308a611440f18399078e063c174868d03a6075c0ec8245041206b4037817b0d0d01be17d86590ce6007c028868905fa1a3c3368037022202bc029845308b605c43278653035a071c32f805d00e601bc00283070616048c065816d06420d6a18ec0ad072219cc17d865905fa1a3c08880510d12007c01e868d020a074c105417b844605ea056c67305f6196417e868f0222007c3368037015a02ac02940ad80a21a24056831d0d3502b61928699007a1a3433982fb0cb2007c336839708a20e6410581d301590e5e17d8659006e0b12056c0510d120bec32c866d006e0e5c0c7403d8ce60bec32c82fd0d1e04440288689003e19b401b80ad007a014c34d845107320f1c1cbc3c30cd10c9633683250d3600fe18f803e864b0bec32c8673003e014434482fd0d1e19b401b8111015e014c18ec25709b60ef41e742fd85fa19ca187c2330cd90bf617d86590cda02ac20e869b00a21a241de82fb0cb2007c336803700aa095c26d84cb0d220b761e783a307520e94343869f006a0c7201ec0510d120bec32c801f0cda00dc056803d08fe095c02a423385f602ac32c405184661a6c028868d05f2102434c42d785da0bf206ac4b305f6196400e824d08b606140c481ad006a01bc34882d7074e0b8c06e80d50a220012126c3a3076e0ed4126869084c700c41da823d031108ce0288404840b0ea401241c5876e00d416d418387aa05da0bac2bb0141014600d81e7079a19b40e2869b08b2001c028804d02ea1a540c1845709420b741f980a107aa0aec11982430cf60bec32c8259021a094c131827f04260b0c0c482050416074406084e285bb0c3c00d41c58cda07140c1c2fb0cb200dc053865f03061a1c01082c48307006c0f383cd05f6196432a8651038e00bc35f8187030601341db868f0cf61a44086802300ad071600d81e7079a195432882dd0d0e1afc0ba800701420fcc15d839707aa061c0c481c50d850b7600d83cd07520c9416e8694864b095c26d86cc814f007401b80a6863b08dc0c4430985f6043c32c42c58156015200dc69d00360fe434d401b8d3a006c34a831d05f21a620f2c2e305c20dc419f830d094a)) (q (ReplayFast.packedGroup 6 0x104400f40b7816e11d20c5c5b7025a17b20c4c11f042a123a096c08b055604b20c3c48508d5061602686be81cb0394073801880730dd41ee8038827f007c20a813e82ff163c07c856e81a7050c069810282fb160c31980f30b8100c611f82410062061a0bdc3d90c0505d610a801882e702342db4171853a123c3578217074101560d582ab00a905be072801882db07e42e94165842e0a1204ec143028a011c04e4147853a08b40df413f871a0b040a18145008e0662009c013020504ee22185e0826b02341c5813a8267007c0658432825f0e341608434807301ac1988038825b0e1c09d412981f20e1c09c412386f2029a03cc29f025d008614880208013002403c4121856600da089c37d0d5503860a880e08167058405940b5870e02d2017c28d005d043e14880ae80370a8400d40838236020a057c377015d043614381f9058d03b61bb80ec82130d7c0994107870e03cc09c410583f6117207bc37b026103b6034812881c70b040a34045808a1372070c14902aa14da06fc16502b6157a06ac14f0ac5032e1e483f2819307a404f40c78a7a052429b40bd87a2192a05ac0f3026d02be036812880430cb41b5806d0252008405740b386de00ba058c1a703e102be1b58038815b0dbc0b180a681570ae407e8140815306f413981b8814f0a44033812881470ed40b9407387da0772038c07f025901be1f684f30845019615a82ce80bb0244011c1dd00460ca202cc1f305a1015e14b82ce80ab01240ee40538562014613682ce809710540c5404988ee1232020c29b006500fe03f86b4807b08ac24984970946129c1ac8348807706740fb81ba80730bfc186403784060b42012c29903fe009201ac2af04d60b2a019c2af04d60b3a017c0d7024d00a615a82d0804f0804012c2b105a1008e22784be80431294235401d898a13d200dc07d02610016135827c8007011c35240018052022400d83e705f61964327865300661a2401c80010d0e0084001804b000a0154229845103c60e6400e80230d1a016432f80250d360ef41d4816f09720ba40bf81b50362084415281dd091609ea012c01b0052000c00e804b00461a3402c865f05f619640198689007200043438021000a015422984b305e20bb4058869880470bec32c801b005200cc344803900021a1c010800500aa114c0f180030046197c012820507561a6c17686908047007401480030096017c04e80bd0d32101c037401d85f6196400d802900661a2401c80010d0e0084002805508a20e6400181d3097201ba002c003000a0bbc34c40058052012c00d82fb0cb202cc05a84df0cbd000e00282fb0cb200043438021004611e40be81ad003a029400d80030051008e00e80a50d2a006c01480330d120f0c17d865900720e640c781d3013e028400fc2c1071a062a00ec695000a006c01480330d120f0c17d865900021a1c010803901120f9c327865300aa114c22881e3073205f40bf82e5031e0a2c10882a5033a0d0424481f703b90016000868707521a6c1d581c8800707ec34681e9040d0006000801b00061a541e586b88007001400181b2800b0bec32c80050ce6007c001869b075e006c01480330d120f0c00080390caa1944347803d0222015c082845303a6118400e80130016031c06880a30312061c09f821f053a012200ec01b005200cc34482fb0cb200e40028673003e1a3c088805708a20e641728243007a0004081400580061a6c1d7801b078a000417d8659005200cc34480390062076c0c4868f007a08bc11c80cd000a1144277801d00ad0016066801b005200cc34483c305f6196401c86550ca20e64172818f0486074c083813f099e0a12001c2fb0cb2001401180030ce600c413182350d3e06241d2803e8007008c002801b005200cc34483c305b20bec32c8039003e015c2298451073212d40c782e703a6000c11b869f074a00ea001c38305f6196400f84b3049a000400d802900661a2401c808907ce193c3298189001200d4017809d0d22197c05283a705c6009c06a833f00060142011c005003600a401986890786000417d865900721954328803d004619cc00f8057020a114c228825703a612cc230839909b609341728243093e1a7c02083a70d2200d40c48187043e08c411d8053002600dc09f810680a70bec32c801f0052195432880a30d7604fc06380498d060a1406f81c30242197a020c2fb0cb2001401e80230ce6007c01d40378012018423d81888047000401482fb0cb2098c066869f074a00ec00ec023003a1a4432f805f0d75001617d8659000a13ac347400585f619640028235021e19ca002c1df0cf600141848672800b000417d8659003600a40198689007200c4066818907460642000c2fb0cb200a4023867b039600a4023804b0d2a0bec32c80370d3600f400d80330d120f0c33d803900021a6402082350ce6007c02b84510732063c06482e5054a0bec32c8039046a19cc00f80570636114c23082370d3e087c07083430009010617d86590052012c34a80370d36001c0c483a3007f0edc34880230075001617d865907860b6401c81710052022400d83e70c9e194c10f8235046e19cc34f801f00ae114c2288461000a0e64070818f080e0d140cf831903ba113c1ad400185f61964014804b0d2a00dc34d801b00661a241e182d9008e19ec01c808907ce) (q (ReplayFast.packedGroup 6 0x31c29740d581aa05340af8153029216aa0afc5c702be16620c8c29b02550156048805482e310940b8418b853a123c0c783f2830f080413e4183887617d2092c12502ff12f41c7413983721b3c09c4107805e1b3c083417d84d206920bdc3770379056e144815a82130a9c0844175853613c2090c299024102ce14680b282e7011c1dd416f82de14240b0850082df053c0aa84fe82b70a440ad416d881e06041dc415d852e1b1a0adc2950c01055e1b683690c7103860a580e1029614ac0b0853281c303840a78528828f0db41b785a081bf119c08740d581be035406f856d02c2165206fc16b01bd03560aa80d4826b11c409c40f7853e046c3578175050901fe03f80f68027055c009815502d614ea009c52b02b614b2006c00d002504261c380f9027900ee03683db007500de15a8299006d032610186b680cb051c0914025832a00940da829b056a01440da82b5004a0a6c16880a5036a009408d810905360ad403280c9001e057409a81730cc10326212809f0192078431f849d085d0196135806482cf0eb41d8841e82bb05740be4065836a009414d806482bb069c0bf4109804a04240918194821306d4052810902b904a60cf8102821306d400f843307920b041c680250236029414d84f1099a06ac0438147025204240d14147803e0a6c27882c1071a050c12781ab099a10cc08d8425028e0a14030828309ba04aa0aec0870415054610e8284828f0344205821c8253021c10340258252009209dc1170232166209ac57502a216da094c57502ba167a057c2a9015d018e0318628824f0674145834082470a6c26c410d851e10aa01cc483068208840db40318062190c1ed860880630f5c0bd4025832a00e4012803081c7096c124403181c6167c2f88379006217640c58473021a15d208ac2990065038e2ea80e30bba0a9401885d90bba06d42cf85f106f200e414c82b5071a050c0778211003e10441678259049215d424d810d88ce00ba071c19f036902de15480af082603d40b340af870a060a054c3e907d6186a053c08d0169021e21981e90999020e13f8252807700ec0c380ae80f30abc20a84b680e701e4234406183d6018201cc0310b3e17c42e985d906f20a340538467095e01cc12c80390b6e020c0b685e105460b1a041c03900e617c42e985b70b3e0de405384650d4605bc13585dc807317c409d85d3056601cc2f8859f06f209ac0418039010e133404481150391021e01885d90bba084412c859f06f2174c053846500ce10841468117014a17cc15484a30aea035c05b81af0cb6021c3374039859200e40d640738be2167c1bc85d3014e119435180730b6e02a40c885e0815301cc2db85f10ba609f40f9859f06f2029c235848508ca1a8c033812280e700c42ec80a500e605b42f0820d0cfa097c2ba40738be2167c1bc85d3014e11bc276846b090a119423e806700621764146827d03e601cc0868437085a0f642ee85f304ea09e421580a9044a038a039c5d30be2167c1bc80a708ca121c2ea8083033a09f40f9819f00e617ca091c42d04ea04d2086c437033e17ca043c02d010d038e00f8433082207a4071824881bb0a341b980dd024d03f61538128816f0a3c05b81228153019c0548122816f035c23484950451020e01885d90ba617542f885dd0b3e08440ce829302460a9421081c280c710dc31540318062065201cc4cd057a02dc168403184da17c422181c701fa00e404182bd035213340448197028e05b410980a500c6083401840fd814a051c0cb816d033102de0f4843280c716ac19b86ac807317c401c8194806319340418147053e03f401880630cfd00e60418039056e0a5c13382ce80c70f642e94039832a09b40cb8039088618ba01cc19703a6043414f81c7028e065c0b6800f02de11cc24c84430b0e03c405b833700720f6403186750c6e19dc1898130821b071c0cb810d03a7110c2e341c7832e051c22185fe821b0a9c0b784730d46119c25681230aca16ac12e810c8353065c16a41998332083433e4199833217820cbc083052e135a018c197006105b60b685e0834f03d407885ca832f0ec41f041838826108a07ec429035102de0468337016e05ba058c0fd01f60062026c0b1009a07ba0b7c2a7026905962138164822b07ec2e940b1822a07c2043c6c9010e00340d380b1022b07bc1e684e08107020c0ca406180c2060a041c26d032d01e6231811480130a7c08d837b010600240b78078832f065c0e3404b8576012a0e3c1c70bc1013e027810280ab067402a4031847e0ecc018406f871201ba0e5c35706a501ce156808f00e50516159814483930cdc22e405587d601520e3c0a5028e081c13e41b3836618620e2c2ab055a173a0e1c117049502a62358485015106fe1b980d9024d06f60348124828f065c0a381b5056a17820dcc29507ed06d60d685f0832b065c2f04147832e17841368195032e178413681468357050c0238144828f065c0d5829d05961782084c29d028e071c11a8108835706ac0cb826d0bc1010e02184aa836710dc30d41ab83560a7416741b188fa11920d1c6d1034506b621b85f28357029410541a5842610541284171857e05c20cfc415003d038e07780e2833315d412e85dc82e30fc41f78170832f110c2f8418b831617520c8c2a3026905e60bc8174831f10a40d28284831b) (ReplayFast.packedGroup 6 0x2c032811e80170004005816102d210ec22081cd0a7213340cf80fd0242008a005c00105660dac00a801f08220ce4220809700420df41c784d109a6130c2338499033e029c00585390b52168c03580f507b6072a005c36b06fa0e3c26a845f09a6119c268847d021e073c2a485fd0202002c0bd806901ea07cc13782710095029e0cf836b01fa057c26681cf0047022401185a48043068c30385b101fa008430b409788820ce400f841106d604840d1837d071e134426984d508fa130c233849908be067c2a285df01ea0d4c2d0835701da05ec034830d04de09c4200804b8172092200ac00102f20df4196843b0882073404d815f0c590006000811f06d6005401b80db06fa03cc0aa833908820e3c00884d1054e130c31883f507ce02f40898638802b00540aa804a802b0054025c4410b7100561b58381067211040ca80f3071e004426884d304ea09bc15582a70d46120c00a80410bfa184c0c180170aa5005615a80c9002a029c2a94015856a032405a8089084a0054053854c802f0a6c0134001823e0dac00b8001006e0df406d804b067211041c785ad01be1802025c11f002e000401b842506d60e040798339088200442d682ab054e026c30a86310c4605bc0254037888218ea00bc44103ad000601b83e3002e0df41b5800102fe11040c94001802e0cb4079837d056a0dac1c7801109a609bc15582a708ce110400080ed021e073c2a485f704020402000c5a30b520f6c20a83f500020f9c05e4037812e00dc0634097802e0df41b5811500a2025c0bf84410b7e02cc2cd409786fa0dac079832d00220e3c15582a7088216a40e9815d0c25005e15a8097032211042d880170c0d06460cc81a3012e0dac101811502020754367819083ab0e0422581d4832311040c8407381ae01ca0edc2970065020e15a8415006609ac04140bd82320df41b582ff065a0e3c00884d104ee12ec05e41d981ea104c3554193832616ea0e5c1cb0619075e0b081550b3501f6150807d088a13340038137025506462d8802f0c4d006e159807d003606441ae81ab09ba050a0eac4410c6902f60ea8326812f05840aa8596809b025c02680bc83ab0d2c22441bd887606f20dfc43b037d074e26884d30d46119c225802f0c41073e017810f0bf5008e2d485a306720a941bf82ff07d6008a02ec1f7033a0aac17f83eb00b907260e481cd888216d20e4c4390b41071e0a78566838710ec220861c837f040c30641bd888219120bfc32d02fd06a614c82030069064e087859a830b0f340c2418383f606a2028c29700a105f60a4817c81cf110430a40db8882172201ec421081a096c10880db0079017e14f80e70255008e0ce81f7004500560ff80150326017a06cc36f01b1023e047806e823f11040c140cf823e033a0ddc44708761104320401980ee00620dcc16902b206de2208570836310ec22085d0835f10ec220855c822310ec22085928173044405c4019810200620d4c06b07b606ea0d3c3eb0d9502b636780ac834b1104223863a834706540128540833311042e64195888217ba028c2b500a105e621d84410c9105760ff814184da0572058c0b10281025604a8093003102ae04a80aa82e702ec01a406582be0192071c02f0362038a016c1730059017e0b9805e825305cc094400382e6000a072c17301c902c60b980b0801305cc004413782e604da00cc173003105de1ae814280ff0a7c03f41738a3a110428c410388820092005c0ed015a1812003c00b000e040a02ac1f700a9034e0d580d280df0ab4037407984d601e20b8c36906da17aa086c419003d038e10880e280bf0adc0d081f102360a8414282190436017c03b8081003102f615e8097028100e601c810c80bf06840f781cf017a0732016c05f005a000a0a8c195029b111c22085e2826b0cfc1be835080230e0409a838e80070044001414b802205e207bc01101ed039600880e4816300440584009802200220a3c01102e104de00881728033004400c4129802201ec25840bd80220ecc05e410780160b4a07fc35d013900ee0b081be8023146c008814a80430a4401d401787b6008200ac1ff0299004600a82c1071a005c008812881fb025c266409b86de051a00ac0150882068a00ac2b500ae026c15a8017002203fc0d38425020e0e7400b839f002a046c14d86b7004e0b3c101826d02ee054204dc09b088213f204dc4470332023404d84410a41026e0d480150022026c1998199034a005c07f81a7036e03f428280f3026d03f61c080fd01f206ba0dbc5070a3e03c409b41a7856a1054135825304fe069a09bc381026e06be23a86a3089a13441c782f906aa198c1fc83288353066400a8011013606a40468333034a199a0d4c3330332069400b801109ee03fc27d80f30ce9069e1ce839b082a0fd413580350d8a09520d2c1a50a0205a427c41a582b2055427b41a3888e14820ccc4410a1d05be1b18314825304a40a140df81be134a0a3c1610331041e0b7850d028e142c28a85030a2e0a9c083851283330e3c25e80b2832f0aec1358415010600d20bec2ab020d057e14b815e80e30dec038415f8566014202bc26d00ad049615d817c81b3058406c812482a71a5c349831f0cd5053615884e48297052c29184370a49052e21d84410a4d040614b82d081c304042f285e10872178a063c14b01c2)))) (q (q (ReplayFast.packedGroup 6 0x534002800f0002057c0d840018002001400781af02b20022007c051000b028c08f814d000a067c03280010346003c081833b0aee00542d0400f8002110429c8531002e154a002c0210372001400081a30042040c2dc833b0bbe03e41538171002100160208021000200140818052800b00140008299005207fc0d18115006e01c2002c0210002068c00780050206004c2b3859b012216ba009c1030676012c00a80130af5001615a826b07ea1054002803303ce1a82007c0010346008419d81030046168402580150afe003c2bd40238042040c19d8001034601fc00a8054804311040008544802b0df404d4013811a00ea000c1950002047a005c2b10402009c13e828104d60132000c01300160afc00082010202028a000c4470026000401080d500c2058400440138002002c0098015088203f4100821f00b6008c13583f5082a06a40cb806301de041c074821f08820dbc1be8577013600bc1ff840900d9008e00580fd0002004c220805b06fa012c011836f054e01ca011c0230b09012e0db80170b850056009837d00460352009c0010095002e005801300be000400581c900fa0442005c0150002067c04580af00260174035806706de002c07982ab00d1022e00a814d033e000408a837d00fe110402d802300ab06dc2bd80550afd01fe0cf81150882016c2d280b90b35005e0b0801680e703e40344015802a004c0514067888216fa005c16100150056000801500ce01c603884410c2501c622085a50afe016c00b4037806e11042d08577002f0dbc00b4067802a00040334037888216142d480370b85019e22085a106de15dc0be85b880b7075c0e380b2802b053415a842500020e3400f8433088a04cc20880ef07a6034c00a84410bad005622085df08820d9c152805b0b420054071858c80b716840b08576802b005406e4021888e008201bc36f02f9005e07a80948003000401f80d501c2005c009805b006e032202dc445033e01c400380ea8003110400080730b150006000857680af0d740984017802e0532005c0130016053c2b0400b8026002c2b4400f829e003a009c21f002500061828000807b0a3c01e4053816a05640a78538801f02b409640098012087c007805700a6035401bc447088200dc048863880a70a5c0294057819201440d840098012087c007807f057a04740d0829d02ca05740dd8425071a10cc0a3801f03120f7c0c0841705be05b402d81d08013087c0078009012e03f40dd400980fe087c0078057013200240a6821f001e015c15e829704da0b340f4843306fe019a03fc15f0115015e03f821f001e0af402b4067839202f40d78111037e019c19a80d8811701cc06a407f899a06ea025c4410b41004e005800f00960144009811080970354009c01302aa012c059805102c210e42ce404b802601440258155007e02c2009c16b02aa004c03f80010b89003e007811100a2032a007c0cb052e00cc00580cb015e031c02880730362003c01f81c901e60aac1b78068801f014400781b1035e022c07980a1013e0fac33240cb818e02bc00580d501920aac22380c901e6032c06440d5888e10f2065c15700d1032622380da818f0694220843b00a2192205ec4410876191a05cc0550b4502d629f81630b3502c622080b0816715c40b0859a816315c40b4853e815f02c40574091867e03cc1b4815507020464199838f0022134426982770d46130c2188091016902c60588051038502c622380e680ff01fc06a40af88821842005c00b014711042ed406b88821602030c4410c45017e21d84410c5900ee1b781630075017622085a68087010c260403b86760412005c061088e028c005829d088a133404982c1071a06ac08e806b000e052c0c781328017014421e805100be00dc010815b00ba06341be8021088218c431c80f5001600ea051c13f00c10246191813480c3057c0dd405f80be0182041c5830b22104c2c7406d8ce2088c113868501461a2a031c1670d6501760cf80e0809308441528127095100e62f881ad0bb2017402480af02a2080c1008433017a02e400f80cb06060c5c1b384cd011200fc0f980b30be2174c21983e70b3e045c0cf8039054a1772024c1510402017401f820303e6012403180a90276167c0d985f1038a0de421b860b0b9e024401c404982a2080410181f3016217e430785bd055602441c5806d091a189423b8049027a187c0778082816317c40f981510406017401f80b30b3e0de409d820107d616dc2e980b1055600e205ec6d1072a1aca01cc3d9033a1b2c01c84888167054410085d480730a3c21084e9007101b604881a680bb06d4059805d015e02e40a8820300620f8c2e985e7065e197403681750b3d02ce086805c815f02fc266405d82a2080c10085d30bce16dc02e85d4803b02cc00e80ae817302ec26640b3870a0762058c0910ba9029e15c80b0812f08040a0404981220fac08480490d950176197838b00b901ce0008072812b096c017407d86fa008a039c4410bd100be039802e80c31094160838d00fa11140d584cd001a001c07b80610865017e22280ab099a03ec094805f012901ae20a812f024a0f34109811d057610940c5406986660042025c0010379002e00584648003111c00040238666026a010c4410b590006000814c802b119426181128017130c35540018002) (ReplayFast.packedGroup 4 0x6c0018035028a0d84266825903460214025811b050a083c0078067001202dc03140358246006c00181a3001e021c0118063002e0fa400ec01d00b500c6098806d06ba06aa015c33d088a0284033800f00ba0cbc3408657021619e200dc26b02e9000e14d800300e200ac098835d028a02fc01a4003800601cc26040038006006c01f8073028a13341ae84c7019a011402780310182048a018c0c304020284033803107c6054a039c0030176048a001c2b3053604ac098835d028a050c0498007000500ae159829b015601c4095813106ba05140a18093026e03940158039018901c614d807b00ea05cc053406d825604c426e817680d7029403b82b301fe131a034c2b30536046c034814502860344001828506be131a034c2b305360d741b080cf098d0006000808280cf00040544039800200e2018c00100610196000857880c700042a840618002152a02fc0010af90176000855480b700042ab40558002153a029c0010b2101360008546809700042ba40418002176201dc0010ba900de00085b6806700042ee402f800216ca014c0010be5009e000859e804b00042a14023800214ba010c0010ab1005e000855a802b00043054013800217c2008c1f5033a023a007c0010049002600080a1067a156c2c4861a800b0004012855a8003)) (q (ReplayFast.packedGroup 3 0x4e2002c0510072043413e400380a200e2000c2b30006006c01a80070012003404e838d000a017c0118053000200440324005806a006c00181a3000a003c031806107da0072002c003003600240068035056602741c680048013003c15984c10112111400380350036000c0d1829b00c601340308017033a104c02c806e800f006c159829b0012001c040805702850026159829b059e000c042804b006a006c159829b00620024021802a80130a6c159801b006201dc001804b006a00240168047098e01ac010801906ce018c030806900b60a940cd803d04da0152004c29b0566006c01880090382048a004c29b0566) (q (ReplayFast.packedGroup 2 0x6140cb4007854e001a001c009001e000c012400781e2001a004c029086e004a002c26b030d00060a88013001200440028001001610dc006802e8023001421b81210029003621b802902be00e413e8259022e1084222800d003e03bc208803b009200ca006c051008100260ed826b007209f2003c0d70292) (ReplayFast.packedGroup 1 0x544009800f004a00040048003056a003c01286b7006e009c08080050716012c02080070065001600283f500f2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12250 : (runProg 5 (evenMask 217) (s12250,get4 s12250 0) p12250).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h20 h39 h56 h64 h80 h84 h100 h103 h108 h120 h124 h126
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u100 Z2276 100) 108) 124)
  have u106 := (R u124 (R u108 (R u100 Z2282 100) 108) 124)
  have u112 := (R u124 (R u108 (R u100 Z2285 100) 108) 124)
  have u76 := (R u124 (R u108 (R u100 Z2288 100) 108) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s12250 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1235,(R u64 (R u56 Z2855 56) 64),(R Z5462 u126 126)⟩,⟨Z290,(R u93 Z1486 93),Z3527,(R Z7464 u80 80)⟩,⟨(R (R Z561 u76 76) u107 107),(R u45 (R u39 Z1886 39) 45),(R Z4056 u76 76),(R (R Z561 u76 76) u107 107)⟩,⟨Z927,(R u45 Z2386 45),(R (R Z4989 u76 76) u126 126),Z927⟩⟩,⟨⟨(R u1 Z38 1),Z1316,(R u45 (R u29 Z3115 29) 45),(R Z5596 u126 126)⟩,⟨(R Z351 u103 103),(R u93 Z1534 93),Z3585,(R Z351 u103 103)⟩,⟨Z682,(R u39 Z1986 39),(R Z4548 u126 126),Z682⟩,⟨(R u93 Z1070 93),(R u113 Z2521 113),(R (R (R Z5086 u20 20) u84 84) u126 126),(R u93 Z1070 93)⟩⟩,⟨⟨(R u1 Z104 1),Z1356,(R u64 (R u56 Z3278 56) 64),(R Z5752 u126 126)⟩,⟨Z395,(R u93 Z1595 93),Z3713,Z395⟩,⟨(R Z771 u80 80),(R (R Z2133 u106 106) u107 107),(R (R (R Z4793 u20 20) u84 84) u107 107),(R Z771 u80 80)⟩,⟨Z1124,(R u49 Z2588 49),(R Z5253 u112 112),Z1124⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1437 u20 20) u60 60),Z3413,(R Z7053 u80 80)⟩,⟨Z483,(R Z1735 u36 36),Z3854,Z483⟩,⟨Z790,(R u109 Z2320 109),(R Z4908 u76 76),Z790⟩,⟨Z1177,(R (R Z2782 u120 120) u126 126),(R (R (R Z5368 u20 20) u84 84) u112 112),Z1177⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R Z1251 u120 120),(R u64 (R u56 Z2860 56) 64),(R (R Z5501 u112 112) u126 126)⟩,⟨Z300,(R u29 Z1503 29),Z3538,Z7625⟩,⟨Z567,Z1937,Z4124,Z567⟩,⟨(R Z933 u84 84),(R u45 (R u39 Z2396 39) 45),(R (R Z5010 u76 76) u126 126),(R Z933 u84 84)⟩⟩,⟨⟨(R u1 Z43 1),Z1328,(R u109 (R u93 Z3151 93) 109),(R (R Z5645 u112 112) u126 126)⟩,⟨Z355,(R u29 Z1566 29),Z3595,Z355⟩,⟨Z695,(R u39 Z2001 39),(R Z4733 u76 76),Z695⟩,⟨(R u93 Z1083 93),(R u49 Z2526 49),(R Z5136 u126 126),(R u93 Z1083 93)⟩⟩,⟨⟨(R u65 Z126 65),Z1383,Z3319,(R (R Z5862 u107 107) u126 126)⟩,⟨(R u1 Z408 1),Z1643,Z3735,(R u1 Z408 1)⟩,⟨Z778,(R Z2159 u44 44),(R Z4811 u126 126),Z778⟩,⟨Z1135,(R u113 Z2612 113),(R Z5266 u126 126),Z1135⟩⟩,⟨⟨Z262,(R u124 Z1443 124),Z3454,Z7148⟩,⟨(R Z506 u76 76),(R (R Z1817 u103 103) u107 107),Z3874,(R Z506 u76 76)⟩,⟨Z795,(R u45 Z2330 45),(R Z4924 u76 76),Z795⟩,⟨Z1184,(R u56 (R u39 Z2795 39) 56),(R (R (R Z5388 u20 20) u84 84) u126 126),Z1184⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u29 Z1255 29),Z2999,(R Z5519 u126 126)⟩,⟨(R u39 Z320 39),(R u29 Z1508 29),Z3547,Z7761⟩,⟨Z579,Z1963,(R (R Z4261 u20 20) u84 84),Z579⟩,⟨(R Z960 u20 20),(R u49 Z2490 49),(R (R Z5050 u76 76) u112 112),(R Z960 u20 20)⟩⟩,⟨⟨(R u65 Z69 65),Z1342,(R Z3260 u128 128),(R Z5661 u126 126)⟩,⟨Z364,(R u93 Z1581 93),Z3620,Z364⟩,⟨(R Z721 u80 80),(R u39 Z2034 39),(R (R Z4749 u76 76) u126 126),(R Z721 u80 80)⟩,⟨Z1101,(R u113 Z2553 113),(R (R Z5181 u107 107) u126 126),Z1101⟩⟩,⟨⟨(R u65 Z130 65),Z1408,Z3351,Z6682⟩,⟨(R u65 Z446 65),(R (R Z1656 u80 80) u128 128),Z3758,(R u65 Z446 65)⟩,⟨Z782,(R Z2211 u44 44),(R Z4844 u112 112),Z782⟩,⟨Z1146,(R u113 Z2708 113),(R Z5312 u126 126),Z1146⟩⟩,⟨⟨Z269,(R u29 Z1469 29),Z3460,Z7233⟩,⟨Z518,(R u100 Z1850 100),Z3883,Z518⟩,⟨(R u49 (R u1 Z846 1) 49),(R u45 Z2334 45),(R (R Z4935 u76 76) u126 126),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1198,Z2831,(R (R (R (R Z5410 u20 20) u84 84) u112 112) u126 126),Z1198⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u93 Z1292 93),(R u124 (R u108 Z3088 108) 124),(R (R Z5579 u112 112) u126 126)⟩,⟨Z343,(R u93 Z1528 93),Z3572,Z7810⟩,⟨(R u45 (R u29 Z634 29) 45),(R u39 Z1978 39),(R (R (R Z4294 u20 20) u84 84) u112 112),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z986 u84 84),(R u113 Z2511 113),(R Z5068 u112 112),(R Z986 u84 84)⟩⟩,⟨⟨(R u1 Z91 1),Z1350,(R u64 Z3267 64),(R (R Z5736 u106 106) u126 126)⟩,⟨Z379,(R u93 Z1591 93),Z3675,Z379⟩,⟨Z747,(R u56 Z2044 56),(R Z4766 u126 126),Z747⟩,⟨Z1118,Z2574,(R (R (R Z5206 u20 20) u84 84) u126 126),Z1118⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z1413,Z3357,Z6876⟩,⟨Z472,(R u49 (R u1 Z1675 1) 49),Z3793,Z472⟩,⟨Z786,(R u45 Z2308 45),(R (R Z4896 u112 112) u126 126),Z786⟩,⟨Z1165,(R u56 Z2749 56),(R (R (R Z5347 u20 20) u84 84) u112 112),Z1165⟩⟩,⟨⟨Z282,(R u29 Z1477 29),Z3488,Z7373⟩,⟨Z531,(R u108 (R u100 Z1861 100) 108),Z3984,Z531⟩,⟨(R u113 (R u65 Z876 65) 113),(R u45 Z2339 45),(R (R Z4961 u76 76) u112 112),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1215,(R u64 (R u56 Z2845 56) 64),(R Z5438 u112 112),Z1215⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z1241,(R u64 (R u56 Z2857 56) 64),(R Z5476 u112 112)⟩,⟨Z291,(R u93 Z1489 93),Z3528,(R Z7481 u80 80)⟩,⟨(R (R Z562 u76 76) u107 107),(R u109 Z1905 109),(R (R (R Z4060 u20 20) u76 76) u84 84),(R (R Z562 u76 76) u107 107)⟩,⟨(R Z930 u84 84),(R u45 (R u39 Z2393 39) 45),(R (R Z4997 u76 76) u112 112),(R Z930 u84 84)⟩⟩,⟨⟨(R u1 Z39 1),Z1321,(R u45 (R u29 Z3121 29) 45),(R Z5606 u126 126)⟩,⟨(R Z352 u103 103),(R u29 Z1556 29),Z3589,(R Z352 u103 103)⟩,⟨Z688,(R u39 Z1990 39),(R (R Z4704 u112 112) u126 126),Z688⟩,⟨(R u93 Z1076 93),Z2522,(R Z5100 u126 126),(R u93 Z1076 93)⟩⟩,⟨⟨(R u65 Z115 65),Z1360,(R u64 (R u56 Z3279 56) 64),(R (R Z5809 u112 112) u126 126)⟩,⟨(R Z404 u80 80),Z1606,Z3716,(R Z404 u80 80)⟩,⟨(R Z773 u80 80),Z2146,(R (R (R Z4794 u20 20) u84 84) u112 112),(R Z773 u80 80)⟩,⟨Z1127,(R u49 Z2591 49),(R Z5256 u126 126),Z1127⟩⟩,⟨⟨Z247,(R (R Z1438 u20 20) u60 60),Z3434,Z7062⟩,⟨Z485,(R Z1736 u36 36),Z3861,Z485⟩,⟨Z792,(R u109 Z2321 109),(R Z4910 u76 76),Z792⟩,⟨Z1179,(R (R Z2784 u120 120) u126 126),(R (R (R Z5371 u20 20) u84 84) u126 126),Z1179⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R Z1252 u84 84) u120 120),(R u113 Z2934 113),(R Z5502 u112 112)⟩,⟨Z308,(R u29 Z1505 29),Z3540,Z7679⟩,⟨Z570,Z1939,(R (R Z4128 u20 20) u84 84),Z570⟩,⟨Z934,(R u45 (R u39 Z2397 39) 45),(R (R Z5027 u76 76) u126 126),Z934⟩⟩,⟨⟨(R u65 Z63 65),Z1330,Z3183,(R Z5646 u112 112)⟩,⟨Z358,(R u29 Z1567 29),Z3596,Z358⟩,⟨(R Z718 u80 80),Z2030,(R Z4734 u76 76),(R Z718 u80 80)⟩,⟨Z1091,(R u49 Z2532 49),(R Z5143 u112 112),Z1091⟩⟩,⟨⟨(R u65 Z127 65),Z1388,Z3320,(R (R Z5868 u112 112) u126 126)⟩,⟨(R u1 Z415 1),(R Z1653 u80 80),Z3738,(R u1 Z415 1)⟩,⟨Z779,Z2203,(R Z4821 u112 112),Z779⟩,⟨Z1138,(R u113 Z2613 113),(R (R Z5298 u107 107) u112 112),Z1138⟩⟩,⟨⟨Z263,(R u124 Z1446 124),Z3455,Z7163⟩,⟨(R (R Z509 u76 76) u106 106),(R u108 (R u100 Z1846 100) 108),Z3875,(R (R Z509 u76 76) u106 106)⟩,⟨Z796,(R u45 Z2331 45),(R Z4925 u76 76),Z796⟩,⟨Z1190,(R u56 (R u39 Z2797 39) 56),(R (R (R (R Z5401 u20 20) u84 84) u106 106) u126 126),Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u93 Z1281 93),Z3018,(R Z5530 u126 126)⟩,⟨Z328,(R u29 Z1509 29),Z3563,Z7787⟩,⟨Z582,Z1964,(R (R Z4264 u20 20) u84 84),Z582⟩,⟨Z979,(R u49 Z2493 49),(R (R Z5056 u76 76) u126 126),Z979⟩⟩,⟨⟨(R u65 Z70 65),Z1344,(R Z3261 u128 128),(R (R Z5693 u107 107) u112 112)⟩,⟨Z366,(R u93 Z1582 93),Z3633,Z366⟩,⟨Z722,(R u56 (R u39 Z2038 39) 56),Z4751,Z722⟩,⟨Z1107,(R u113 Z2555 113),(R Z5186 u112 112),Z1107⟩⟩,⟨⟨(R Z162 u20 20),Z1409,Z3352,Z6683⟩,⟨(R u65 Z447 65),(R (R Z1657 u80 80) u128 128),Z3759,(R u65 Z447 65)⟩,⟨Z783,(R Z2212 u44 44),(R Z4847 u126 126),Z783⟩,⟨Z1148,(R u113 Z2719 113),(R (R (R Z5322 u20 20) u84 84) u112 112),Z1148⟩⟩,⟨⟨Z270,(R u29 Z1470 29),Z3462,Z7285⟩,⟨Z519,(R u108 (R u100 Z1852 100) 108),Z3884,Z519⟩,⟨(R u113 (R u65 Z866 65) 113),(R u45 Z2336 45),(R (R (R Z4940 u20 20) u76 76) u84 84),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1201,(R (R Z2836 u103 103) u120 120),(R (R (R Z5411 u20 20) u84 84) u112 112),Z1201⟩⟩⟩,⟨⟨⟨Z35,(R u93 Z1293 93),(R u124 (R u108 Z3092 108) 124),(R Z5580 u112 112)⟩,⟨(R Z348 u103 103),(R u93 Z1529 93),Z3574,Z7835⟩,⟨(R u109 (R u93 Z654 93) 109),(R u39 Z1982 39),(R (R (R Z4296 u20 20) u84 84) u112 112),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1042,(R u113 Z2513 113),(R Z5071 u126 126),Z1042⟩⟩,⟨⟨(R u1 Z92 1),Z1351,(R u64 (R u56 Z3272 56) 64),(R (R Z5741 u107 107) u126 126)⟩,⟨Z382,(R u93 Z1592 93),Z3680,Z382⟩,⟨Z748,(R u56 Z2050 56),Z4773,Z748⟩,⟨Z1119,(R u49 Z2578 49),(R Z5220 u126 126),Z1119⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z1416,Z3373,(R Z6934 u80 80)⟩,⟨Z475,(R u113 (R u65 Z1695 65) 113),Z3799,Z475⟩,⟨Z787,(R u45 Z2312 45),(R Z4897 u112 112),Z787⟩,⟨Z1167,(R u56 Z2750 56),(R (R (R Z5350 u20 20) u84 84) u126 126),Z1167⟩⟩,⟨⟨Z284,(R u29 Z1483 29),Z3489,Z7390⟩,⟨Z550,(R u108 (R u100 Z1862 100) 108),(R Z4028 u107 107),Z550⟩,⟨(R Z904 u20 20),(R u109 Z2364 109),(R (R Z4964 u76 76) u126 126),(R Z904 u20 20)⟩,⟨(R u56 Z1217 56),(R u64 (R u56 Z2848 56) 64),(R Z5441 u126 126),(R u56 Z1217 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z1249 u84 84) u120 120),(R u64 (R u56 Z2858 56) 64),(R Z5479 u126 126)⟩,⟨Z293,(R u93 Z1499 93),Z3531,Z7507⟩,⟨(R (R Z563 u76 76) u107 107),Z1924,(R Z4076 u76 76),(R (R Z563 u76 76) u107 107)⟩,⟨(R Z931 u84 84),(R u45 Z2394 45),(R (R Z5000 u76 76) u126 126),(R Z931 u84 84)⟩⟩,⟨⟨(R u1 Z41 1),Z1322,(R u109 (R u93 Z3147 93) 109),(R (R Z5638 u107 107) u112 112)⟩,⟨Z353,(R u29 Z1564 29),Z3591,Z353⟩,⟨Z693,(R u39 Z1996 39),(R Z4708 u112 112),Z693⟩,⟨(R u93 Z1077 93),(R u49 Z2524 49),(R Z5113 u126 126),(R u93 Z1077 93)⟩⟩,⟨⟨(R u65 Z116 65),Z1362,(R u64 Z3280 64),(R Z5816 u126 126)⟩,⟨(R Z405 u80 80),(R u64 Z1625 64),Z3722,(R Z405 u80 80)⟩,⟨(R Z774 u80 80),Z2155,(R (R (R Z4797 u20 20) u84 84) u126 126),(R Z774 u80 80)⟩,⟨Z1132,(R u113 Z2602 113),Z5259,Z1132⟩⟩,⟨⟨Z251,(R (R Z1439 u20 20) u60 60),Z3451,Z7064⟩,⟨Z491,(R Z1763 u106 106),Z3866,Z491⟩,⟨Z793,(R u109 Z2328 109),(R (R Z4916 u76 76) u112 112),Z793⟩,⟨Z1180,(R (R Z2786 u120 120) u126 126),(R (R Z5372 u20 20) u84 84),Z1180⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z1253 u84 84) u120 120),Z2965,(R Z5508 u126 126)⟩,⟨(R u39 Z309 39),(R u29 Z1506 29),Z3542,Z7680⟩,⟨Z573,Z1948,(R (R Z4192 u20 20) u84 84),Z573⟩,⟨(R Z957 u20 20),(R u109 Z2424 109),(R (R (R Z5040 u76 76) u106 106) u126 126),(R Z957 u20 20)⟩⟩,⟨⟨(R u65 Z66 65),Z1335,Z3237,(R Z5652 u126 126)⟩,⟨Z359,(R u29 Z1568 29),Z3614,Z359⟩,⟨(R Z719 u80 80),(R u39 Z2032 39),(R Z4740 u76 76),(R Z719 u80 80)⟩,⟨Z1095,(R u113 Z2549 113),(R Z5146 u126 126),Z1095⟩⟩,⟨⟨(R u65 Z128 65),Z1391,Z3335,(R Z6302 u80 80)⟩,⟨(R u65 Z434 65),(R Z1654 u128 128),Z3741,(R u65 Z434 65)⟩,⟨Z780,Z2204,(R Z4824 u126 126),Z780⟩,⟨Z1142,(R u113 Z2614 113),(R (R Z5301 u107 107) u126 126),Z1142⟩⟩,⟨⟨Z267,(R u124 Z1452 124),Z3456,Z7165⟩,⟨(R Z510 u106 106),(R u100 Z1847 100),Z3879,(R Z510 u106 106)⟩,⟨Z797,(R u45 Z2332 45),(R Z4926 u76 76),Z797⟩,⟨Z1193,(R u39 Z2807 39),(R (R (R (R Z5403 u20 20) u84 84) u107 107) u112 112),Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u93 Z1286 93),(R u124 Z3032 124),(R Z5540 u126 126)⟩,⟨Z331,(R u29 Z1510 29),Z3566,Z7789⟩,⟨(R Z588 u44 44),Z1968,(R (R Z4268 u20 20) u84 84),(R Z588 u44 44)⟩,⟨(R Z984 u84 84),(R u113 Z2506 113),Z5062,(R Z984 u84 84)⟩⟩,⟨⟨(R u65 Z71 65),Z1347,Z3263,(R (R Z5696 u107 107) u126 126)⟩,⟨Z372,(R u93 Z1583 93),Z3642,Z372⟩,⟨Z729,(R u39 Z2039 39),(R (R Z4752 u20 20) u84 84),Z729⟩,⟨Z1112,(R u113 Z2557 113),(R Z5192 u126 126),Z1112⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z1410,Z3353,Z6684⟩,⟨Z466,(R (R Z1658 u80 80) u128 128),Z3761,Z466⟩,⟨Z784,(R u45 Z2299 45),(R Z4871 u112 112),Z784⟩,⟨Z1154,(R u113 Z2720 113),(R (R (R Z5335 u20 20) u84 84) u112 112),Z1154⟩⟩,⟨⟨Z275,(R u29 Z1474 29),Z3464,(R Z7299 u80 80)⟩,⟨Z522,(R u108 (R u100 Z1855 100) 108),Z3885,Z522⟩,⟨(R u113 (R u65 Z872 65) 113),(R u45 Z2337 45),(R (R (R (R Z4947 u20 20) u76 76) u84 84) u112 112),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1204,(R (R Z2837 u103 103) u120 120),(R (R (R Z5417 u20 20) u84 84) u126 126),Z1204⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1304,(R u124 (R u108 Z3098 108) 124),(R Z5586 u126 126)⟩,⟨(R Z349 u103 103),(R u93 Z1531 93),Z3575,Z7844⟩,⟨(R u109 (R u93 Z660 93) 109),(R u39 Z1983 39),(R (R (R Z4306 u20 20) u84 84) u126 126),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1044 29),(R u113 Z2516 113),Z5072,(R u29 Z1044 29)⟩⟩,⟨⟨(R u1 Z100 1),Z1353,(R u64 (R u56 Z3273 56) 64),(R (R Z5745 u112 112) u126 126)⟩,⟨Z383,(R u93 Z1593 93),Z3684,Z383⟩,⟨Z750,(R (R (R Z2080 u103 103) u112 112) u120 120),(R Z4779 u112 112),Z750⟩,⟨Z1121,(R u49 Z2579 49),(R Z5242 u112 112),Z1121⟩⟩,⟨⟨(R u1 Z195 1),Z1419,Z3393,Z7011⟩,⟨Z478,(R u113 (R u65 Z1701 65) 113),Z3823,Z478⟩,⟨Z788,(R u109 Z2313 109),(R Z4903 u126 126),Z788⟩,⟨Z1172,Z2754,(R (R (R Z5358 u20 20) u84 84) u112 112),Z1172⟩⟩,⟨⟨Z287,(R u93 Z1484 93),Z3498,(R Z7423 u80 80)⟩,⟨Z555,(R u108 (R u100 Z1864 100) 108),(R Z4044 u126 126),Z555⟩,⟨(R Z906 u20 20),(R u45 Z2383 45),(R (R Z4974 u76 76) u112 112),(R Z906 u20 20)⟩,⟨(R Z1222 u20 20),(R u56 Z2850 56),(R Z5452 u126 126),(R Z1222 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1250 u84 84) u120 120),(R u56 Z2859 56),(R (R Z5497 u107 107) u126 126)⟩,⟨Z294,(R u29 Z1502 29),Z3536,Z7559⟩,⟨(R Z564 u107 107),Z1928,(R (R Z4100 u76 76) u107 107),(R Z564 u107 107)⟩,⟨(R Z932 u84 84),(R u45 Z2395 45),(R (R Z5007 u76 76) u112 112),(R Z932 u84 84)⟩⟩,⟨⟨(R u1 Z42 1),Z1323,(R u109 (R u93 Z3150 93) 109),(R (R Z5641 u107 107) u126 126)⟩,⟨Z354,(R u29 Z1565 29),Z3594,Z354⟩,⟨Z694,(R u39 Z1998 39),(R Z4732 u126 126),Z694⟩,⟨(R u93 Z1082 93),(R u49 Z2525 49),(R Z5125 u126 126),(R u93 Z1082 93)⟩⟩,⟨⟨(R u65 Z125 65),Z1368,(R u64 (R u56 Z3284 56) 64),(R (R Z5852 u106 106) u126 126)⟩,⟨Z406,Z1627,Z3733,Z406⟩,⟨Z776,Z2156,(R Z4808 u112 112),Z776⟩,⟨Z1133,(R u113 Z2605 113),(R Z5263 u112 112),Z1133⟩⟩,⟨⟨Z261,Z1440,Z3452,(R Z7074 u80 80)⟩,⟨Z502,(R Z1789 u36 36),Z3868,Z502⟩,⟨Z794,Z2329,(R (R Z4919 u76 76) u126 126),Z794⟩,⟨Z1181,Z2787,(R (R (R Z5385 u20 20) u84 84) u112 112),Z1181⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1254,(R u124 Z2987 124),(R Z5516 u112 112)⟩,⟨(R u39 Z310 39),(R u29 Z1507 29),Z3543,Z7725⟩,⟨Z576,Z1957,(R Z4248 u126 126),Z576⟩,⟨(R Z959 u20 20),(R Z2457 u44 44),(R (R (R Z5042 u76 76) u107 107) u112 112),(R Z959 u20 20)⟩⟩,⟨⟨(R u65 Z67 65),Z1341,(R Z3259 u128 128),(R Z5658 u112 112)⟩,⟨Z360,(R u93 Z1580 93),Z3615,Z360⟩,⟨(R Z720 u80 80),(R u56 (R u39 Z2033 39) 56),(R (R Z4746 u76 76) u112 112),(R Z720 u80 80)⟩,⟨Z1096,(R u113 Z2552 113),(R (R Z5176 u106 106) u126 126),Z1096⟩⟩,⟨⟨(R u65 Z129 65),Z1396,Z3339,Z6681⟩,⟨(R u65 Z440 65),(R (R Z1655 u80 80) u128 128),Z3756,(R u65 Z440 65)⟩,⟨Z781,Z2207,(R Z4833 u112 112),Z781⟩,⟨Z1145,(R (R (R Z2652 u20 20) u36 36) u60 60),(R Z5306 u112 112),Z1145⟩⟩,⟨⟨Z268,(R u29 Z1468 29),Z3458,(R Z7190 u80 80)⟩,⟨Z512,(R u108 (R u100 Z1849 100) 108),Z3881,Z512⟩,⟨(R u49 (R u1 Z840 1) 49),(R u45 Z2333 45),(R (R Z4932 u76 76) u112 112),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1195,Z2828,(R (R (R (R Z5406 u20 20) u84 84) u107 107) u126 126),Z1195⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u93 Z1287 93),(R u124 (R u108 Z3086 108) 124),(R (R Z5575 u107 107) u126 126)⟩,⟨Z334,(R u93 Z1527 93),Z3569,Z7808⟩,⟨(R u45 (R u29 Z628 29) 45),Z1974,(R (R (R Z4292 u20 20) u84 84) u107 107),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z985 u84 84),(R u113 Z2507 113),(R Z5067 u107 107),(R Z985 u84 84)⟩⟩,⟨⟨(R u1 Z89 1),Z1348,(R u64 (R u56 Z3266 56) 64),(R Z5720 u112 112)⟩,⟨Z377,(R u93 Z1590 93),Z3672,Z377⟩,⟨Z746,(R u56 (R u39 Z2040 39) 56),(R Z4763 u112 112),Z746⟩,⟨Z1117,(R u113 Z2558 113),(R (R (R Z5203 u20 20) u84 84) u112 112),Z1117⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z1411,Z3355,Z6859⟩,⟨Z471,(R u49 (R u1 Z1669 1) 49),Z3763,Z471⟩,⟨Z785,(R u45 Z2306 45),(R (R Z4884 u106 106) u112 112),Z785⟩,⟨Z1160,(R u56 Z2748 56),(R (R (R Z5338 u20 20) u84 84) u126 126),Z1160⟩⟩,⟨⟨Z281,(R u29 Z1476 29),Z3465,(R Z7302 u80 80)⟩,⟨Z528,(R u108 (R u100 Z1858 100) 108),(R Z3976 u76 76),Z528⟩,⟨(R u113 (R u65 Z875 65) 113),(R u45 Z2338 45),(R (R (R (R Z4950 u20 20) u76 76) u84 84) u126 126),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u56 Z1205 56),(R (R Z2838 u103 103) u120 120),(R Z5429 u126 126),(R u56 Z1205 56)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1307,(R (R u124 Z3100 124) u128 128),(R Z5593 u112 112)⟩,⟨(R Z350 u103 103),(R u93 Z1532 93),Z3581,Z7846⟩,⟨(R u109 (R u93 Z663 93) 109),(R u39 Z1984 39),(R Z4492 u107 107),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1056 29),(R u113 Z2518 113),(R (R (R Z5083 u20 20) u84 84) u112 112),(R u29 Z1056 29)⟩⟩,⟨⟨(R u1 Z102 1),Z1355,(R u64 Z3274 64),(R Z5746 u112 112)⟩,⟨Z389,(R u93 Z1594 93),Z3688,Z389⟩,⟨Z767,(R u45 Z2084 45),(R Z4782 u126 126),Z767⟩,⟨Z1122,(R u49 Z2587 49),(R Z5245 u126 126),Z1122⟩⟩,⟨⟨(R u65 Z221 65),Z1425,Z3395,Z7029⟩,⟨Z480,(R u113 (R u65 Z1705 65) 113),Z3830,Z480⟩,⟨Z789,(R u109 Z2316 109),(R Z4904 u76 76),Z789⟩,⟨Z1175,Z2779,(R (R (R Z5361 u20 20) u84 84) u126 126),Z1175⟩⟩,⟨⟨Z288,(R u93 Z1485 93),Z3505,(R Z7429 u80 80)⟩,⟨(R (R Z560 u76 76) u107 107),(R u45 (R u39 Z1873 39) 45),(R Z4052 u76 76),(R (R Z560 u76 76) u107 107)⟩,⟨(R Z907 u20 20),(R u45 (R u39 Z2384 39) 45),(R (R Z4977 u76 76) u126 126),(R Z907 u20 20)⟩,⟨Z1229,(R u64 (R u56 Z2854 56) 64),(R Z5459 u112 112),Z1229⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12250 ok12250)
