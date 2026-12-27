import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s36348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375385) (lf 57349) (lf 57349)) (node (lf 1279072873654419468) (lf 16107724912) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 12953526453) (lf 7822320306140008218676) (lf 12953526453) (lf 12953526453)) (node (lf 141302345474257) (lf 114361021104176) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 9739988966106397196292) (lf 3457353) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879637129) (lf 131951059927056) (lf 11879637129) (lf 11879637129)) (node (lf 141300197728433) (lf 130851011411976) (lf 141300197728433) (lf 141300197728433)) (lf 15638257863)) (node (node (lf 10671497359) (lf 1335363) (lf 10671497359) (lf 10671497359)) (node (lf 91277957943850287122137102) (lf 94568469331996) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1044949476249731208) (lf 101165002326036) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 62129722695761)) (node (node (lf 117108257235077) (lf 819749701120606252) (lf 117108257235077) (lf 117108257235077)) (node (lf 64325255864357) (lf 8265105202209998159902) (lf 64325255864357) (lf 64325255864357)) (node (lf 12544308438262509764628) (lf 130855037943876) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 16577781975))) (node (node (node (lf 1335443) (lf 3178789) (lf 1335443) (lf 1335443)) (node (lf 104464276177038) (lf 8264843985735028801552) (lf 104464276177038) (lf 104464276177038)) (node (lf 1548467) (lf 105565330604086) (lf 1548467) (lf 1548467)) (node (lf 942147) (lf 114361557975096) (lf 942147) (lf 942147))) (node (node (lf 13490135177) (lf 3391835) (lf 13490135177) (lf 13490135177)) (node (lf 1044936280432230536) (lf 7822194189957278826520) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 46734143692805) (lf 81373255860236) (lf 46734143692805) (lf 46734143692805)) (lf 132506789404873)) (node (node (lf 44533509398543) (lf 878297595049787416) (lf 44533509398543) (lf 44533509398543)) (node (lf 62125695688749) (lf 7896026204447548293148) (lf 62125695688749) (lf 62125695688749)) (node (lf 14966988999) (lf 114359276273686) (lf 14966988999) (lf 14966988999)) (lf 141303419363505)) (node (node (lf 47830433718279) (lf 11677319203) (lf 47830433718279) (lf 47830433718279)) (node (lf 9002857884217955877012) (lf 8855247897879028072492) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038389123694614) (lf 1933420) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 140753999134904))) (node (node (node (lf 13221568645) (lf 3408175) (lf 13221568645) (lf 13221568645)) (node (lf 55528894341157) (lf 8264916043329066860560) (lf 55528894341157) (lf 55528894341157)) (node (lf 12685058221) (lf 116561118134336) (lf 12685058221) (lf 12685058221)) (node (lf 1876069) (lf 129755660517446) (lf 1876069) (lf 1876069))) (node (node (lf 86321394720907) (lf 3178857) (lf 86321394720907) (lf 86321394720907)) (node (lf 26941055131661) (lf 7084369463003828371480) (lf 26941055131661) (lf 26941055131661)) (node (lf 12027736542807803314182) (lf 91268994875406) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1639371844329750628)) (node (node (lf 936845489248256140) (lf 774708756574732316) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 132504104607919) (lf 117658213859356) (lf 132504104607919) (lf 132504104607919)) (node (lf 1513271052884049936) (lf 107763280150566) (lf 1513271052884049936) (lf 1513271052884049936)) (lf 9445818464106941382832)) (node (node (lf 118208171532435) (lf 954863182198366262) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104730988573316399126) (lf 8265105209906579554348) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1810643) (lf 96768029491236) (lf 1810643) (lf 1810643)) (lf 17248952545))) (node (node (node (lf 4765048839) (lf 3522875) (lf 4765048839) (lf 4765048839)) (node (lf 10846928735012479320070) (lf 7084369458605781860368) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12953575599) (lf 123159664394326) (lf 12953575599) (lf 12953575599)) (lf 16443547845)) (node (node (lf 6346382602072256233604) (lf 3195253) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 6936768500368374268044) (lf 6420178592157042720796) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729796874309) (lf 101164599672846) (lf 57729796874309) (lf 57729796874309)) (lf 13503521126143666995246)) (node (node (lf 29139004465157) (lf 819744752982736926) (lf 29139004465157) (lf 29139004465157)) (node (lf 7717953587) (lf 6715425577628246376478) (lf 7717953587) (lf 7717953587)) (node (lf 132506252353681) (lf 134152230699056) (lf 132506252353681) (lf 132506252353681)) (lf 16443662549)) (node (node (lf 31337759285257) (lf 1008922877850550356) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953542169) (lf 109962840309806) (lf 35737953542169) (lf 35737953542169)) (node (lf 778327) (lf 134151559610406) (lf 778327) (lf 778327)) (lf 3514795)))) (node (node (node (node (lf 1106053) (lf 3375389) (lf 1106053) (lf 1106053)) (node (lf 103914386137229) (lf 6641512492847125954576) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953526425) (lf 7896161325630509187124) (lf 12953526425) (lf 12953526425)) (node (lf 1153045214564942032) (lf 9445669811227397324848) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 9731907719) (lf 3178833) (lf 9731907719) (lf 9731907719)) (node (lf 12416589989) (lf 7084252369413516525592) (lf 12416589989) (lf 12416589989)) (node (lf 1153027620231151792) (lf 7305703361494888349704) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 16040911015)) (node (node (lf 11745222795) (lf 783715955024183312) (lf 11745222795) (lf 11745222795)) (node (lf 96218744414351) (lf 8264925057125391384604) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027366541) (lf 101165136543766) (lf 14027366541) (lf 14027366541)) (lf 70926084153425)) (node (node (lf 117110136348821) (lf 1008900885470511148) (lf 117110136348821) (lf 117110136348821)) (node (lf 93091568025198314593337380) (lf 123155906297886) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269653364932) (lf 127556637229126) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 17249001717))) (node (node (node (lf 872488965) (lf 3309861) (lf 872488965) (lf 872488965)) (node (lf 999903581552427150) (lf 6420178585559972954128) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1466539) (lf 8855392018564662329398) (lf 1466539) (lf 1466539)) (node (lf 1876163) (lf 140749837434936) (lf 1876163) (lf 1876163))) (node (node (lf 9597722763) (lf 3318163) (lf 9597722763) (lf 9597722763)) (node (lf 3020251147) (lf 6715398552731947221016) (lf 3020251147) (lf 3020251147)) (node (lf 14295834821) (lf 101164465455116) (lf 14295834821) (lf 14295834821)) (lf 1908965)) (node (node (lf 44533509398537) (lf 878307490654584856) (lf 44533509398537) (lf 44533509398537)) (node (lf 35737416605713) (lf 7822284264148849655836) (lf 35737416605713) (lf 35737416605713)) (node (lf 14966907023) (lf 101166076067876) (lf 14966907023) (lf 14966907023)) (lf 132507057856689)) (node (node (lf 47832447049751) (lf 819754099167117364) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772796951) (lf 8264961094718503436332) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804653068487) (lf 2097280) (lf 135804653068487) (lf 135804653068487)) (lf 8658018415))) (node (node (node (lf 11074183301) (lf 3391797) (lf 11074183301) (lf 11074183301)) (node (lf 10773348927598900822020) (lf 7084333429808762830864) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1564735) (lf 123158187999296) (lf 1564735) (lf 1564735)) (node (lf 7047258149) (lf 8781695128555888640080) (lf 7047258149) (lf 7047258149))) (node (node (lf 10537246859) (lf 3309929) (lf 10537246859) (lf 10537246859)) (node (lf 59926672416781) (lf 8855301930079440338968) (lf 59926672416781) (lf 59926672416781)) (node (lf 13490512007) (lf 108861181181966) (lf 13490512007) (lf 13490512007)) (lf 132507057873069)) (node (node (lf 10134659219) (lf 954852741669879836) (lf 10134659219) (lf 10134659219)) (node (lf 16174686381) (lf 6420241643651337650206) (lf 16174686381) (lf 16174686381)) (node (lf 1712273) (lf 129753513033766) (lf 1712273) (lf 1712273)) (lf 16443662547)) (node (node (lf 118209782210711) (lf 13087719478) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802505322663) (lf 131952938975276) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510321749) (lf 129753378816036) (lf 6510321749) (lf 6510321749)) (lf 141303352131776))) (node (node (node (lf 13355786375) (lf 3440961) (lf 13355786375) (lf 13355786375)) (node (lf 12282355879) (lf 100065222246416) (lf 12282355879) (lf 12282355879)) (node (lf 12819226783) (lf 78074452492296) (lf 12819226783) (lf 12819226783)) (lf 1892455)) (node (node (lf 17043571204103) (lf 3252619) (lf 17043571204103) (lf 17043571204103)) (node (lf 8707709974640019669132) (lf 7822131141761518780444) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12101424440460528091144) (lf 140747018862606) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 132507192058031)) (node (node (lf 83418980732527781374738436) (lf 1008895937332641822) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12282405043) (lf 8855247890182446678046) (lf 12282405043) (lf 12282405043)) (node (lf 16309199059) (lf 108863999754296) (lf 16309199059) (lf 16309199059)) (lf 16443547829)) (node (node (lf 1261038683667218440) (lf 14228676692) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 106115288719541) (lf 8265105211006091182126) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101321375) (lf 8560118009296671146032) (lf 15101321375) (lf 15101321375)) (lf 3293449)))) (node (node (node (node (lf 1597573) (lf 3490077) (lf 1597573) (lf 1597573)) (node (lf 120958896808076) (lf 83572547584016) (lf 120958896808076) (lf 120958896808076)) (node (lf 516157) (lf 8855401024664405458996) (lf 516157) (lf 516157)) (node (lf 876645) (lf 140749300564016) (lf 876645) (lf 876645))) (node (node (lf 84122371432581) (lf 3424597) (lf 84122371432581) (lf 84122371432581)) (node (lf 12416589961) (lf 6715326495137909162008) (lf 12416589961) (lf 12416589961)) (node (lf 565315) (lf 9445561702846107680776) (lf 565315) (lf 565315)) (lf 1908841)) (node (node (lf 11745353871) (lf 9663963152) (lf 11745353871) (lf 11745353871)) (node (lf 8781505959783715651750) (lf 7379508363183486566428) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15906611397) (lf 130851950936086) (lf 15906611397) (lf 15906611397)) (lf 111225898279995991730552880)) (node (node (lf 7822230220957885309074) (lf 11544059948) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 134702322573461) (lf 7895990184446622285868) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002017000365523092) (lf 140750776959046) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17249001657))) (node (node (node (lf 2483134469) (lf 3309863) (lf 2483134469) (lf 2483134469)) (node (lf 352291) (lf 7379409277394614468624) (lf 352291) (lf 352291)) (node (lf 4362575917) (lf 8855446061760190873654) (lf 4362575917) (lf 4362575917)) (node (lf 1892547) (lf 9445669822222513602628) (lf 1892547) (lf 1892547))) (node (node (lf 1155085) (lf 3473761) (lf 1155085) (lf 1155085)) (node (lf 11745468587) (lf 8264925054926368129048) (lf 11745468587) (lf 11745468587)) (node (lf 15369674949) (lf 127552744914956) (lf 15369674949) (lf 15369674949)) (lf 1908937)) (node (node (lf 10035389090457605734408) (lf 1008889885857701912) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 11879702701) (lf 105563585773596) (lf 11879702701) (lf 11879702701)) (node (lf 130855843971214) (lf 1343524) (lf 130855843971214) (lf 130855843971214)) (lf 141303419314385)) (node (node (lf 118207768879251) (lf 1008905283517022260) (lf 118207768879251) (lf 118207768879251)) (node (lf 65424767508503) (lf 8855301941074556616748) (lf 65424767508503) (lf 65424767508503)) (node (lf 999917328870719638) (lf 140753058660456) (lf 999917328870719638) (lf 999917328870719638)) (lf 1720445434319323198))) (node (node (node (lf 1006706695) (lf 3506487) (lf 1006706695) (lf 1006706695)) (node (lf 12148056197) (lf 8855220860888101011472) (lf 12148056197) (lf 12148056197)) (node (lf 532543) (lf 117661166649416) (lf 532543) (lf 532543)) (node (lf 7852564517) (lf 134156257230956) (lf 7852564517) (lf 7852564517))) (node (node (lf 9731940485) (lf 3162479) (lf 9731940485) (lf 9731940485)) (node (lf 90673421184014633310388236) (lf 8855392002071987912728) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8486466154191170060422) (lf 129751902421006) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16175177901)) (node (node (lf 14161207443) (lf 1080953531236483100) (lf 14161207443) (lf 14161207443)) (node (lf 12953460881) (lf 7822194193255813709854) (lf 12953460881) (lf 12953460881)) (node (lf 16175079633) (lf 101166881374256) (lf 16175079633) (lf 16175079633)) (lf 1108019665060905138)) (node (node (lf 7896026205551489900690) (lf 12885426211) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9076653869361651925142) (lf 8264961095818015064110) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101304989) (lf 140748495257636) (lf 15101304989) (lf 15101304989)) (lf 3219847))) (node (node (node (lf 11208417415) (lf 3547567) (lf 11208417415) (lf 11208417415)) (node (lf 15503646887) (lf 105562780467216) (lf 15503646887) (lf 15503646887)) (node (lf 11806208975238779568176) (lf 96766150443016) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 7047274535)) (node (node (lf 9961448974183116652550) (lf 3416479) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 61026184060967) (lf 86871887822876) (lf 61026184060967) (lf 61026184060967)) (node (lf 128106595147913) (lf 101165002326036) (lf 128106595147913) (lf 128106595147913)) (lf 1080995317913796782)) (node (node (lf 117108257235091) (lf 10940039198) (lf 117108257235091) (lf 117108257235091)) (node (lf 16308953267) (lf 100066161770526) (lf 16308953267) (lf 16308953267)) (node (lf 16309182611) (lf 129754720993336) (lf 16309182611) (lf 16309182611)) (lf 7986896983)) (node (node (lf 828746454143238280) (lf 14362001475) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953526455) (lf 123156980039726) (lf 12953526455) (lf 12953526455)) (node (lf 1843297) (lf 9076626843361478115376) (lf 1843297) (lf 1843297)) (lf 3244303)))) (node (node (node (node (lf 1597575) (lf 3440927) (lf 1597575) (lf 1597575)) (node (lf 1288081172555022350) (lf 6641530507245635469328) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 516139) (lf 131953475846196) (lf 516139) (lf 516139)) (node (lf 942183) (lf 9445804919216218685488) (lf 942183) (lf 942183))) (node (node (lf 13490004101) (lf 3424599) (lf 13490004101) (lf 13490004101)) (node (lf 828759099600830600) (lf 6420241640352802766872) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1614019) (lf 127552476479496) (lf 1614019) (lf 1614019)) (lf 1621353597059760200)) (node (node (lf 26939175854093) (lf 734172511369134104) (lf 26939175854093) (lf 26939175854093)) (node (lf 8781505959233624260750) (lf 8855247889082935050268) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 120960239304844) (lf 96767089967126) (lf 120960239304844) (lf 120960239304844)) (lf 141303419363561)) (node (node (lf 1237015) (lf 819750800632234030) (lf 1237015) (lf 1237015)) (node (lf 6936804533563976614036) (lf 6715425585324827770924) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426780905495) (lf 130855843250256) (lf 65426780905495) (lf 65426780905495)) (lf 16443580601))) (node (node (node (lf 4630814725) (lf 3391789) (lf 4630814725) (lf 4630814725)) (node (lf 1400995) (lf 6641602564839673528336) (lf 1400995) (lf 1400995)) (node (lf 4094009373) (lf 8855337980866691924032) (lf 4094009373) (lf 4094009373)) (node (lf 1925283) (lf 134153572876356) (lf 1925283) (lf 1925283))) (node (node (lf 24740957921293) (lf 3162467) (lf 24740957921293) (lf 24740957921293)) (node (lf 15772016811) (lf 7896017195049270280216) (lf 15772016811) (lf 15772016811)) (node (lf 1630279) (lf 9445561705045130936332) (lf 1630279) (lf 1630279)) (lf 15906726059)) (node (node (lf 114910844559497) (lf 10201096216) (lf 114910844559497) (lf 114910844559497)) (node (lf 12953460911) (lf 7896161312436369653788) (lf 12953460911) (lf 12953460911)) (node (lf 62128917192777) (lf 134151425392676) (lf 62128917192777) (lf 62128917192777)) (lf 9445818464107210014928)) (node (node (lf 100615582834823) (lf 13087703092) (lf 100615582834823) (lf 100615582834823)) (node (lf 65424633159703) (lf 109962706092076) (lf 65424633159703) (lf 65424633159703)) (node (lf 778333) (lf 140753327095916) (lf 778333) (lf 778333)) (lf 8657969249))) (node (node (node (lf 1543626759) (lf 3359035) (lf 1543626759) (lf 1543626759)) (node (lf 125905692565637) (lf 7379508356586416799760) (lf 125905692565637) (lf 125905692565637)) (node (lf 4228243487) (lf 117661971955796) (lf 4228243487) (lf 4228243487)) (node (lf 15638241445) (lf 8781713156148537688168) (lf 15638241445) (lf 15638241445))) (node (node (lf 95118293049477) (lf 3342703) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739125925) (lf 8855446045267516456984) (lf 130303739125925) (lf 130303739125925)) (node (lf 40136939708425) (lf 140747018862606) (lf 40136939708425) (lf 40136939708425)) (lf 7584211051)) (node (node (lf 46731190509587) (lf 13087506460) (lf 46731190509587) (lf 46731190509587)) (node (lf 8855301943827497320592) (lf 7822203200455068467230) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14027399313) (lf 1441840) (lf 14027399313) (lf 14027399313)) (lf 1675403390463279188)) (node (node (lf 1253401) (lf 963880282359513160) (lf 1253401) (lf 1253401)) (node (lf 1515577) (lf 7896071250339426730030) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 101166210285606) (lf 1826911) (lf 1826911)) (lf 3293443))) (node (node (node (lf 1122313) (lf 3162439) (lf 1122313) (lf 1122313)) (node (lf 11879637157) (lf 116557896908816) (lf 11879637157) (lf 11879637157)) (node (lf 11806492703664705568816) (lf 114358336749576) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 7986798631)) (node (node (lf 87420906365063) (lf 3441023) (lf 87420906365063) (lf 87420906365063)) (node (lf 91276186993368266130636814) (lf 7084324429206577840156) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 936859236700815496) (lf 127553281785876) (lf 936859236700815496) (lf 936859236700815496)) (lf 62129856946225)) (node (node (lf 86321931657349) (lf 783720904101576748) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339638579221) (lf 8855337962174994251806) (lf 31339638579221) (lf 31339638579221)) (node (lf 12544308438262509879364) (lf 108864805060676) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 7986667575)) (node (node (lf 101165338640520) (lf 15033172035) (lf 101165338640520) (lf 101165338640520)) (node (lf 1515703) (lf 7896071253637961613364) (lf 1515703) (lf 1515703)) (node (lf 1585337444088922204) (lf 8560172052492199690288) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3490065))))) (node (node (node (node (node (lf 286727) (lf 3424537) (lf 286727) (lf 286727)) (node (lf 1279072875734867988) (lf 5756068777307456864272) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 12416622745) (lf 7896107282434980642868) (lf 12416622745) (lf 12416622745)) (node (lf 1153045214564942032) (lf 8560226095687728234544) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 9740205138888510980100) (lf 3244363) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15637815463) (lf 5829873772398985314328) (lf 15637815463) (lf 15637815463)) (node (lf 869299194305118384) (lf 134149546344456) (lf 869299194305118384) (lf 869299194305118384)) (lf 15638257831)) (node (node (lf 11745239183) (lf 734170311808974864) (lf 11745239183) (lf 11745239183)) (node (lf 97318524510375) (lf 7084333436405832597532) (lf 97318524510375) (lf 97318524510375)) (node (lf 1486246156182241290) (lf 134150351650836) (lf 1486246156182241290) (lf 1486246156182241290)) (lf 62129722695729)) (node (node (lf 117110136316053) (lf 864785690750451747) (lf 117110136316053) (lf 117110136316053)) (node (lf 64325255864341) (lf 8855401012569777553438) (lf 64325255864341) (lf 64325255864341)) (node (lf 117112149942421) (lf 140750642741316) (lf 117112149942421) (lf 117112149942421)) (lf 16577781943))) (node (node (node (lf 1597587) (lf 3195173) (lf 1597587) (lf 1597587)) (node (lf 122056462221454) (lf 8855139796094808195088) (lf 122056462221454) (lf 122056462221454)) (node (lf 1548459) (lf 7822320307239519846454) (lf 1548459) (lf 1548459)) (node (lf 106994141370981130044981282) (lf 129754720993336) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7379382255801213173892) (lf 3440987) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1044936280432214152) (lf 8264916047727113371672) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 11953940559313576148996) (lf 90169349013516) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1908967)) (node (node (lf 26939175837705) (lf 810737553325326360) (lf 26939175837705) (lf 26939175837705)) (node (lf 35737416622097) (lf 8264961085922410414108) (lf 35737416622097) (lf 35737416622097)) (node (lf 16040730823) (lf 134150485868566) (lf 16040730823) (lf 16040730823)) (lf 132507191877809)) (node (node (lf 47832447000599) (lf 11678277678) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857885867424645268) (lf 98967589650476) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116164807) (lf 1949806) (lf 135804116164807) (lf 135804116164807)) (lf 135256306679992))) (node (node (node (lf 10000375941) (lf 3457327) (lf 10000375941) (lf 10000375941)) (node (lf 55528357404677) (lf 8855211853688846254096) (lf 55528357404677) (lf 55528357404677)) (node (lf 12685058205) (lf 8855401031261475225664) (lf 12685058205) (lf 12685058205)) (node (lf 7315726437) (lf 127557308317776) (lf 7315726437) (lf 7315726437))) (node (node (lf 95117487743115) (lf 3211625) (lf 95117487743115) (lf 95117487743115)) (node (lf 24741897609229) (lf 8264961083723387158552) (lf 24741897609229) (lf 24741897609229)) (node (lf 98531217821732469624815622) (lf 96766553096206) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 13429734148749317144620)) (node (node (lf 936845489248256136) (lf 783715955829489692) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 132503030849681) (lf 8855446047466539712540) (lf 132503030849681) (lf 132503030849681)) (node (lf 1712329) (lf 108862791794726) (lf 1712329) (lf 1712329)) (lf 9445818463007429755056)) (node (node (lf 118209782145171) (lf 1008906383028650038) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107859607) (lf 117659287601196) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827027) (lf 101166076067876) (lf 1827027) (lf 1827027)) (lf 17248952513))) (node (node (node (lf 9597689991) (lf 3350935) (lf 9597689991) (lf 9597689991)) (node (lf 10847144912193109418018) (lf 7822239221555506102288) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12953575583) (lf 131955757547606) (lf 12953575583) (lf 12953575583)) (lf 16443547813)) (node (node (lf 1171471) (lf 3228021) (lf 1171471) (lf 1171471)) (node (lf 8707709976289488486564) (lf 6641539521041959993372) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535120437257) (lf 9445561706144642564110) (lf 44535120437257) (lf 44535120437257)) (lf 16175194347)) (node (node (lf 46731190509573) (lf 864780749256523806) (lf 46731190509573) (lf 46731190509573)) (node (lf 3691405331) (lf 7379508364282998194206) (lf 3691405331) (lf 3691405331)) (node (lf 1728595) (lf 135251742343216) (lf 1728595) (lf 1728595)) (lf 16443662517)) (node (node (lf 10330428896601853558792) (lf 1080980471888609364) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1405154423445291032) (lf 8265096203806836424750) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 6376054815) (lf 135251071254566) (lf 6376054815) (lf 6376054815)) (lf 3547567)))) (node (node (node (node (lf 1138821) (lf 3391773) (lf 1138821) (lf 1138821)) (node (lf 103364630315148) (lf 7084234350616960499728) (lf 103364630315148) (lf 103364630315148)) (node (lf 1581241) (lf 8265096207105371308084) (lf 1581241) (lf 1581241)) (node (lf 140752589668560) (lf 127555160834096) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 10268778631) (lf 3244369) (lf 10268778631) (lf 10268778631)) (node (lf 11879620745) (lf 7379400274593406222360) (lf 11879620745) (lf 11879620745)) (node (lf 1153027620231119024) (lf 96766150443016) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 16577781959)) (node (node (lf 96217938911367) (lf 810737552788455440) (lf 96217938911367) (lf 96217938911367)) (node (lf 105015105872015) (lf 8855220867485170778140) (lf 105015105872015) (lf 105015105872015)) (node (lf 15906611409) (lf 108861718052886) (lf 15906611409) (lf 15906611409)) (lf 62129454063665)) (node (node (lf 117110136283269) (lf 1080958479508570156) (lf 117110136283269) (lf 117110136283269)) (node (lf 93091568025198314593337364) (lf 131951999451166) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 990909030104334484) (lf 129755660517446) (lf 990909030104334484) (lf 990909030104334484)) (lf 16577896681))) (node (node (node (lf 2483101701) (lf 3162407) (lf 2483101701) (lf 2483101701)) (node (lf 1335331) (lf 6641539514444890226704) (lf 1335331) (lf 1335331)) (node (lf 104466222563498) (lf 116560447045686) (lf 104466222563498) (lf 104466222563498)) (node (lf 1876131) (lf 9445777902016500924472) (lf 1876131) (lf 1876131))) (node (node (lf 11476770955) (lf 3375457) (lf 11476770955) (lf 11476770955)) (node (lf 7181017131) (lf 7084333434206809341976) (lf 7181017131) (lf 7181017131)) (node (lf 15369576645) (lf 108861046964236) (lf 15369576645) (lf 15369576645)) (lf 16175145161)) (node (node (lf 10035244958226898321416) (lf 900809545872900120) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 62126769446957) (lf 7896071240443822080028) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040648847) (lf 107763145932836) (lf 16040648847) (lf 16040648847)) (lf 141303419347153)) (node (node (lf 84023517546408279848181766) (lf 864790095440904244) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 65424767508531) (lf 100067101294636) (lf 65424767508531) (lf 65424767508531)) (node (lf 135804653068439) (lf 129757942218856) (lf 135804653068439) (lf 135804653068439)) (lf 8657952863))) (node (node (node (lf 13221666949) (lf 3424565) (lf 13221666949) (lf 13221666949)) (node (lf 12148121765) (lf 7379481334988652527632) (lf 12148121765) (lf 12148121765)) (node (lf 4362592311) (lf 131954281152576) (lf 4362592311) (lf 4362592311)) (node (lf 7852630117) (lf 9445777915210640457808) (lf 7852630117) (lf 7852630117))) (node (node (lf 11610988683) (lf 3342697) (lf 11610988683) (lf 11610988683)) (node (lf 59926403915789) (lf 105563317338136) (lf 59926403915789) (lf 59926403915789)) (node (lf 15503909063) (lf 114358739402766) (lf 15503909063) (lf 15503909063)) (lf 15906726061)) (node (node (lf 12013707411) (lf 954870333855924252) (lf 12013707411) (lf 12013707411)) (node (lf 106114751766673) (lf 6641602572536254922782) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101206729) (lf 130853024677926) (lf 15101206729) (lf 15101206729)) (lf 16577880275)) (node (node (lf 118209782145159) (lf 1008911876090257472) (lf 118209782145159) (lf 118209782145159)) (node (lf 135801968320663) (lf 8264952088618760306734) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321693) (lf 130852890460196) (lf 6510321693) (lf 6510321693)) (lf 3162371))) (node (node (node (lf 10134610055) (lf 3473729) (lf 10134610055) (lf 10134610055)) (node (lf 11745419399) (lf 7822284257551779889168) (lf 11745419399) (lf 11745419399)) (node (lf 864796144030826654) (lf 81372987424776) (lf 864796144030826654) (lf 864796144030826654)) (lf 7449944167)) (node (node (lf 25839664226311) (lf 3449251) (lf 25839664226311) (lf 25839664226311)) (node (lf 8707709976289488437388) (lf 7895918118056491204636) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912455614661) (lf 90169885884436) (lf 114912455614661) (lf 114912455614661)) (lf 16175194287)) (node (node (lf 83418980840614172431630340) (lf 1008913529518686238) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12148170899) (lf 98966650126366) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 114361557975096) (lf 14295916691) (lf 14295916691)) (lf 16443416757)) (node (node (lf 1261038683667202056) (lf 1080981571400237142) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 12416639157) (lf 8855401021365870575662) (lf 12416639157) (lf 12416639157)) (node (lf 1827031) (lf 8707691961886615994416) (lf 1827031) (lf 1827031)) (lf 3326217)))) (node (node (node (node (lf 1138823) (lf 3522845) (lf 1138823) (lf 1138823)) (node (lf 990895282651824268) (lf 5829873768000938803216) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 499763) (lf 117659824472116) (lf 499763) (lf 499763)) (node (lf 942181) (lf 8707908134668730171440) (lf 942181) (lf 942181))) (node (node (lf 9731907717) (lf 3539285) (lf 9731907717) (lf 9731907717)) (node (lf 15637881009) (lf 7895918115857467949080) (lf 15637881009) (lf 15637881009)) (node (lf 581699) (lf 107761266884616) (lf 581699) (lf 581699)) (lf 13282160193960349040712)) (node (node (lf 6420178585566483398790) (lf 10939924496) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781442908838841073806) (lf 7822230220953321111580) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15906414733) (lf 140747555733526) (lf 15906414733) (lf 15906414733)) (lf 132507192107241)) (node (node (lf 7822230218758660702340) (lf 11543273516) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103915996881045) (lf 8264925065921484406828) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098999269653250196) (lf 1704016) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 16577798329))) (node (node (node (lf 4630618117) (lf 3326247) (lf 4630618117) (lf 4630618117)) (node (lf 417827) (lf 7822131135164449013776) (lf 417827) (lf 417827)) (node (lf 4362575901) (lf 123157516910646) (lf 4362575901) (lf 4362575901)) (node (lf 1892515) (lf 127556503011396) (lf 1892515) (lf 1892515))) (node (node (lf 15944059559947) (lf 3490145) (lf 15944059559947) (lf 15944059559947)) (node (lf 11611234443) (lf 8855220865286147522584) (lf 11611234443) (lf 11611234443)) (node (lf 14295801989) (lf 129751768203276) (lf 14295801989) (lf 14295801989)) (lf 7449976939)) (node (node (lf 79724190736521) (lf 1080953530968047640) (lf 79724190736521) (lf 79724190736521)) (node (lf 106114751783085) (lf 7822320292945868685340) (lf 106114751783085) (lf 106114751783085)) (node (lf 130856783577230) (lf 127554355527716) (lf 130856783577230) (lf 130856783577230)) (lf 141303419314353)) (node (node (lf 87421443301511) (lf 1080962877555081268) (lf 87421443301511) (lf 87421443301511)) (node (lf 30239992635415) (lf 105564659515436) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568553951382) (lf 130857722298476) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1720445433782452286))) (node (node (node (lf 1543577607) (lf 3178809) (lf 1543577607) (lf 1543577607)) (node (lf 15369412773) (lf 95667175669776) (lf 15369412773) (lf 15369412773)) (node (lf 4228309039) (lf 123158724870216) (lf 4228309039) (lf 4228309039)) (node (lf 6778560549) (lf 140753327095916) (lf 6778560549) (lf 6778560549))) (node (node (lf 95118293082253) (lf 3211631) (lf 95118293082253) (lf 95118293082253)) (node (lf 90673421238059478307651596) (lf 116558433779736) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1646665) (lf 130851414065166) (lf 1646665) (lf 1646665)) (lf 15906676909)) (node (node (lf 945853788350218387) (lf 1080971123422527516) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 16174817457) (lf 8855211861385427648542) (lf 16174817457) (lf 16174817457)) (node (lf 15101206673) (lf 107763951239216) (lf 15101206673) (lf 15101206673)) (lf 2007157)) (node (node (lf 7896026202252887867526) (lf 12886237248) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076626847213796245654) (lf 100067235512366) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810645) (lf 6789194543922755797030) (lf 1810645) (lf 1810645)) (lf 3227907))) (node (node (node (lf 13355901063) (lf 3178821) (lf 13355901063) (lf 13355901063)) (node (lf 100617059360903) (lf 7822320286348798918672) (lf 100617059360903) (lf 100617059360903)) (node (lf 96718788228421268288241712) (lf 101164197019656) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 7986864231)) (node (node (lf 87420906365067) (lf 3359103) (lf 87420906365067) (lf 87420906365067)) (node (lf 61026184060943) (lf 6420241642551826022428) (lf 61026184060943) (lf 61026184060943)) (node (lf 128106595131529) (lf 107762072190996) (lf 128106595131529) (lf 128106595131529)) (lf 1974385)) (node (node (lf 99516339626131) (lf 10603749406) (lf 99516339626131) (lf 99516339626131)) (node (lf 8929043885775664726162) (lf 8265006123018195828766) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8929188018558074372242) (lf 130854232637496) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 7986896951)) (node (node (lf 84122707067016) (lf 14362894422) (lf 84122707067016) (lf 84122707067016)) (node (lf 106115288719513) (lf 131953073193006) (lf 106115288719513) (lf 106115288719513)) (node (lf 70925010329681) (lf 9445561724836340236336) (lf 70925010329681) (lf 70925010329681)) (lf 3375377)))) (node (node (node (node (lf 1204363) (lf 3473695) (lf 1204363) (lf 1204363)) (node (lf 1288081174635470870) (lf 6715317483540607893520) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 417835) (lf 7822284278442500816950) (lf 417835) (lf 417835)) (node (lf 843843) (lf 107764488110136) (lf 843843) (lf 843843))) (node (node (lf 10268844169) (lf 3490135) (lf 10268844169) (lf 10268844169)) (node (lf 1044936280432230564) (lf 6641602569237720039448) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1630403) (lf 129751499767816) (lf 1630403) (lf 1630403)) (lf 1621357445551800392)) (node (node (lf 44531361898509) (lf 878287699444989976) (lf 44531361898509) (lf 44531361898509)) (node (lf 1450033) (lf 98966515908636) (lf 1450033) (lf 1450033)) (node (lf 129756332327052) (lf 9076590800270807924758) (lf 129756332327052) (lf 129756332327052)) (lf 132507192074449)) (node (node (lf 17044108140551) (lf 864786796906020910) (lf 17044108140551) (lf 17044108140551)) (node (lf 9002857885867424759972) (lf 7084360466799689891884) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104422856248672326) (lf 134154378182736) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 17248886969))) (node (node (node (lf 9463472261) (lf 3457325) (lf 9463472261) (lf 9463472261)) (node (lf 1466531) (lf 6715389541134645952528) (lf 1466531) (lf 1466531)) (node (lf 12953559221) (lf 109964048269376) (lf 12953559221) (lf 12953559221)) (node (lf 1990851) (lf 140750642741316) (lf 1990851) (lf 1990851))) (node (node (lf 24740957888517) (lf 3195235) (lf 24740957888517) (lf 24740957888517)) (node (lf 8633859947400709554314) (lf 8264952076524132401176) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 56630687899719) (lf 129751768203276) (lf 56630687899719) (lf 56630687899719)) (lf 16040943787)) (node (node (lf 792713258540826760) (lf 13087473688) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11879702673) (lf 8855392004271011168284) (lf 11879702673) (lf 11879702673)) (node (lf 53331750363153) (lf 140748495257636) (lf 53331750363153) (lf 53331750363153)) (lf 9445818464107210014896)) (node (node (lf 118207768879239) (lf 864791194952532022) (lf 118207768879239) (lf 118207768879239)) (node (lf 93694038668630720082395158) (lf 8265096202707324796972) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 761939) (lf 140753461313646) (lf 761939) (lf 761939)) (lf 8657969217))) (node (node (node (lf 2617368583) (lf 3391803) (lf 2617368583) (lf 2617368583)) (node (lf 125906229436549) (lf 7822230214356251344912) (lf 125906229436549) (lf 125906229436549)) (node (lf 516143) (lf 8855446078252865290324) (lf 516143) (lf 516143)) (lf 16443613413)) (node (node (lf 10537246853) (lf 3375473) (lf 10537246853) (lf 10537246853)) (node (lf 130304007577741) (lf 123155503644696) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729796874311) (lf 90169483231246) (lf 57729796874311) (lf 57729796874311)) (lf 7584210991)) (node (node (lf 29139004497941) (lf 774708756708950046) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466419) (lf 8264925058224903012382) (lf 1466419) (lf 1466419)) (node (lf 16175079633) (lf 127555160834096) (lf 16175079633) (lf 16175079633)) (lf 1675403390463279156)) (node (node (lf 13745439023113) (lf 13423108168) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953558581) (lf 8265006131814288850990) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510338135) (lf 9445561719338782097446) (lf 6510338135) (lf 6510338135)) (lf 3326211))) (node (node (node (lf 13745036271623) (lf 3260743) (lf 13745036271623) (lf 13745036271623)) (node (lf 11208532105) (lf 117657408552976) (lf 11208532105) (lf 11208532105)) (node (lf 11806492703664571351088) (lf 1114120) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 6912794663)) (node (node (lf 96216999387271) (lf 3473791) (lf 96216999387271) (lf 96216999387271)) (node (lf 91277957943850287122169894) (lf 7822194192156302082076) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8560226109437932765320) (lf 134150351650836) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 62129856913489)) (node (node (lf 99516339658901) (lf 810742494416699427) (lf 99516339658901) (lf 99516339658901)) (node (lf 64325255864371) (lf 109961766567966) (lf 64325255864371) (lf 64325255864371)) (node (lf 12544200348022960848916) (lf 114362363281476) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 13798700558169410289718)) (node (node (lf 101165338624136) (lf 15033983072) (lf 101165338624136) (lf 101165338624136)) (node (lf 12416639129) (lf 8265006135112823734324) (lf 12416639129) (lf 12416639129)) (node (lf 12987084341976450695248) (lf 108863462883376) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3522833))))) (node (node (node (node (node (lf 548871) (lf 3490073) (lf 548871) (lf 548871)) (node (lf 1279072875734867980) (lf 6346364587667236257808) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 1515701) (lf 8855337974269622157364) (lf 1515701) (lf 1515701)) (node (lf 123709958095056) (lf 8707800048277673082928) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 9740205143286557491204) (lf 3293515) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15637880999) (lf 6420169582758764707864) (lf 15637880999) (lf 15637880999)) (node (lf 9445602264933595545776) (lf 140746616209416) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 16577847527)) (node (node (lf 96217938911371) (lf 734172510832263184) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318524477583) (lf 7822203199355556839452) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832771269) (lf 91269531746326) (lf 14832771269) (lf 14832771269)) (lf 70926084186161)) (node (node (lf 99516339626117) (lf 864785697394393132) (lf 99516339626117) (lf 99516339626117)) (node (lf 64324987297813) (lf 117658348077086) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510330671253) (lf 114362497499206) (lf 121510330671253) (lf 121510330671253)) (lf 16577650871))) (node (node (node (lf 7158066364012550996100) (lf 3227941) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 122058542669974) (lf 85771570872336) (lf 122058542669974) (lf 122058542669974)) (node (lf 1564851) (lf 8855337975369133785142) (lf 1564851) (lf 1564851)) (node (lf 1892581) (lf 130854232637496) (lf 1892581) (lf 1892581))) (node (node (lf 1006739467) (lf 3490139) (lf 1006739467) (lf 1006739467)) (node (lf 1400875) (lf 8855211858086892765208) (lf 1400875) (lf 1400875)) (node (lf 97926681115941660810297348) (lf 91268860657676) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16175145189)) (node (node (lf 44531361882121) (lf 819744752580083736) (lf 44531361882121) (lf 44531361882121)) (node (lf 62126769446959) (lf 100066027552796) (lf 62126769446959) (lf 62126769446959)) (node (lf 14027382927) (lf 91270471270436) (lf 14027382927) (lf 14027382927)) (lf 141303419347177)) (node (node (lf 30238650327059) (lf 11677491246) (lf 30238650327059) (lf 30238650327059)) (node (lf 1499191) (lf 7822239236948668891180) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 1998964) (lf 118211661586583) (lf 118211661586583)) (lf 140753999036600))) (node (node (node (lf 11074117765) (lf 3506479) (lf 11074117765) (lf 11074117765)) (node (lf 10773348927599370608674) (lf 94567664025616) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12684992669) (lf 117660629778496) (lf 12684992669) (lf 12684992669)) (node (lf 7852597349) (lf 140751448047696) (lf 7852597349) (lf 7852597349))) (node (node (lf 9731940491) (lf 3228009) (lf 9731940491) (lf 9731940491)) (node (lf 26941055082509) (lf 100065759117336) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430052551) (lf 101164599672846) (lf 14430052551) (lf 14430052551)) (lf 13429734148749317144620)) (node (node (lf 936845489248239752) (lf 810737553593761820) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12953460909) (lf 123155772080156) (lf 12953460909) (lf 12953460909)) (node (lf 1843409) (lf 114360350015526) (lf 1843409) (lf 1843409)) (lf 7986913395)) (node (node (lf 100615985488007) (lf 12215148598) (lf 100615985488007) (lf 100615985488007)) (node (lf 135801968418967) (lf 8855446056262632734764) (lf 135801968418967) (lf 135801968418967)) (node (lf 14899970258) (lf 9445561718239270469668) (lf 14899970258) (lf 14899970258)) (lf 17248821441))) (node (node (node (lf 10134560903) (lf 3375425) (lf 10134560903) (lf 10134560903)) (node (lf 10847144907794593103878) (lf 8264961079325340647440) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12819292335) (lf 131956428636256) (lf 12819292335) (lf 12819292335)) (lf 15369543845)) (node (node (lf 17043571204107) (lf 3277173) (lf 17043571204107) (lf 17043571204107)) (node (lf 8707655931444491223180) (lf 6715326497336932417564) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729259970569) (lf 129751902421006) (lf 57729259970569) (lf 57729259970569)) (lf 132507192090799)) (node (node (lf 46732801187861) (lf 864777994370547742) (lf 46732801187861) (lf 46732801187861)) (node (lf 7717969971) (lf 7822230222052832739358) (lf 7717969971) (lf 7717969971)) (node (lf 5839167571) (lf 140749300564016) (lf 5839167571) (lf 5839167571)) (lf 134706483601589)) (node (node (lf 1261021641035644936) (lf 14228414548) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1405158271937331224) (lf 8855392014166615818286) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 778271) (lf 140748629475366) (lf 778271) (lf 778271)) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 3440925) (lf 1204357) (lf 1204357)) (node (lf 120956816359564) (lf 7822104113566684741648) (lf 120956816359564) (lf 120956816359564)) (node (lf 12953526425) (lf 8855392017465150701620) (lf 12953526425) (lf 12953526425)) (node (lf 140752589652176) (lf 134152230699056) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 110511187370119) (lf 3375445) (lf 110511187370119) (lf 110511187370119)) (node (lf 15637815461) (lf 8264843990133075312664) (lf 15637815461) (lf 15637815461)) (node (lf 1153027620096901296) (lf 8560081958509419560968) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 16577781927)) (node (node (lf 10671480967) (lf 864780748316999696) (lf 10671480967) (lf 10671480967)) (node (lf 131403384938639) (lf 95667980976156) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832771213) (lf 114359276273686) (lf 14832771213) (lf 14832771213)) (lf 111225898279995991999184976)) (node (node (lf 6641530511650192507012) (lf 1080971124496269356) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 99517816152213) (lf 7084333445201925619756) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269653364884) (lf 130855172161606) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16577896633))) (node (node (node (lf 4630585349) (lf 3211559) (lf 4630585349) (lf 4630585349)) (node (lf 303139) (lf 6715326490739862650896) (lf 303139) (lf 303139)) (node (lf 1548349) (lf 8265105215404137693238) (lf 1548349) (lf 1548349)) (node (lf 1925351) (lf 108864805060676) (lf 1925351) (lf 1925351))) (node (node (lf 11476787339) (lf 3408225) (lf 11476787339) (lf 11476787339)) (node (lf 7181033515) (lf 7822203197156533583896) (lf 7181033515) (lf 7181033515)) (node (lf 13490495621) (lf 114358605185036) (lf 13490495621) (lf 13490495621)) (lf 1974505)) (node (node (lf 10035389090457605750796) (lf 954852741401444376) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 62125695672337) (lf 8265006121918684200988) (lf 62125695672337) (lf 62125695672337)) (node (lf 130856783577286) (lf 108862657576996) (lf 130856783577286) (lf 130856783577286)) (lf 141303419347121)) (node (node (lf 87421443301523) (lf 900818892459933748) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339772698647) (lf 7822284272944942678060) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116066455) (lf 130857453863016) (lf 135804116066455) (lf 135804116066455)) (lf 1720445434319454302))) (node (node (node (lf 13221798021) (lf 3359031) (lf 13221798021) (lf 13221798021)) (node (lf 11611185285) (lf 7822203192758487072784) (lf 11611185285) (lf 11611185285)) (node (lf 4362592303) (lf 8855392028460266979400) (lf 4362592303) (lf 4362592303)) (node (lf 7315693637) (lf 8781713142954398154832) (lf 7315693637) (lf 7315693637))) (node (node (lf 86321394720901) (lf 3195245) (lf 86321394720901) (lf 86321394720901)) (node (lf 90671650296583557193433100) (lf 7822320290746845429784) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14430036103) (lf 1163278) (lf 14430036103) (lf 14430036103)) (lf 16175177957)) (node (node (lf 14161191059) (lf 963877533110681628) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607917) (lf 7084324430306089467934) (lf 132504104607917) (lf 132504104607917)) (node (lf 16174948553) (lf 134151559610406) (lf 16174948553) (lf 16174948553)) (lf 16577880243)) (node (node (lf 6715326495144419672198) (lf 1080969474624847936) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7010591510958326464662) (lf 98967723868206) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241820701) (lf 134151425392676) (lf 6241820701) (lf 6241820701)) (lf 3187075))) (node (node (node (lf 11208351879) (lf 3506497) (lf 11208351879) (lf 11208351879)) (node (lf 15503581351) (lf 8265006115321614434320) (lf 15503581351) (lf 15503581351)) (node (lf 1581121) (lf 82472499068936) (lf 1581121) (lf 1581121)) (lf 7986815079)) (node (node (lf 25840603766799) (lf 3187075) (lf 25840603766799) (lf 25840603766799)) (node (lf 1433647) (lf 8264852999531353325596) (lf 1433647) (lf 1433647)) (node (lf 128106595147973) (lf 91269397528596) (lf 128106595147973) (lf 128106595147973)) (lf 16040943791)) (node (node (lf 86321931657363) (lf 1080953531370700830) (lf 86321931657363) (lf 86321931657363)) (node (lf 16308936883) (lf 8264961087021922041886) (lf 16308936883) (lf 16308936883)) (node (lf 16309215443) (lf 1507384) (lf 16309215443) (lf 16309215443)) (lf 1103514964915290292)) (node (node (lf 84122774184073) (lf 14362001443) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107974297) (lf 117659421818926) (lf 101717107974297) (lf 101717107974297)) (node (lf 14967038111) (lf 8781478938181588418608) (lf 14967038111) (lf 14967038111)) (lf 3178765)))) (node (node (node (node (lf 1204359) (lf 3359007) (lf 1204359) (lf 1204359)) (node (lf 1302559) (lf 6346382602065745772560) (lf 1302559) (lf 1302559)) (node (lf 499755) (lf 8855446060660679245876) (lf 499755) (lf 499755)) (node (lf 827459) (lf 8781695110963702595632) (lf 827459) (lf 827459))) (node (node (lf 10268778629) (lf 3359063) (lf 10268778629) (lf 10268778629)) (node (lf 15637815433) (lf 8264852997332330070040) (lf 15637815433) (lf 15637815433)) (node (lf 614467) (lf 108860778528776) (lf 614467) (lf 614467)) (lf 1621357445551800420)) (node (node (lf 1187857) (lf 9664225296) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715651726) (lf 7896017197248293535772) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15906611341) (lf 6494001593950499291158) (lf 15906611341) (lf 15906611341)) (lf 141303419363565)) (node (node (lf 7822230220957683957892) (lf 13087637548) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 134702859460773) (lf 8855220876281263800364) (lf 134702859460773) (lf 134702859460773)) (node (lf 1761367) (lf 127557308317776) (lf 1761367) (lf 1761367)) (lf 17248985321))) (node (node (node (lf 2483200005) (lf 3309867) (lf 2483200005) (lf 2483200005)) (node (lf 1351843) (lf 86871082516496) (lf 1351843) (lf 1351843)) (node (lf 4094074925) (lf 131953610063926) (lf 4094074925) (lf 4094074925)) (node (lf 1990891) (lf 129755526299716) (lf 1990891) (lf 1990891))) (node (node (lf 24740957888523) (lf 3514795) (lf 24740957888523) (lf 24740957888523)) (node (lf 15772000427) (lf 95667712540696) (lf 15772000427) (lf 15772000427)) (node (lf 15369543813) (lf 134149814779916) (lf 15369543813) (lf 15369543813)) (lf 7449960523)) (node (node (lf 114908697059465) (lf 1080971123154092056) (lf 114908697059465) (lf 114908697059465)) (node (lf 97318524526737) (lf 7896107269240841109532) (lf 97318524526737) (lf 97318524526737)) (node (lf 130856783495310) (lf 129753378816036) (lf 130856783495310) (lf 130856783495310)) (lf 132506789224625)) (node (node (lf 100615985504407) (lf 12080930868) (lf 100615985504407) (lf 100615985504407)) (node (lf 65424633258023) (lf 7822320301741961707564) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108003719927611542) (lf 134156257230956) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1720439936224313406))) (node (node (node (lf 2617319431) (lf 3211577) (lf 2617319431) (lf 2617319431)) (node (lf 99517413499013) (lf 6715425569931664982032) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228309023) (lf 131954818023496) (lf 4228309023) (lf 4228309023)) (node (lf 15906709733) (lf 135255903092846) (lf 15906709733) (lf 15906709733))) (node (node (lf 10537279629) (lf 3285391) (lf 10537279629) (lf 10537279629)) (node (lf 90673421238059478307602444) (lf 8265105198911463276568) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535120453701) (lf 134149948997646) (lf 44535120453701) (lf 44535120453701)) (lf 1080994218402152620)) (node (node (lf 1220629) (lf 10940022812) (lf 1220629) (lf 1220629)) (node (lf 16174686353) (lf 94568603549726) (lf 16174686353) (lf 16174686353)) (node (lf 16174948497) (lf 108863462883376) (lf 16174948497) (lf 16174948497)) (lf 64329148440629)) (node (node (lf 7896026205551489900678) (lf 12885450816) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653869361651826838) (lf 7379562416274619760686) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832803997) (lf 96768163708966) (lf 14832803997) (lf 14832803997)) (lf 3260675))) (node (node (node (lf 13356032135) (lf 3195205) (lf 13356032135) (lf 13356032135)) (node (lf 127005875364007) (lf 109960827043856) (lf 127005875364007) (lf 127005875364007)) (node (lf 11806492703664705601592) (lf 107761266884616) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 7449927719)) (node (node (lf 96216999387275) (lf 3383707) (lf 96216999387275) (lf 96216999387275)) (node (lf 61026049810471) (lf 6641602571436743295004) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107132035209) (lf 108861583835156) (lf 128107132035209) (lf 128107132035209)) (lf 62129856946281)) (node (node (lf 117108525670547) (lf 13087522846) (lf 117108525670547) (lf 117108525670547)) (node (lf 1482805) (lf 8855301933377975222302) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 134152767569976) (lf 1744981) (lf 1744981)) (lf 7986798679)) (node (node (lf 101165338640532) (lf 15033172003) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953526455) (lf 8264961099116549947444) (lf 12953526455) (lf 12953526455)) (node (lf 12987084341976450695248) (lf 7305793455477668479024) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3408145)))) (node (node (node (node (lf 1335435) (lf 3490079) (lf 1335435) (lf 1335435)) (node (lf 1288081174635470862) (lf 7084252365015470014480) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1414164371881738282) (lf 8265006136212335362102) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 942187) (lf 108863999754296) (lf 942187) (lf 942187))) (node (node (lf 110511187435657) (lf 3539287) (lf 110511187435657) (lf 110511187435657)) (node (lf 1044931881714614408) (lf 6715389545532692463640) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1728707) (lf 130851011411976) (lf 1728707) (lf 1728707)) (lf 1621357445551784008)) (node (node (lf 26939175854089) (lf 878288798956634136) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737416622125) (lf 7379517370382741323804) (lf 35737416622125) (lf 35737416622125)) (node (lf 129757137731724) (lf 9445525681745670045718) (lf 129757137731724) (lf 129757137731724)) (lf 132507192074417)) (node (node (lf 30238650343447) (lf 963877534318641198) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857885867424759956) (lf 7822230229749414133804) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12617996332616565440534) (lf 140751448047696) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 140753999134952))) (node (node (node (lf 10000343173) (lf 3506477) (lf 10000343173) (lf 10000343173)) (node (lf 1351717) (lf 7084324422609508073488) (lf 1351717) (lf 1351717)) (node (lf 12953559213) (lf 8265096213702441074752) (lf 12953559213) (lf 12953559213)) (node (lf 1990819) (lf 9445669823322025230406) (lf 1990819) (lf 1990819))) (node (node (lf 9887652990688889487364) (lf 3309923) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1417261) (lf 8855247886883911794712) (lf 1417261) (lf 1417261)) (node (lf 12027736550504451858498) (lf 82472901722126) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 130857723322538)) (node (node (lf 936828446616682632) (lf 711654507528044572) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16174686383) (lf 116558702215196) (lf 16174686383) (lf 16174686383)) (node (lf 62127843385361) (lf 96768163708966) (lf 62127843385361) (lf 62127843385361)) (lf 8892402629997261095088)) (node (node (lf 118209782161559) (lf 864791188510081078) (lf 118209782161559) (lf 118209782161559)) (node (lf 93696104730989123407855654) (lf 8855392013067104190508) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1558297154291384394) (lf 91270471270436) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 8657838145))) (node (node (node (lf 2617434119) (lf 3473723) (lf 2617434119) (lf 2617434119)) (node (lf 8412526040113556504708) (lf 8855247882485865283600) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 516127) (lf 123159530176596) (lf 516127) (lf 516127)) (lf 15906676933)) (node (node (lf 11610988677) (lf 3457393) (lf 11610988677) (lf 11610988677)) (node (lf 130304812884133) (lf 131951596797976) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535120453641) (lf 7305703364793423233038) (lf 44535120453641) (lf 44535120453641)) (lf 7449960495)) (node (node (lf 46731190542357) (lf 878297595452440606) (lf 46731190542357) (lf 46731190542357)) (node (lf 3691421747) (lf 8855220868584682405918) (lf 3691421747) (lf 3691421747)) (node (lf 15101206673) (lf 129754184122416) (lf 15101206673) (lf 15101206673)) (lf 1675403390463148084)) (node (node (lf 31337759301653) (lf 13422362691) (lf 31337759301653) (lf 31337759301653)) (node (lf 31339772813337) (lf 8855301942174068244526) (lf 31339772813337) (lf 31339772813337)) (node (lf 794719) (lf 107763280150566) (lf 794719) (lf 794719)) (lf 3449251))) (node (node (node (lf 40133315338247) (lf 3293511) (lf 40133315338247) (lf 40133315338247)) (node (lf 15637733541) (lf 8855446040869469945872) (lf 15637733541) (lf 15637733541)) (node (lf 141300197744825) (lf 127552476479496) (lf 141300197744825) (lf 141300197744825)) (lf 16040927463)) (node (node (lf 9731956871) (lf 3506559) (lf 9731956871) (lf 9731956871)) (node (lf 91277957880799342247591950) (lf 8264916049926136627228) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1044945627757707400) (lf 135249863294996) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 62129856913457)) (node (node (lf 117108525703317) (lf 810742501865848876) (lf 117108525703317) (lf 117108525703317)) (node (lf 29140480991253) (lf 8855392005370522796062) (lf 29140480991253) (lf 29140480991253)) (node (lf 12544308438262509879316) (lf 1605700) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16577880279)) (node (node (lf 1286173) (lf 16107462768) (lf 1286173) (lf 1286173)) (node (lf 12953526453) (lf 8855301945472603127860) (lf 12953526453) (lf 12953526453)) (node (lf 1585337444088922192) (lf 8560181059691454447664) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 3277077))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522841) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10478164998020038557708) (lf 6420151563962208682000) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 12416622745) (lf 109963242962996) (lf 12416622745) (lf 12416622745)) (node (lf 140752589668572) (lf 8781587024572645507120) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 84122371432583) (lf 3342667) (lf 84122371432583) (lf 84122371432583)) (node (lf 15637733513) (lf 6715317487938654404632) (lf 15637733513) (lf 15637733513)) (node (lf 1153027620231151800) (lf 7231916385199915925512) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16040911047)) (node (node (lf 10671480971) (lf 774708755769425936) (lf 10671480971) (lf 10671480971)) (node (lf 131403519221927) (lf 7895990175650529263644) (lf 131403519221927) (lf 131403519221927)) (node (lf 15906513093) (lf 96767089967126) (lf 15906513093) (lf 15906513093)) (lf 62129722499121)) (node (node (lf 117108525670533) (lf 900814494413422636) (lf 117108525670533) (lf 117108525670533)) (node (lf 93089501971846011145191444) (lf 8855446048566051340318) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704470204565) (lf 1622086) (lf 134704470204565) (lf 134704470204565)) (lf 1112522164304265398))) (node (node (node (lf 1089541) (lf 3260709) (lf 1089541) (lf 1089541)) (node (lf 122058542669966) (lf 6346391609265000529936) (lf 122058542669966) (lf 122058542669966)) (node (lf 1564843) (lf 109963377180726) (lf 1564843) (lf 1564843)) (node (lf 1925349) (lf 134152767569976) (lf 1925349) (lf 1925349))) (node (node (lf 5033517067) (lf 3539291) (lf 5033517067) (lf 5033517067)) (node (lf 3154485291) (lf 94568200896536) (lf 3154485291) (lf 3154485291)) (node (lf 11953940565910645915652) (lf 96766418878476) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16175145189)) (node (node (lf 44533509398541) (lf 864780748853870616) (lf 44533509398541) (lf 44533509398541)) (node (lf 62125695688721) (lf 7379562406379015110684) (lf 62125695688721) (lf 62125695688721)) (node (lf 16040730767) (lf 96768029491236) (lf 16040730767) (lf 16040730767)) (lf 132507057856721)) (node (node (lf 47830836371475) (lf 13087653934) (lf 47830836371475) (lf 47830836371475)) (node (lf 31339772796967) (lf 7896026213243641315372) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116164759) (lf 2015350) (lf 135804116164759) (lf 135804116164759)) (lf 140753864818872))) (node (node (node (lf 13221601413) (lf 3277107) (lf 13221601413) (lf 13221601413)) (node (lf 10773348923200854310916) (lf 6715398548333900709904) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 864795044384964764) (lf 8855446067257749012544) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 7047258181) (lf 8707908152260916215888) (lf 7047258181) (lf 7047258181))) (node (node (lf 95118293049483) (lf 3260777) (lf 95118293049483) (lf 95118293049483)) (node (lf 59926672416805) (lf 7822284261949826400280) (lf 59926672416805) (lf 59926672416805)) (node (lf 15503794375) (lf 107761669537806) (lf 15503794375) (lf 15503794375)) (lf 16175177963)) (node (node (lf 1543675923) (lf 819740898585133084) (lf 1543675923) (lf 1543675923)) (node (lf 11879686289) (lf 131951865233436) (lf 11879686289) (lf 11879686289)) (node (lf 1974481) (lf 1359910) (lf 1974481) (lf 1974481)) (lf 16577896691)) (node (node (lf 118208171532423) (lf 12214362166) (lf 118208171532423) (lf 118208171532423)) (node (lf 105015642742935) (lf 123156845821996) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810525) (lf 107763145932836) (lf 1810525) (lf 1810525)) (lf 141303419248833))) (node (node (node (lf 11208302727) (lf 3408193) (lf 11208302727) (lf 11208302727)) (node (lf 10847144912192639614982) (lf 8855256889685120040976) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12819292319) (lf 76974940848136) (lf 12819292319) (lf 12819292319)) (lf 9003074085041038983332)) (node (node (lf 25839664226315) (lf 3162487) (lf 25839664226315) (lf 25839664226315)) (node (lf 8707709976289488486540) (lf 7084261378811794538524) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729796874249) (lf 135249460641806) (lf 57729796874249) (lf 57729796874249)) (lf 16175194343)) (node (node (lf 46732801122309) (lf 954849988058832926) (lf 46732801122309) (lf 46732801122309)) (node (lf 92487031301390908245950482) (lf 7896017198347805163550) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14430150867) (lf 107764488110136) (lf 14430150867) (lf 14430150867)) (lf 16443547861)) (node (node (lf 1261038683667218452) (lf 14227767363) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1405158271937314840) (lf 116559910174766) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1843423) (lf 101166881374256) (lf 1843423) (lf 1843423)) (lf 3211529)))) (node (node (node (node (lf 1335429) (lf 3473693) (lf 1335429) (lf 1335429)) (node (lf 120958896808084) (lf 8855121781696298680336) (lf 120958896808084) (lf 120958896808084)) (node (lf 1515673) (lf 116560312827956) (lf 1515673) (lf 1515673)) (node (lf 843877) (lf 135251742343216) (lf 843877) (lf 843877))) (node (node (lf 13490004103) (lf 3391829) (lf 13490004103) (lf 13490004103)) (node (lf 15637717129) (lf 85772107743256) (lf 15637717129) (lf 15637717129)) (node (lf 1597507) (lf 101164197019656) (lf 1597507) (lf 1597507)) (lf 15503777959)) (node (node (lf 11745222791) (lf 1080953530431176720) (lf 11745222791) (lf 11745222791)) (node (lf 7010555477762724118670) (lf 7084360458003596869660) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15906513037) (lf 1228822) (lf 15906513037) (lf 15906513037)) (lf 111225898279995991998988336)) (node (node (lf 7822122132367603810436) (lf 11543085091) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134702322573477) (lf 7822203208151649861676) (lf 134702322573477) (lf 134702322573477)) (node (lf 1098995421161226388) (lf 135253218738246) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 17249001705))) (node (node (node (lf 1409392645) (lf 3260711) (lf 1409392645) (lf 1409392645)) (node (lf 319523) (lf 7084261372214724771856) (lf 319523) (lf 319523)) (node (lf 4362575925) (lf 117659958689846) (lf 4362575925) (lf 4362575925)) (node (lf 1990887) (lf 114362363281476) (lf 1990887) (lf 1990887))) (node (node (lf 93468018966667) (lf 3440993) (lf 93468018966667) (lf 93468018966667)) (node (lf 90068884478223274941366282) (lf 7895990173451506008088) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 125907571875973) (lf 1146892) (lf 125907571875973) (lf 125907571875973)) (lf 16175145161)) (node (node (lf 10035389090457605750792) (lf 1008895936929988632) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 62126769446929) (lf 8855301932278463594524) (lf 62126769446929) (lf 62126769446929)) (node (lf 122059750949006) (lf 114360215797796) (lf 122059750949006) (lf 122059750949006)) (lf 132507057660081)) (node (node (lf 100615582834835) (lf 954862087988478004) (lf 100615582834835) (lf 100615582834835)) (node (lf 65424767508519) (lf 8265006130714777223212) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108007568553951430) (lf 134155988795496) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1720445434319454270))) (node (node (node (lf 1105927) (lf 3424567) (lf 1105927) (lf 1105927)) (node (lf 15369347237) (lf 8264925050528321617936) (lf 15369347237) (lf 15369347237)) (node (lf 4362592287) (lf 116561655005256) (lf 4362592287) (lf 4362592287)) (node (lf 7315693605) (lf 130857722298476) (lf 7315693605) (lf 7315693605))) (node (node (lf 95117487743109) (lf 3244397) (lf 95117487743109) (lf 95117487743109)) (node (lf 90673421238059478307651620) (lf 109961363914776) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15503777927) (lf 127552879132686) (lf 15503777927) (lf 15503777927)) (lf 132507057823917)) (node (node (lf 12013723795) (lf 1080949679992365084) (lf 12013723795) (lf 12013723795)) (node (lf 132503030833297) (lf 7379472335485979164702) (lf 132503030833297) (lf 132503030833297)) (node (lf 14027399313) (lf 140748629475366) (lf 14027399313) (lf 14027399313)) (lf 16309182643)) (node (node (lf 7895918115861830975622) (lf 1080971125838446656) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653869361651925158) (lf 7084369475098456277038) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843421) (lf 135250937036836) (lf 1843421) (lf 1843421)) (lf 3195139))) (node (node (node (lf 13355835527) (lf 3522881) (lf 13355835527) (lf 13355835527)) (node (lf 12282290311) (lf 8855301925681393827856) (lf 12282290311) (lf 12282290311)) (node (lf 70922862534705) (lf 90169080578056) (lf 70922862534705) (lf 70922862534705)) (lf 7047274567)) (node (node (lf 25840603750411) (lf 3219847) (lf 25840603750411) (lf 25840603750411)) (node (lf 26941189316623) (lf 8855148809891132719132) (lf 26941189316623) (lf 26941189316623)) (node (lf 110514274869385) (lf 96766955749396) (lf 110514274869385) (lf 110514274869385)) (lf 16040911023)) (node (node (lf 99516071190675) (lf 1080971123556745246) (lf 99516071190675) (lf 99516071190675)) (node (lf 12282388627) (lf 8855256897381701435422) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 127555697705016) (lf 14430134419) (lf 14430134419)) (lf 2023543)) (node (node (lf 101715094446217) (lf 14362632278) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416639157) (lf 8855446057362144362542) (lf 12416639157) (lf 12416639157)) (node (lf 1826975) (lf 9002839867066505691184) (lf 1826975) (lf 1826975)) (lf 3244301)))) (node (node (node (node (lf 1335431) (lf 3408159) (lf 1335431) (lf 1335431)) (node (lf 1288063580368977934) (lf 6420169578360718196752) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 516147) (lf 123157382692916) (lf 516147) (lf 516147)) (node (lf 876647) (lf 8781713125362212110384) (lf 876647) (lf 876647))) (node (node (lf 110511187370117) (lf 3408215) (lf 110511187370117) (lf 110511187370117)) (node (lf 15637880969) (lf 86871619387416) (lf 15637880969) (lf 15637880969)) (node (lf 680003) (lf 114358336749576) (lf 680003) (lf 680003)) (lf 13282160193960349040712)) (node (node (lf 9346855575561) (lf 13087408144) (lf 9346855575561) (lf 9346855575561)) (node (lf 8781505959783715618958) (lf 8264952078723155656732) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 129757137731780) (lf 6789194535126662774806) (lf 129757137731780) (lf 129757137731780)) (lf 132507192107185)) (node (node (lf 7822230220957885309060) (lf 810743601377476654) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 134702322458773) (lf 95669054717996) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426781003799) (lf 129756331606096) (lf 65426781003799) (lf 65426781003799)) (lf 17248985273))) (node (node (node (lf 4630683653) (lf 3375405) (lf 4630683653) (lf 4630683653)) (node (lf 1368227) (lf 6420241635954756255760) (lf 1368227) (lf 1368227)) (node (lf 4094074909) (lf 7822320312737077985344) (lf 4094074909) (lf 4094074909)) (node (lf 1925315) (lf 130855037943876) (lf 1925315) (lf 1925315))) (node (node (lf 24740152582149) (lf 3539297) (lf 24740152582149) (lf 24740152582149)) (node (lf 11745452171) (lf 7379508360984463310872) (lf 11745452171) (lf 11745452171)) (node (lf 8412670170696942895236) (lf 140746884644876) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16040960235)) (node (node (lf 114908697043081) (lf 10939990040) (lf 114908697043081) (lf 114908697043081)) (node (lf 132503030849709) (lf 109961632350236) (lf 132503030849709) (lf 132503030849709)) (node (lf 1712209) (lf 130852890460196) (lf 1712209) (lf 1712209)) (lf 141303419117745)) (node (node (lf 118208171548823) (lf 12080144436) (lf 118208171548823) (lf 118208171548823)) (node (lf 65424633258007) (lf 7896107278036934131756) (lf 65424633258007) (lf 65424633258007)) (node (lf 1108007568553853078) (lf 135255768875116) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2105473))) (node (node (node (lf 4764803079) (lf 3277113) (lf 4764803079) (lf 4764803079)) (node (lf 125906229502117) (lf 7084360451406527102992) (lf 125906229502117) (lf 125906229502117)) (node (lf 516151) (lf 8855401042256591503444) (lf 516151) (lf 516151)) (node (lf 16443580645) (lf 140753461313646) (lf 16443580645) (lf 16443580645))) (node (node (lf 11611021453) (lf 3309935) (lf 11611021453) (lf 11611021453)) (node (lf 130304007577771) (lf 117657945423896) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729259987013) (lf 135249460641806) (lf 57729259987013) (lf 57729259987013)) (lf 1957999)) (node (node (lf 29139004465171) (lf 10469531676) (lf 29139004465171) (lf 29139004465171)) (node (lf 132504104607889) (lf 7084333437505344225310) (lf 132504104607889) (lf 132504104607889)) (node (lf 16174948553) (lf 114361021104176) (lf 16174948553) (lf 16174948553)) (lf 64328208916533)) (node (node (lf 7896026205551422750854) (lf 13087801408) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653868811560468630) (lf 7822284274044454305838) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810589) (lf 9076590809066900946982) (lf 1810589) (lf 1810589)) (lf 3285391))) (node (node (node (lf 7305658333200028598407) (lf 3293509) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8486322024707295297670) (lf 8855391997673941401616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11806492703664705601584) (lf 108860778528776) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 7986798663)) (node (node (lf 9731956875) (lf 3408255) (lf 9731956875) (lf 9731956875)) (node (lf 61026049777679) (lf 6715389547731715719196) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044949476249747652) (lf 1212436) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 62129856946257)) (node (node (lf 117110136283283) (lf 783720896249823267) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339638579237) (lf 105563719991326) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135043605) (lf 140749837434936) (lf 64327135043605) (lf 64327135043605)) (lf 7986798647)) (node (node (lf 828746454143238280) (lf 15033720928) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416639129) (lf 100067638165556) (lf 12416639129) (lf 12416639129)) (node (lf 1585320401457348688) (lf 107763951239216) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3457297)))) (node (node (node (node (lf 1597579) (lf 3522847) (lf 1597579) (lf 1597579)) (node (lf 10551960982613777367054) (lf 7822122127965194256400) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1564861) (lf 8855301946572114755638) (lf 1564861) (lf 1564861)) (node (lf 876611) (lf 9445624779629170049080) (lf 876611) (lf 876611))) (node (node (lf 13490069641) (lf 3359067) (lf 13490069641) (lf 13490069641)) (node (lf 1044936279761125512) (lf 7084324427007554584600) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1613893) (lf 78074720927756) (lf 1613893) (lf 1613893)) (lf 16175145191)) (node (node (lf 44531361898505) (lf 774708756306296856) (lf 44531361898505) (lf 44531361898505)) (node (lf 26941189365777) (lf 7822239228152575868956) (lf 26941189365777) (lf 26941189365777)) (node (lf 129757137633420) (lf 108861718052886) (lf 129757137633420) (lf 129757137633420)) (lf 141303419363537)) (node (node (lf 47830836387863) (lf 1080959579020197934) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002839869819446395028) (lf 8264952087519248678956) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104422856248672278) (lf 1900648) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1153056760913526968))) (node (node (node (lf 11074084997) (lf 3359023) (lf 11074084997) (lf 11074084997)) (node (lf 29140078338053) (lf 7822194185559232315408) (lf 29140078338053) (lf 29140078338053)) (node (lf 12953559197) (lf 8855392024062220468288) (lf 12953559197) (lf 12953559197)) (node (lf 8929278100447367282850) (lf 127556637229126) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9887652997285959254020) (lf 3342691) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 26941055131685) (lf 98966247473176) (lf 26941055131685) (lf 26941055131685)) (node (lf 12027664485213765386246) (lf 90169483231246) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 1941613)) (node (node (lf 7674638247921714299016) (lf 878288799225069596) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 106114751783057) (lf 8855401011470265925660) (lf 106114751783057) (lf 106114751783057)) (node (lf 62128917192721) (lf 101166210285606) (lf 62128917192721) (lf 62128917192721)) (lf 9445818464107209818288)) (node (node (lf 100615985488019) (lf 900819991971561526) (lf 100615985488019) (lf 100615985488019)) (node (lf 93696104730989123407855638) (lf 116559775957036) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827037) (lf 6789194542823244169252) (lf 1827037) (lf 1827037)) (lf 70926084087873))) (node (node (node (lf 4764917767) (lf 3506491) (lf 4764917767) (lf 4764917767)) (node (lf 1368103) (lf 98965710602256) (lf 1368103) (lf 1368103)) (node (lf 12953575607) (lf 131955623329876) (lf 12953575607) (lf 12953575607)) (lf 15906676901)) (node (node (lf 11611119757) (lf 3482023) (lf 11611119757) (lf 11611119757)) (node (lf 130303739076749) (lf 6346391615862070296604) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259986953) (lf 8560081961807954444302) (lf 57729259986953) (lf 57729259986953)) (lf 7449927727)) (node (node (lf 46732801155093) (lf 810737553727979550) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557187603) (lf 95668115193886) (lf 3557187603) (lf 3557187603)) (node (lf 16174948497) (lf 130853695766576) (lf 16174948497) (lf 16174948497)) (lf 1675403389523623988)) (node (node (lf 31337759301641) (lf 13423370312) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953558553) (lf 105564793733166) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510338079) (lf 129753513033766) (lf 6510338079) (lf 6510338079)) (lf 3482023))) (node (node (node (lf 40133852274697) (lf 3342663) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416589991) (lf 123154966773776) (lf 12416589991) (lf 12416589991)) (node (lf 141300197744817) (lf 129751499767816) (lf 141300197744817) (lf 141300197744817)) (lf 16577798375)) (node (node (lf 96217938927759) (lf 3539327) (lf 96217938927759) (lf 96217938927759)) (node (lf 91277957943850287122169870) (lf 8855211860285916020764) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1044949476249747592) (lf 140747421515796) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 62129856716849)) (node (node (lf 99516071190661) (lf 819749693805658147) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339638464533) (lf 116558836432926) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308434414017740820) (lf 127556503011396) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 16577880247)) (node (node (lf 1279055281468375052) (lf 16107044931) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 106115288703129) (lf 105565196386356) (lf 106115288703129) (lf 106115288703129)) (node (lf 1585337444088905808) (lf 9445624775231123537968) (lf 1585337444088905808) (lf 1585337444088905808)) (lf 3277079))))))
set_option maxRecDepth 524288 in
private def p36348 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18342df860a90c323fc20e887110c13cfe2f685ae9e7b0efc47cc8f9109f23ac4274ee388d23b8a79dc40b09053ce623086f08bd317a43024f378ad21d4279ac8ef11c13cce11c82b300493cc61d782669e5f11842414f2d81fa050a795c0170c7d3ca633d84c189261302793c82711cb23544724f2586d210aa791c2370d1218fa790c0631a593c7e47787e69e3b1a5c1328f1b9d1e230278cc2b1061d224647588909e2f010425b474b8c7e1d2c2e24ee7889a11ca772c8ad0bf13b762198474894712442514e9591da21e26c7c22d048d362e248864709c2128a16bc2d7085535562f386048e931d242e24d4386fe192401a82489a830f8c41588ed10a534b615880ad0225343668681270232332a686cc9f024232b2685c149031d335e0db85ed045132f62338e9490af1f3c2fc48238ba612a428c480388aa067410d47d78d56155c3a147d18bf61f3e23b8601916622d443645a585620ccc18a45218b9217d2282c59f09d71f7440c448d98921eec632419786821cea0c8c191001a065a245c48d083e122a252c56f0a4a16c203ec0070fa21f3a03dc5fb00af1ecc029ce77115501461998ec0809f23ac401400380a6015402b8051022a01f403d8125024614142528d851992342c6aa8d43060a013c334800285071924123400385063624001800104f209fc6968d690c9213aa027c04f0506362411b8003000209fc13b8d6904f20f2c6968d8f0c9219b4275c6991186231c3e887d71046215c12383e5057a0b2c2368d8b0e5e0d62252c12500a601442528d0d0a4a32f2252c12500ae014425284eb19963b9c6cc44eb894a0144292852319a512962828123024a01ec03e811500aa01440278003000212946ab8ccb1a8a0c141418ee11b2a0f0c1e582790cd635ac69786490d32230c46387d10fae208c42b824707ca0af4165846d06b2365c39687a4894b01540288ee5094a35041418525199d1296772850500f601f402a80511dba350433586910936013c3478ee107860f2c2928cc519ae13ac26885210b2a16942e284a507ca1e9423687370c013b76772850500f601f402a80511a8209fc182868f0cd61a4424d804f198a13ac26885210b2a16b42d285c519ae12941f2846d067a1e94300c6010f9113ae2758edd198d1f361e885b306d2159c0ca4309815a0c2408944a590a6215c3e687d711ce231c3bd86130d310016002800109493c562e9851c9e271dac3d14f1186d20f3a77ecf0110a9363647688c09a0b235442b45058246014c02a8051009e0e946c68505197a341468383051dc136361d28123024a01f402a805700a2013c00180011b0a33246aa8d43060a08dc13b86690d121a0c13c8d8d1b1234b43248edd0d323bf446187d11046091c16585071b151416092805500a214146a28d418a4a3302282c3a502460494028804f1dc214146ab83051995141602783a51dc21a3c24d812300aa01447888d4109d613442f585a50a0a1712788c3a5009e3b8403e80511dca0c1c182828319a63b746674ee58246049402b80511dc93c3e24c8235009a0092786c5670b893c2e2e985c49e133c0c34c48d191da2342783c5211e0b16942e24f0391863c0647788228297052c21544a58c8e1a6476684a49dff1ee45e44eef849a00923f1c81f0bf61f8c45b48159dde20526a9c6d7062935066638d53060a350277ecd791dc2350277dc23704ed3be60a781cc9def05240e64ef585620cc418a4ef382220c52778c44508f53bbe47a88aa9ddb061c0ba80249dd705c40c0802488f7175423d4ee98ba6162a773c5270a563612772cd57198614946aa4ee38bde04441134ee1846e1a3c13b4edf887a121a3f7c8e90fdd3b763358ece8ffb23543fe48cf91d2233a76dcc650da22f1a76cc8ef10e9225647a889491371fe4456483991e220e244cc8b511351f763ee889890a3226c45a885090ef175c21f8210905321dc45488289daf10f475a4ed58d621402734c5d71cd13b4e42588eb10193b460db81f89d9f0014000864709461a64766c87511de230a525c32f064a292a765c6b70da93b2619c8ebe9d8f23cc3874ec585620c42761c71111e723cc47a88da91bb062c25985928fbf1f7c46e4ec1887a120a75fc40909053af61ff8e709d770f5c21483189d73036c1084eb7847208ec2154eb585620b9a759c42306213a6e2258e9a9d631f7c3fb812c9017219c3fcc8f110151f86436812d0fc21fe2757c24b08820b82756c43117713aae0a882249d53219c424c8f110913a9e2b2859e9d4b0cbc23b4ea386d23a86158844108553a7e221817b041d1f963f288950b3d3a76108820d0886064a74dc35d077d3a661fb81f89d2f060c0fd4e95836a0892749c661096d3a464108e8f91da20aa746ce6b08f121be3f1886e91731f3445c86229d171ecc744c8fb1087237c421483f91ea20fa743c14900493a162b3858c9d07094414f4e81865e113c23b8e7f843a39f64328e7b91ea205273cc8fd103b22d440e4e7791ea23ca73ac48308420f3a739c3fd1ce310ec2414e6f88820b8a736c4771cd723cc47a88649cd3037c22282109ccf1134219831d08ee02e443682051ccb1f844084e63817208140968e61901623c43fa447b82fa083a23cc47b082211e272fc5cb0866080a72ec5df089e086a2ffc0a103f517f62ff85b90bf9396e1ef844b08f1) (ReplayFast.packedGroup 6 0x3fde33886989feb216441b82d29fe7219423b47eb8cca1faa7f8c5ed044d1aee44b859a85771aec15d4085805a02123f5c04d096d00a6014866b024a1bec3f58082898319ac26045878096161a7f7c6511fc93c5e33a8f169fdb0e0432882489fd7194c2514fe986d20f427f3c7ed01793f9601882c51b1d3f8e01b837f0491221644888849fc30da423283d09fbf16fc2d94fdd81ae146a7edc1b102a512f632484bc9fb3159c7024fa18ace3e8277ec37f1a863bf41f34fd7887a120c21382e69e13350c3248f089fab17ac2994fd39e0209227e8c5ef04493f3e0bd8fcd88863f2e2eb820e9f931a5c4618ed9094523d633888f49f8f1b4439e4fc59e861462186c30d1f871a2477d4e63804a06fc08940339cc600ca7e0c46707a13efe1f9848281571ae40554fbd88be121241ac83b10693eee2fc885d11593ee61b483989f6f0ae431f48c58b8614ca445c2f30dc118463358610815702ac15d48898c1e231444585408c23222444588d1118a18427dac76b0b113ece2eb8fac9f631fe472f4f458846084202ec05d1e8923d6465870b11e921f62f887c88983130437d887c9f5f191c1334d8b82ee054a019c0331b151a764608e8f1f11184630886e081e31a740784fad887e083a7d5c46304413e4623382209e3b0dac0a947f18bae083234ec7f10fa51a6e2e985188c1f1a74307869a9d9b197428e45878b0e21ea75dc4651d753ae621483d69d3717bc11148318fb220c2731cecd11d923d678d88ec91e339ec10d48cb80b6232a476c6470d2d23ae34384d08e8f1e9c3a387a491d3170c29748df88ca0f3a46ec0c1004923563e3848a917f1f0c24548bd88ce22d62f7822691671e5424548a98d1e1342453c68109a1229621c8e62914719c478e428380c23e42116c22d050522862e988dc913f175c75c4245845a0912124c22d0491129e24884a690e30f6c74d4261845e0982132c22f04c9098e1178262903f21c440f481390e2204a403c871100d1fee43887fa90bf22d442f4863916a22ca402c8b510091f6e43187da908f22a442347d991521f62440c8df11011fde46f87f6909723ac425485d91e221723eac8f10fa9220e47a8882909b23d4426436791aa0d9a42dc8e910b5222e474888a8f9723b43e54623917e188a443c8bd0c4516f645385bc910b228c2de4883913e16f242fc8a50b79217645085bc8a07221c281485b9106140a423c8850a05107642f841c906b217420e47d590b610721b3c84706cd0abe41a82ae800f1f5400347d38fa6001a3e5c7cb000d1f663ec80068fb71f6c0034fa38ba217a27bfc0611efd0f5624d83d484ef08dc13b4f55846a3d52123c64f048d3ca60308f2880a31184028430980da0c2215dc2390575097611a825c89a3126c268437384760dca2b9c49d0ae516b634585ac9dc301d47704f798852109c1e744bd8cde124c7bc84bc85d706b401242678ce208bc7d1826685cb0b9421182ea9f531bac39e4fa782aa07d27acc6eb0e813a8e0c6801b01c13636081814090f316fc29744c38cde130c6c68f589067119475148119022107445a885e9057218c41944c3845e124c415887904ce130c1d2859503a53c7611782f10dfa3c727d2cf1b0d2d01ee2ee807a9f473c6c34c4fa18bd616ca7cfc5ef0a593d6e2eb8f5a9f3b15e47cdc8ad111f23c44474f99846e0a7a2c2c80b08e1160e2c285829f1308bc1334f45845e19c47c443cb80e208dc1e58f449f2f19bc26046118c221a5a7c1c10900493c5e1178f16919719c47bd47eb8fd6232c34b45a98b523e0a7cac8330c46218c45f48ef8a5217122d6c49b00e616b426848e191de23843ac4f938ba61632466c8ef1199236633d8061045e0bc435982650dc220cc43188d890b323d442c841c9ef708bc7bd44bf892612fa7c8c3ad1efd3e3e35880a290ff018443f8f7e8b271e141e9458f8b1e17042c9487f90fe20ca25bc499096d3e362ea820c9f17117c1e6842109053e261d682668cf308bc33c4f878d661b127c2c63300493e0e2d185c49e6306f40fc48bb91de22ec31148e791da239a33cc6791e613e063fc88169e3f0ae421548759e3e21d27bfc22f0cf6099a7bdc2ef04c921fe431887f1e5121f643e8f7b0d253df631a86f09ef33de434c4f7b915223227bcce9511813c5e17882648b6f126c2778f168b6b16d42e185b69d27159c2d9487b89323a4a3ffc7ff10f51fa645487e887ab1a2c03484d087a70f4c21283d49a8708b46a147f191d21fc27bbc00d001207327bac009039d1ffe46a87fe9ee7154c6aa43a384a2062c1cfc3a308420e7a7b8c5dd08ba3dbe3d88f6d9cf2086a7b5c5eb098a16ba7b4c1b70bda16ca7b3c17d0baa1632304c5510bce18227b2cbff03c310bc2188ba283ab35b40f08cf683a3075400a81d09ec7113c7b0c5df10ad3d7e67b8d6d03ba343a7aec14903193d6e00d80c91d3920ee46f883a9eb319bc34c4f57854e0bfa7aac66504b9160e2c185c49ea702a40704f51820e009213bc46708d209da7a7c46507993d360a481ce8c4f189431386f09d173a2c17f48cb90c6232a123c22d00620b2c1234f4b8292064a7a4c1890739381e05481129c0b17ac2e24e039d6e10ac3a683728deb381470386f51c053aae75585c49e8f08dc7a2c68d04ed169623085a49e8716fc2964f41868a1836205848a8c17)) (q (ReplayFast.packedGroup 6 0x11a40888228a3331a2c2d184d0a32f1ef48cac5dd0bf13b367668518a3270ac422282e105c60364063802504d60a6c14c871300c60c4a750d18f0c7e0db4750519181a642d28c7c26d0dd23b128c6c8ab0bf1462e06a90d8a2b70d3c356915aa313067472e51878bb6172c2fc4f9183923e42301c5cf0a8a180a282c5050435461673b87af076a21628c1c21d1ff604ba8c0c44308f545fe2f1819f043545f619688a49d670d0475984848b4b177c3dc85fb00f622ac36b8e7b0b4a038c10e517b8bde45e60808226a2ef17e48bac0530f613ffe2328ffe9d8f114436d83251d8d45ce2df85c320b31dac82c5171836a119c1e6516f84960b8a81fc311062a02a481f50238882408a8b6c441080a092c811d023209545ae213841f06921b4417351698a8a14728b3c06d1e8d457e8af8532a2cb012c2c1865ca2c7175c10851618a8e14728afce0700de14b28aec6ad0e75456e06984450496101475782a308520224049839902e63cca8acc44b063a0a9c238841d074e0be28abc04505be09728aac5110b89454e32d8f22a2a309dc1124f0d8ba63c327ecc5d31fb1453e1c2824889830184260514d895214027d2cfa504c91c26384860ea297150c29744a38ca600e425151498072194c6c74fe38e261bc2795c0191e55128e25188291b1d28263298fe29407280c504815d1431280e0b2815f1405451e35b87150de145160de81f4a28718b436a46758cea1bec019c4e1006545063758314a27f179410e513d9cfa11d289dc86708e144e641d886aa26f141c1735135893614ba899c49b0a5929be1fd81bd14a1150637f854094a31e141e84a3d94a244c451e832114dd44c618e83251485294651b8a510656292288bc3ef07391f9e024911681031f9c0404f039e0621d2791c6b71e4544be11a8237053521d63368698817b029408c80bc8107128c43a8082a25b177c87c46c5904a233c362512b8a4e1472894c44f08e9449e0cf8218a24b09a41fb82a08807060c20181f6a2471b1c366863ea24317b43c281c90b65447e4278868a23b172c813511b8382071c01251198bba172c42e5117872e437a88ac2b70629444e24c8516a223119c2f681c90449443e2e590eea21b119c0da8220a21717b40db8222a21317b40db8224a20f119c0e28220a1fb43f428b51058b9643bc881c89b0bf144062e590ef113617ea87fc8150bf91fee3fd88b6a1fb19842c384b721f7036c10950f9843a0b5640a85f885a30b5420a82d0a1db0cf487650f79cee39ec22e90b9043a1b5c0718534a1eb17ac29a50f38ace17ac2628f6b0b621dbc0cc8f70a1e3151c29950ef887202e410250ed84d20c4a875c0fd099a14c2874c0b101c60502873c5650af942c622e90b0a11f026c1aa908ea1cb05ec1cf50918b7e424286ac431063a4352828c423083e09ac82850e381360d540a250e18a92146231ac65b0daa18d43b650df8cc6097286ec6ad0f490c5e2f584cd0a690c4e18b84270625436e2f581b10b6543660be8f8ca16b110c85a50d782061bac1a18314a1ab0a9c16950d384d20f4a868c17d0b15433e13490cd9ef20c42865c1bb03f143262e88e9ea0fb035410647c78f8e41f2863c4610621431620490c0a18715bc0a950c186a622fa764c4611d9142fe266852ea147103485150bd8b5a22a41e750bb8db642e622e85e50f6542de230833f090542d60bd820a9d7b118475e4f7d8c5e3df2859c45f09053dce2e88f72857f0afc1c348f991f21ed2858ce79043d354e0718d52a15f211417f50ad88c242ae2008486a017102c8054845903a2112854c43f2059429e3e1902ca14b09a418850a3887e121a850c3530915427e06a8876a13b0ce4244509b88c20d042444ebd867e3af284cc2a706420b4a82ac5d120a9425e2aa8142a12b106c15f8388a127097433187a2a123155437581030a65423e207908d8d5a0a8a845c09b2113100c0fd50878332167a842c2731e9d420e36786c90c7d420622887b0a0ff1f0483ec5510c153efe22f8fbea0f7040c18750798f8640ca83bc8990b3d41d61f88482a0e70d34245506d819e41b2838c24b073141be36d87b2a0db030c012506b81ee02ba834c34704960a62833c3690739197632e84b6a0cb06540fd50638ede06641e9506184de0f3282fc851077d417647c87b08ac31f042b0505b81ae051282cc1830b19415e4278818a0ab179c2a88604a0a715ac0a9505181f60c3a449c813112515862b0860aa06f174481b504f8812413604581f8a097092c1cd5017887a0ccc80b50498ace16c2823c34d208b1f0c821c40d091541060c1839ca07f01b4012503d8db63b1a81dc08b054540e62e887c5206f179c30346098ba2182281ac7c3091140ce200848aa063040c2d24ec79d8e1eca304c7c70c1140be42182faa0371de41ae901aa05b117c1fa8486a05711743d890299cf20872813c15b040540961d0902388520b8a810c483203f109c171501d8312083a80dc8610f69406619f901788c2122280ac4610629404e3bc87b0a0230d7442c500f82ca081a806c40920170d44245500981fe0c5244cc89911f9401e06982109ce3117c1f48e70a00b117410f87b120070664800c76f07a13ffe134830e9ffb117c1f984869ff71fdc40d4ff98ca63f92743c06b1d0d232633d826485770aec215430d80da0c323f4c7e91192) (q (ReplayFast.packedGroup 6 0xbec32786d70dbe1b7444387390fb214dc0158130907b02e441e82cd047a0e641cf835b0ed6216462e8809233d20f641b883d10b239941ad919f073a1dac62e50718172219443388590ff220e41ad8bbb248a0b32812d025106640942038b450866114461990dd20e23194246832f08ee219473b901318c249c45c4919d1aed41c68128337080e27ec4fb916f0d92493c1369070a2df0ac4220916e8d0b1a143c350dda04a0ac43e48337251d41c636790830ec6471a812c441080e2d1421989fb13ee11445f8902506d2498c9338b89240a205c3fc929520e140ee3b786d70f6940965f88323168a10cc2288c33243640ec8128b89240a39ec4328477091a1b449529298a077101c21992950ff2219c81d50259866486c5f88323080e2d142198451204a40ee23b848d20764372812cc3317e2101c5a2843313f627dc228886510ce39dc3fc902518ca123483786db202616e43d78c61040a1dbc0db80b121b607dc04a808b1ea2009479980aea04b10cc43387f90da24a9410285cd18ba1dac81252a581624a82951c11719214a86125834905c9486e5f88323080e2d1421984510f6e1f2423b886510ce39ec73b87f9240a404c94a8b8918c249640db86d103ee40943b5878918ba3da42da85cd0b8216dc90d851ea53f06b47a852438d7e490a91fd23f10354a763b48253073d399e5e382a701720c8c219840708ee399c43385cd0ff220e462e8bbb059a4a6e3b59278a53310cc40b87f9040a17343688c5d0ed6475294bc6d105c94a560aa81830406173462e52938ec61e8a15cc2b90d794a4689c90d4a10f1dbc8434bbb82aa060c10181ff0b9a02e45dd521b81620812906d20d18662d145f88bc7171210cc153921aa51f1104368916ea43703b490d4afd88e246842198afca51b038c878528b80c601ac0f9528984d20f3a943c6b10f4d47c68f888fea50b02540fd52838dd64a062a38740a007468c801821aa4eb17bc3759274a4ff0254912527d8ff20ca493b527b83060dac9295279847a0e7a93bc86708ed49d608890f0a4e708ec90f4d53a172354c89f5271836e3d52937c5bf0a3949b62339171036a097c17c926b81c60882934c5c71d3d499e23381b507a24724932c2b50855498e22082570ed20e6a90dce7b107e486c42c52618bd643c2902c5e5240946168c282faa4bf1aac3d142eb83660baa92ec0df0415496e05890b4a4b3095c3b4839ea4af1d4c8254eb19d62206a92ac6ad0e71494e0d690529ea304347a852519cfa086a81dc6ad0692092c927903b1e8d493e356834904960a6a7b3c5671ecd49361ad8858a497106c17a83bca493116410e52478ed218fa7c1c10f1f0548960859224a1f7061487d5245847a0e628f6c0ed08b247b2921d0d5248320ec407523f903a210c4329158a47b155c3688738a47712ac28d523985d21cb4170523788821b3c12b82e8a46b05cc0c28024a467202c23b5231836a3d52917ce7d08ed47d6357833d23e93d262218f4896b711342278b5aa45b446c112522b853e48a61e581f897df0c8c1978beea3d3175c8f44fb78852108c7db4a9595aa06a454a52278852108c1cd5225820a0092616c2251d56074a561cac3185a067c5b6522386da1d42402c80510d948861978b42a43f0dac012521d8ba6478a90dc2f90766085a90cc0e30255485e0b98024a42b011c2804fb79d6e3edc215521386460ca45c95211808a3d4a906c44d2419483e40584789a1b34346538d570236330a906c44b17a1482e0928ca6a4130db421552078932126c27b520581da0872901c42b1d6e0ad431f520184ae0b928ffd13d100547f673e8470a3f70d646b251f984aa0b928fbc189042546ae2ea91aaa3eb09a405082a0a3e70ad435e51f190de11d28f7ce911f1147b62f1821ca3d7150c41151e98a8614728f3c44501be0b9a8f2c19903e9478e2548516a03b110c80e51e18352178c10d50258882092c1a49024a3bf11040c480df042547760c1858ea3b706248e651d984a60a8a8ebc0e11ea60adc7ff51d5869245b28e9d1b50621474619e91b50e75473e2558666a39b12a42c751cb8c7e472413a83cea3931dfc3c1863ea38f0cdc82584251d41471629b80790261470e0aa835b0739470637186e70c7d3f061b48fc0a37f110c10751bd814246ee12582a2a373110419b825705620b8a8dbc4c50b6946d637286e90c7d00a627380289d6711847594ec78f763b1a260c4db0981425621a909491eb138447a4f5b80163d6a88bc76b222d41be22d906ea31f0cdc8c751b38bb63a9a8a7c651229d44c61919130a1b715bc86d51a98ace4342893c5e3224d40ae2f2902aa04f10dc813504b8882412a7bdc05b1ef50d9e1198366855f08c4157485b892a216a281c4950a05211e24a8846a34717948d4501388ae404a8cdc5e72345180e2f38602a2d3173c8b44feb80723faa8a3c685228d232603088c8a0a30cec8285007888a401a80ec5d52039455e21f847a9eab17bc8cd48a98cbe455a03ac075115101360268f54a363117473d8e77235946be2319108a35b17948d4821b0ede06642d951ab841e08440548eeca22f0da40c49116a35311743d848f1833223c28d3c2691e9d404e2f09012a34b1dfc3c19122a347151429951a188620ca42384875918621d28cfc5cd21dd46762f28e7b1cee086c1d887b0a337) (ReplayFast.packedGroup 6 0x44011818ea56f118c2434f6f8ede06647b752b5818e02ba959c6eb06254ac634f87a4a55f1b448ae52ad8ada1df4955c76324454aa684186bd0c7d4a9e3db848a9edb11742f28f6d21714a8e0fb83970f451fbe22e87eea5430da41e6529f8bde4a6e112806b044d4a66220818501b2082a94acd3d19860bdc6af528f9ea20882696cd2d1c0e0b9a946c4c5237148fe21482e0a0e341c40e651df8076028a8dcc5eb0a59464e2ea91de99734a8c65c51538016044a2b9c5730b8945062f1845d202606a47b6482588b220921c6c38d085541862f78225253e089a7e1c44104aa06141cc4ea18d620a7a648c06503a502fe05f8c490802324273cc03b05c11fbe158830f1d8a038c36b87ef227d38ae07191409c3f095c8114def904a31926f6c7b7090d376e2318482992332443db8dda992302fc62483451ce232445c480bf189230cc22a8ddb0f8631944128bf11bd711841a28e729bd339e48374ddb817e31246e2c3450915324605f8c49068a118c73947ab85460a6c0338f468c2f019c7e140bf880a11b430b848d08da37a45f8844d0c2e31944fd89f701ce2b6c22080bf07be30cc1b4904b24c61d8c3d584671712209636d92050fdf39e485c47aba4ca18fc8e48271079d12f60e29060817f11b430b8c65065e11e4432883f1bd22fc4226824b13f627dc0738adb0f56110425e8369073206140b980bf00f201fc62986b1053e097c1378f33004a031c05780e30db60c0225ec46d0c2e3194197847910ca39dc6f4824b01ce2b6c61980bf00f201fc62986b1053e3b843e490131b8a38ac25e8e1e817f11b430b8c65065e11e443587f704961eac0fe82bd06ea37ac6f98c911b8a0a541408e2b1bb619243388245104a3c043f788c30d3214f4098812f014a00c405f4deb88da185c3e44de988da185c632832f01ce2b6c1988d5107be20cc6194dbf855a22e266bc5e120dd185e3d584410c2e0ac419b89f713f619a412582e30d923a842128405232605cc1cc46c3866e0ac430c46698d9e46e230cc46919ad185e37987ab08820af4073837515b627dc4fd8bf10646092c1a484050d5a493c15180670c2e0f7c91f8c328c2f36fc6f48649048a20944138f01119e239446186950c2e1864334866d0cd61b0c3ad8efb1be237b46f58def0efe454a936c1991d4d499e3c281c907a149160ce83bea4870664112523f86d209c482583990ec606140b990831e660b8a90dc0df254147de2ea91f6a43306641eb520d8bca200a8e3c0df238b175c28e50af91d216c23d5c7ab065e31943d5831b215e0ac494751ad88960f7c23a50af8f560c8c5f847ab88821144857848d235a0da412583eb07360e640aa8b45086611dc3b5886718ba1fe43d551ad81ce42bc24687c915b630cc1ef84051aed45be0ce8d06a1bb48145c450af880a1104857836913ee27ec931824b0692412c92782710ec6420c31f82b505c542be0738adb18660f7c1a48d50a0e30dac0a48398a04b11e423b8433151a0f7c5914ef3863209e418a4e678db642ba66bc6eb1de52eee212836b1ea2089a57ec6d7251920f62c281fe8f5717341014363a4961eba073cfcf01cd085e0bd844324b9039e2288b450866101c8128bc70652039c1b18217091a11dc43292311cf639dc5c485e52346086c3b7819921a5085e1b1836901ce101c10b8269234e0cf435681ed05410e9e2f58074842f039c1b1846506d240945e38329080e2d142198451074e20244078e7b10761eac2118269234e0cf48b8830f03322e2407182168f5711941b480b913f627dc41e839d07320a943b48763047a46d48e582d10d7e1af21d3c46506d22f1c20389fb13ee43bc8cf85c718ba1dac2c7839d0b1a12c4211856904d20cf48e9436381ce40945e38329168a10cc2288c3306c6123423b886510ce39ec73b87f92026467c6308c5d24e217ac2b391ad17110d8e5a28bc701720ca4203843313f627dc22887ab074e0cf4356929d083e108c1b1880f0ff21fdc43384770f6e2bf43b18395236a0a8c18a807924312bf620387a686c7101c94e86ad067a27ec4fb90ef233e171c62e876b0b1a3c4c2b3856906c51eae5a28bc701720ca4203843313f627dc94a880f0ff21fdc43384770f6e0cf435687a70ed21d8c1cb91b5054647143a043a7978e02e41948407086627ec4fb883d054a0cf4356929d074e203c3fc87f71076219c23b87b70f561d8c8da91d10e821afc29b82d1026208f403c82a28f570e7c1ce823d06da0b4435f91d0874f101c94e86ad067a27ec4fb90ef233e171c62e876b073a16343d1842506da159c1b1c787236a09b418840e7968a40945e380b90652101c219845117e20a9c073836906c6202441b8bbb233e0b3494d8c5c86c739ec41f920524da2e22073c451168a40945f88e67091a2f1c194843318661ab407383631712483490280ed247d039e5e382a7168a02e419484070866114441e80e724864a521b1c451168a399c3db8407083e0d8c1d38c5d07531dac0c1839e874f2f1c1538b45065210cc228919f10121fe4732883f112a2164433915915fa038c1d383a90756335c17d8c610f563a9a1b1c407072a1e9a075d19f18b9039e2288b451cce1edc5e382a701720ca4203843313f227d48388afd107a4a54404880f1cca20fc42c87f7107645641b18365074e435416680e701d6)))) (q (q (ReplayFast.packedGroup 6 0x400c2148d5288330f4c2c983018ede31842f087b485fb0c0420c82fc9f4306f47d0534d8da24bd288fc48d202649c46304871a23e21c29a5c6eb22b9447e88f8470a6931d9c3d35347886e17340b28202a68b112c23a4d5388ba354a8f0c45523c14d0e0d683728cff19fc3c353418ff2080a99fc80d10960e1a82bc1a90bc60efc82b821aa67b0d0423084849d5311c47548388a677212c40c533988c20ccc2424ed39da60e2a99bc7670c7d4cce6c98c7b023e33323afc11f18e11d769068ad88c271d7c309875ca3a710c4167519d873a01241cd513f803e00440704a518bca117410d46a188ba46721b2c45d227d039e35084c709f502fe1b28ee3017e0fbc99940bf86ca4ccc2328369266e31240738adb1712113c05f8bc7065227ec4fb8a5110ca4be413483cf0f061dfc246833d0d5a0a6c1298fb723a529462f28c49089e39ec8bf821b14a23182999d3371892039c56d8b89089e02fc5e38329086230cc1ef933308e14cde200836508c210ec19c848294a30664528533588ea4cce73e920ca6631bac878532f856e0324057532d889611c2995c0b1265542be2f590aea56704449594b81834606745c0532b82aa084a994c6d701c60c4a993c567264b12a4774425b830a096c1cf5323a3e21eca990c2b7015d4c7e11c823706214c267c193088777415c1dd5029a17211742f29028a63b197c36a531b84da0c4a98cc7790f694b7696e87b2a62f0da43b4876323954c5637686ef0c7d4c169828f52a627159c988c5d309521622986ce77261a1b5c85c530d88aa39ec73b913f076e038c9868858a61f39dc85c530d854a0c52985c1c5037e0092984c313222a09cc01253078ba63a121dbc4570bca468c1db821aa60b010c022839e86cb10141b24ff586b63fd2948d29125f143ee2eb844321f54c0e2b785c4a60339ac97c52ff8762079297cc43108ed4b4612f83cca42f206486ec04f03cd435680e84430bae3f3c44f8f5b242d0d965f8836521aa1edc86e92f90f92118c221848306364b4415385ef044a089c071810713ee27ec632845b0db60bfc42188fb19ae318444f911aa42f485c8df52f9a1ba43541b2844313ee27ec2f787c31892039c80e85d70a8e227c7ad91bf25f205cc7a8802500e614ba97dc75302aa439a933c46724cd3d263b58f4883131dac2ea8188a5f305cc7a88222a1bb43543db90dd17e237be22d8def17110ed61da82f8a1bb43543db80bf25f2461497d8b5b178e10c423b88651cf643745f852fd81c61b5c93052fba5f23122801c5e508ba400a969d2d3178d400e73d8e7720054be63e190d4a5ef1c848af52f18732198c1ce515988ce0f3a86ad2f721aa045405f9185242645625ddc5ef1775484e35687a6a1ab02fc97b9185022a45641b290d5088627dc4fd85d7113e484c10752cd8a8e14cc37192cca42705cc97844bd88ce12f286ac0bf25ee461408a8b8922b202fc97b8bf108b60d945e380ed0886481486a80b122c543561539185102e206c41c87f7108604b417f85370dae435492a5185a42646145ed50d58d7e435462452f7a1420d9422192b7017e399e5e38bf11712319418f82a708b603b4733418983123a12733ce6724094b4e18f8bf083c7206402781e2a4830a6c15180671df53fee7fd812aa30b0c8c18f8bae9e1f39dc8d14c2da4820b4a1b2c365168922e612f83ce916b197c765483788b620fc8c24365817e045445a846d2426456445c80bf259e22d49098bf108da039c2268433017e2f1c15388371cf627ec4fb8375022a481442c8b8906b617bc969841f044e4a6c11280e3020e0d9487780eb03fe171c7ec81550a8e30b41cf8eab1cc63c3c0228518a5eb151c78a48b5916a312293cc06b039920de21c8809106e07fc93c82cca5a710e41cd839d047a0554969436388a639dc426836310b14bce0bb839ca5a74b4c0ff527982aa49e2975c6ab0f4d4b2e15384390faa205c86e48b991722d1289ace0700123d4a45cc115259602fc5e38bf1063e22e489a915986b2272e3e4848d1ac922e605c843906ea0d943b580ea86cb116c153831f1012203c3fc8e65107e21643fb883b10ce0bfc17c823302560b4c16686df0dba0154327802b049220847478f8906ca45644e588b8a26b038c96592f317e203b45c485ef044e107c2128e9b0ed644d411a800f1a160e6289ac0e317e203b45c485ef0a8e44d497552f381ce3122978cf5125d54bbe22d86db05fd4bb62318226a5c3174c28b52d78a7a04c2965cb45116b02fc5f892cb25ae4b4415380b918ca116c36d88b505fe20fc84c48b5916a4b82975c5ef25d243c245ac46311694ba63b4876323814b9e2f790f0a5974b2c97052e3a5c63182972c5ed039208a2971cf9118654b2e23192caa5c32fc405f845b25a20c7c8608b45259e2e2463280ed227e39ec84c52df8bde32f245ac0e311694b7673288fca5b739dc66b509988721fcc4048837025a467c87790990a6e14f462e85c70d7e478c62952d984be0be296bc327063e2f1296ac6ad0e854b4e92082cca5a302fc5e352cf978e02e45a252cd8a8e14cc373863f2246198428b52cb88761f0c24352c9880a412a963c80b08e94b162b285058bc61412961c2b106620b8a95ec5cd25794b060d98e9aa57f173421992bd82ba080a80fd01f09094aee0ae90e69cf3110412a8e78a573) (ReplayFast.packedGroup 6 0xa241a48c17085e2d146198adb097e0d740ad847110ce1fe442492d285130c8c24689cb0646409443280eb057a2d1405f8433182e02fc25f8d77052209fc1448293190a353c69d8db1045e0154338802b0c92363c4108f011d1e230c7c4869906ba0d8c03f88590ee624c46df4dffa6be312220cc6d10a8e1d0a0d5c80b268d017e20c935f00be06ac5f842fd87c24b1c81341ab8f92116c0d582fc8f5f093404a82a285fb1edc1fc80bf05fa06d46ff8b45182e312421b847710ca219c73b87f90f661ebc9a385d90bc21dbc62e8e9318c137fe35680eb0dae34762a38fc685fb02fc25f8d5080bf10641fc935f01d6017c5f883f90d5a0bf40da846713f627dc6ff87431a3a1cea6ffc6c90d9e47243d24d1d8a4e08823ffc7850f490bf617e80bf097f305c56d83e118910bf66a881ab8646312202fc467074a4d7c7f981b517e24d7c7f981d9091a08548668d1d18ca1b6c70c822101c614ac2938dff1c12017c29e887f05fa210c47d8cd7097e1ffc0d550cd97de0c9c6234ff3891a02fc4e58d7717de43341938bda88332fc405f8c1726be116c0758349091a0fe45a2831b08ce10dc62484191fe543368668c149dbf118c76f536188360d6c9b04ed382ca3b4a9b3c24d01ba0b929afd35f01d53afe2318ebea6bf0d14231843d1e754d460d1935aa5cb0dbc1e8441988b620fc73b8c6526a20c9c36d92e50392038c20c825f05f94d466328cd718c14b4e0ff8387016208f494b51e5a3ca086a967c19f03cd49fe73d8e7706ca42e4071927ea59700ec0fb50df8536437c150527f8dae0c628ebc29503f5433662383e115b14276230909ca133151c39c4eb388be3a061f884849c5714dc35f925493eb10841e848359cee41ba180c37f06f220d416642a9886a0c02096c45b08ae2f42075c12d259e2d145e38b89055203ac62489f517e24b3c5e38c4906520cf4653844f017e305c08a86ad1c5630cc1ed91a11aa221942078e7b241a2b6a715c26907f20a8401d91d693eb2e2419480bf13ea305a075cbc7168a4b3c740846106a62e247fa8c330f8603ac1b2920d1c562b6c2118409267903ae05f8c17087227ec4fb88170ff203ac0ff815b15b610243568eb29d032f1c05f8c1717122fc496989f588b20a9c21c92052596205c3fc883903fe23261be82cc855304b45c482a9119231242278bc718ca0cb45a28439091a179423b8e8110ca219c0718e7b1cee1fe410d91a3217203ac0cc876f0dae3f6463081a9186609a475d48c9822a2f1c632832d17124b3c5f8835901da329c89a8cc2855304b45c48b45259e2f1c632909917e20ce4230832d087202fc60b8ff518660aa48a0930d18c21fcc40480eb03fe174c2b3815502b62b6c2048ee9264a16340268c530a7a04c403c82a310631e5470842a9978e42645f88ff5186602fc60b835d08ba179419c8461087227e44fa87b70816121421190cd102e20643fc87d5109e1f7407590ef03fe0aa42dd815702c23f6463081a90ef216841e0806110622322866c45d0bca27ec4fb836523c2086c0718c6103320c5436b86ef0dda43343b7877d0f6a18fc47b86a90ff21e9c3b380eaa19b17ac3d285b30d5215b498a4ff588ba179419c846104d20fc47fa90cd103a1edc47e84850842108c1e7903b0621426619680ed26a24262935c353223d3ace3d387610ece46d48e88eb304da448a88fc7b70c19437635882a0a19b1194134833907e23fd440e88fd234642e43b786d721993fd61f8833908ba17941b2821b01c6066417dc2fb1ffd212e2e987531d0921061a987f58f86183217dc429234d04b617d92cf168a2f1c096911e8c334374406412d989210e405f8c1708a204b4619835d07b6212c4328859054a0a9c5f8833d0c3104b6624846708a20ca421c89fb13ee02fc60b86ad07f249ac23b91a10f6e0f8456d81b5025a2fc419e91a704d24494214836f24fe0c3a096c0bf182e0a9c096883926be1f52096c2a7036a119c3fa88410442038c17f812d05f21b5c29b825f0e7245c435f8ff4a4d70fe42338439017e305c433886b0ff21fdc0ff815502b62b6c0da81f700f249ac095511f978e0bec5a292cf223d4d960da90d2a23f31946248329087202fc60b848d08a24be443288671cee1fe487781ff0b72056c8378adb17e248c488f8c329d47010c751535d86de469a425c44b23410afe404880d10b2212c15f535987e2122a17dcb45259e02fc17d8c3326b21f0c632935d1dc62fc29aecc17086e4d745e3535988164d949b3935917e14d9e5e380bf182e10dc9aec2a726ba46bc630901b88a61b6c2f0901aa6bb114c5e382a7182e0d7421b8adb02b620440ff42fb881602fc60b8b45086e2f1c96793670f6e1f0c632832d05f62fc419c826926c64d743b7878f0f0a2b6c14d82a118c2056c11e80790bc207fc404880f1cee1fdc41d87ad02621bdc168536788162f1c9ac8bf125a60bec9b2d0a118c90c06404880f10b220ec9af42fb854e02fc60b843708c61b6c17d8809213207fc071815b221a2b6a17dc45b1cee20fc42c82fb06b6097c9338301079d4d8e134833908c639d286fc03f21bd4d861e7825f05f54d7e20d837705994d760da8f8aa6b7115c3bc8f3d20254d6619c848a8fb7055c0b087daa6af1d4c3cf535586e24d4e3b08f3686070c0c7bc53519cf60d929a7ce7b1cee)) (q (ReplayFast.packedGroup 6 0xdac7ed411d8ebe04740908c788ecb1d9479b53b18016002408952038882480a9d7c1fb03f205bc0eb53ad8b96172459e48f59ab2364c6a38d9f199a23d46be53ab8ff208129d4c2370531319e08e811918cd4e9e21984311601355e6628d6b023632a2656cd57274e32b408b8c78a74f046c08f8c66a74b205410d4d579996327c0928c688ebf330c3af8d5685ab177c16a821aa747113c73f53a18bb617e29cfc17f02de3d42014ccaf1b3e364c6d18d471b4231ec321805500514a8611a82791cc64a82517ca27145d4e769ce8cad024631e29cec1270252319a905cd57241631c29cdc4311321487e2218eb7243e10aa9ccc2f305de352a5abc8630bf528be5a68b57063e28ba8e3c6d10a8e471a8b1c06b00c607da514c0d522c5289e5148b490646289a514c31d065228a29cbc5df089e4e562fd881504394e4e89e821ca7231164896538f889a4be45aa538d9bce37641788e24a717177c22790f8a713218c2fe538788622912274c07f0a7613a29c2c5db0b354e0e9a38f8123c14e06080910aa6ff00540048194843f178c0d4821ea66f1d8499b537d81ae152478a537b88ce45ea15fc165057e4d1a9bcc45922fd4dde0c88ceea6eb3bac0fd533f82ca4cfc9a3537388ba06749b94e8188163a028bcc5ef08c645e2740ce8109154dce1dd920c890f1d4c2434e8186a2017c53f4ac386ba3dba54ac43f1d01282654a8ac2909f11544274829905228228d4c5d523513cae4e58f2b0c7d454e031915301453de61fc82691ef23ffa9b8c65f04b949e60388efa99c7013412e865f0a2d2e069b69278952b2e0454a42bb80360dbc15d43c581b205e4105414f878a053a65cccb919c521c62258870a6df329c638811719854db600d801502253cae795801f02254dae295852709ed1d36330876c86e7097402481fa829f053c3a68372a6d30d7482bc45520ad403e21b900ea6bb103c0fc500f8b9a403a6e2c4091b894b462eb817925a1490e0d7935ca45b17bc921501b8ed64102180c2a720350aa62f6922c840f0aa41808206a4bb111492e535f88c63f4220cc45708314d3e0769182a40b116c90253358bda3a4a991c465269d078e0f1821a951b0d74546438b885e0e2a98cc5eb2361017e02f846d091a36a2968c0db04194b062178431173d49161b78e18a4433b8c5c44f9583923d52117c22f1f2a098a8f3cbcb07b62f42149c293182d479683a876c9ccf1df473350b38ada171283ac77d0ada16ba808c7530f393f963be87812105399e3c091228e973d4496080248d171a2c3a5405f80be3b4c624484f9032213c7334f6f854e10d43ea4f3b8da2479a769c3530c19399e1ae83dd248938661fc91a6890f05541c5405f80be121c70c8c489c531194134845d0bca469c7b783ce9c33102c6e2805f087e427473348b9902e206c3ea884306b622e417c4dff8e921db2243cc49087e118c2058486877b09341de4def87b647f260ac26907ee45c25b9c3f9079d21c61ed887095db093c14d4ad5881e1ab41504a8d886e3b4c9a349cb803a005c089496b88360d6c96882f88ebb01e40f943bf87ba0efa3a7c453202112fe21b815b267e409a1dec0dd05c10e263a7856f06e503ae3db901680bf03ac02f8e191c5241d419880bf07120f641fc840f077a12fc5468b16897f02fc60b8331056210dc6198457189211d443288670ff237bc5c480b122d6354a1dec9cb077a488459643bd96e6117405f8c15086e3124619832f08ea39f43ae438981d6017c70c8e2920ea02fc8598c17168a03ac4b583bd047a0e24624829308a210dc23a886510ce39ec4248c3306ba0e1c0aa8b890bca47921c4c0bf182e02fc25f8389151b2bb45968b23151a212e22e842f26690e2605f84bf086e30cc22b835d189211d443288671cee1fe44248f3b202637fc1c4815502b6212c56a43bd81d625ac19886ad017e0a6c12f8c17168a1bcc624829308a210dc07582bd1aa235bc69484750c922194433884d0ff230cc1ae83bd0eee1a544618f01045a3f940b081fea5a7117499a496b86621ab4897826908ca3fcc5c3829b231e1b944b5824f0c7e4724866c371079d42ce83a8331017e1f244e58d77182a2dcc5c38c3307b631225c3c33104d211943f74b7396e60cbc5c34c1597f60cbc60a5075891a1ab437587b706621b4439d50258b7e14ca7f9c33104d211947624f8f88a24c8a2b8c5710ea13cf622b84190ef2068c79e48f988ae23e41e04f3b90920d7425f83869d533e3c14c4e299dc6017a6a9ce7b1cee354a70cc05f11c203aa6ffd34718b937be21b81ff02b62b6a6dfc6d70f5924c6358914c91c3118421e83311e7519b622f90748833178498c405f97e202fc60b841900be03ac5ad842f064619b41a486ad171203b490286d1198639ec09688650f6e11da336c46d091a37ba20cc05f01d62fc4624841908160d1445f8dee8833102c1a292a685130fe421e8345216504b63a185270e75017e5f8805f025a4d7c6ff82890f922d1435680eb06920c8c05f8419081e305c1918c3307b6379a20cc6f31ab6305c3db843308ee219c3fc84bf268e35443cb87911ac2358c32287450cda1a5447088c286c70d741ed8ea885231fe49a342899bfe017c096935f01d60a2414883490d5a1062149c3db18650a4605f8c17091a103c61983db1c510a2619180eb017e) (q (ReplayFast.packedGroup 6 0x137c6fa50f990de11e287bc3f126c543962079286a1a3101492750bd8baa434284bc3f723e940fe3b591daa00b10cc955421f88aa087a741c3f72485398e21f92b69c3f05c49294c9f8886445a5e7c035229d24a621b911c8caf042499042b98dda0ae2261c0610985169622e85a48ae317948024529a63e40fa1e5c5e521ed0f1e0358e62872f01cc85e439588ae2f3a1c7c433254100a62028028815710e49d58816805300a4055834f21c90c3632b8e1e815702ac39087191f320a848ec82a304a20e3c186802901ee03f408086eb0e2a1b5c2aa87b7072e444c2e38394872f0da437192e9239247042b88024872b015c22e845b12b90e3e84b80aa80af177402b85f8815700a41aa80290aaa05140558e830e4a1b1c36685130a0214a415040ab805215540a280b10a6203f4081810101c63d0c3e183cb0f6e4e4439280ab0a26035429685c30bb23ed415182a1275a08dc1c787a30d1a3d1c64f836921f10e3e11b838f072e0e54215846b078e09c47af8c9f12524e2c48e53918052155474148a3893608dc451536f9926138464c53338b962562954c43904090f2e20392a90e321c8437582a107960a8a982c7f90b0d4bce20f83d0a12f1c8484b52a980520d5495452ab88722eca954c0290aaa1ab456a908f0e7a4aa408183cb880e07ec0fc839707961e8a87cc5f9115a1fe487c842d040a256287cc5f9115a1fe4215839d0892055487c8201127d4aa69548530a12f425c01452a9827e3f54289850100e90ea620383a8a5434b1c1024c7982de31e294ec0ed27214a4e227917e9e9b01c47a64edd889e3b72924c0750a61491e07692489bfb17ac2d84c9fa24646949554c698b8614d2633c07309a12226009800901c104862ef88090ff239ec456821d024217ea014c5470051048e9b78c6718d2048c64f402980521bcc3568c7b1b26367c27393331b2622246cf475fa282309a094cfd509a104763af811d18d204a46654df99bf213646fe52118ed2095c3334c8d8c7e0ad49544c8988661f42643cc8d190e135c644516d8c4a13428b3c43904053c4e78985dd16af2d5c47e5133a2ea17ea895c5dd0fa13cde2ee919708a2015a789c5dd2101368e212841f07351c7e7708f9100e915062fe860108f114460a6818e805300a439085410e321442184c23506111506014871f0e2a368c80e85409b47101401487210e3e1c6438a8f131b460a8a789c52b0e3e1c6427f4611861a0a822a0c5d325c212cc7a9912a8317114403d40298316101401487250e5a46ea014c0290ed647540c5c54703160cf420280290ed6062c80e93050ba6147439282ed0de615046ac4529846e18420c5c0290ed6101480e930503161cb497a418b880a00a43b5818b203a4c142e985190a3a126439289cb0ed63c4c8d291670a513cbe21d8f2e9777172c51247318b962cda0c5c405005217bc3b58731031644cc39b872b22d9062e2208f3707360e7c11d818b17753cde220810d020e08d412a8f5124e64bca398c029021a04442f784051e6e1cdc39882a127663c4a79bc0290ed6101480e9305021a041c2f7913310463cdc29651f7888647da6c5c56b1b1543f603f81e88ecb0db43b24e2f89ca38ba014c029069200a420290e58d5a46ea322d235041d161e2198204861308e417140298052191420383090e5a1ccc39b8da321ca101c0fd81f902fe3d4c28d91610b0e3d0c2d687a2a1cb110c2eb90fd21c945460bd81faa0bb17244f44e838d5a1cf2322c0290a8e0c243968733080a3a0c19e86449b471fac9dc92110a3519169b693b10c8a01b470381130a363d6c25b818f2539191614f86451b453a0e2f78111021a44cc2968f9921aa368c770911100e9368e741829f1ea61a3e3f5851a861300a42a3905d080a1ab439e86cd0d8e4ea415082a300da0c2412887eb0c223d0c7e28e071ea60c2c221838d237d184624d868f00ea4ab431f45419b2631ec6d18d9f0252139c3088540a0bb151c2f7852d080a1ab49d482a105461a3c128915098f315bc63c4af9a0ba2be41918af2a0bb0ca418f8b0291471a3c89146458fd64ee2294cd931ab231ec6d18d471b4a367c02a84e70c8a228a014c6af00520d24288c24b080a0a8a014c6af0a9a00a427f43c98b9231021e0c45720ba0f02056ce7d25f100a6288833d0e5a1abc2a68405098a131c037852909361404014908903f205fc0568ee1275e0a7c083823505d502b620281f9197a4a4c4e5830907961af43d18763248d00a6202806f0a52126c0568ee11d060a7c11a8ee100de126c86a8f53005102b62028369252608dc13c83c90f461d8c3b4863f0d7a108c056842706120e641e8804b26150f261b4878907960f241cd839f044a110c025936d031d4a4e2028e83053e08d412992a10d7a18fc8e49292a543109c05692a08a231abc2a684ff0d5e101415182532752153439e8529098e14428a8c529093601b40888f5122a206fc77045118936140428886c722461a2c949539d88be118477051778bba45da905d39d241515ce1b5857287431e5c1d0457386da15ca9ddc44324e60e741cd823524694ee62eb8516a76f0d540a153b583320b527ccc2351f314ece34683cb22a14ea611a93a89fb73f6c484831d120d3f6e194832312f13e1606880249b170dac6c54f378ba63f6428c88ef09a212cc2b58f8498f3) (ReplayFast.packedGroup 6 0x374695093469b9f4f8c1f24dcd88aa06a4962494b8b9617244a5471b89321c6c38993b89b97180423a4dc98b9622926e3c15f2789370e40a85f69b8327d47594dbd88b247d26dbc1a32799355622c934e9a47119c0da8fe89a071dac8ee4ce987f20a6a673d3471127224c2be467b89321b4433d4ce586ae41e2670c0d523ed336e2a481449977175c06a821298fb0fa47de494d887625324f4c5d720f9273e26c8c7c931b02740fd480b9016080a4a6c36907d20e7248dc4632155239644d85fc91b327a40ae893a919b116c02b482f923625340cf893e904f36946b68705870234c2362c1990ede16d2247c543091e4ee233dc5d701be147a33cc5dd27a119de0ae92aa8c9b173c2a28d548c3b0f942e7854a8a4f0ccc76b448f9cd21b52237c76d0f4d0f9601c89de85071034850426588c63fc2122c3ff1e5d08be241842705c104e62308f18826b447477d406186ae411201cc4991afa4fec01c84d51b2500e69fd93f1093219dc9ff828f050e0a5c24780391c3637647118dc319ce4f4c030882119c23a3c78b81348073123c11793f127fe0a5c14782950cee4fec09c80391b923744382846f048a1c6c46c8dca848b122c4e74039a7f604e4030848f045e19dc24c80391c76394c67393d3104233a47478f171cad00e6247822f27e24ffc14b828f052a19dc2378039058e1c1435689cf1e4e263201cc48f08de4fec09c806100724fc49ff867709a6006400884991c6a1e2c6db8679075e20b44178f011a0a3fe41f28cbb03b2500a09cc48f045e4fc49ff82870cee377c6f2870508de0a5c14a848b0d5a273a01cc48f045e4fc49ff8297050e0a3c33b8499007237746ec8dbd1bbe37846f2864d0702091438288270d8a239430e875a8073123c11793f127fe0a5c14382950cee4fec030867b027220b47bd803904c904e614b828f09323c041228dd102720a0a122cce50a4e19441638ce7048a0e0470d42839b921c1450041399e021264379871b02720a0c46c8dc885073c0467282830a4f38d49d78e2285073c046728651119a0b1c7c341399c6e372c6738e4e80734fec33d848f1ef6018478b93f127fe0a5c35693c30072338409ac5271c4900e69fd867b091e3dec0308f17045e4fc49ff8297051e19dc2698019002212642378283026a028c01c8cdb0a4e372a01cc1d902720f9c42a8f0119ca19447f6824500720b1c71a4ce59c72339c728413986fe0e0468181ed1a4504d609a813919ca1c144e7448fa7e24ffc14a8d58845f4fc49ff8297050e0a3c14a93fb09321e543c7822f1bee379c6e08dd51c1a383c01c80611d2108be9ff878f0f2a4fc414b8287051e0a5433b93fb0932378c33d93ab00c24ecc132882d1e0208bc6e38e1b1c72193c9de422fa7e24ffc14a8287052e1e3c9fd8677051e1e546f1867b27560184132882d1e0212649d9848f0c9a339c66d8dc31b9a373c3a283af0a4e08bc6e54ce7858e4522132cf1704ca339c33c938d0a4e3382673ce550a4e339a9d9ce351b9236dc7118e5100723a467488678a7574fec33b93f127fe0a3c14382970f2a1e3c6f1867b09323dec4168f0127564ecc71a53aba7f619dc9f893ff051e0a1c14b87950f1e378c33d8f7b105a3c0424c93d50c9e0b1c12293d32756386a9ead3f127fe0a3c69853d3858e4f526f1c4991bba37646de8ddf1bc2378c329803927a60e043a293f6a80704dc05153fd8e061a52393c5bf041d19de9fe86770e4e367a33bc50b093a4ff42e285e71b3e4fcc33b54018f9236a29ffcd9f27fb12649fd84d71af94fee24d8d86a7f33e6c2bd53f7904e23943ad53f580563fb249ac7b912691b163268039058e1b149e949e38f7228024f0c9e30f7227829f9ca010f7227ea9f8c49b09324fbe6be8d8709b231ea9f6ca010a7e245a8f7c469044d19de24d8d870cee36a2748ce911fd919de9f684d927861e543cd8c7b1b4a369c6b68677051e0a1c6988d47007201841d791ef1fd94fb624c8d7ca7d7126c24c93eb1af2136c6bf53eb89aa13846c453e982ba33da9f3c23104661f5299ec43b26794f962a793e0a7c7126c24c86b1014213f29f0c49b0bde040429753df887612229eec45108e9481e2ab9206a42b3e7c79548298076485201bc0370ca620a4253509b8c921a5a6fac43f2135321e6fa8c86a7b710fc8d553d99b3e364c26d8d86a7af1aac90350b1a3461794858468b89361a2a042c4e501093e5e74a8f9685e31e042d7422f85e21acc11753d58cf63dec7489148a7a70b1c6c753d18f7a420299ec7c308024cf29e7c43f04153e963388fa4a79b057430c92bca79710f41a68488a76f026c9db53c98db601ea9e3c44f0bbe1f429e2c19d10060f7490b53c38f1e36a272bc5271cad35066a08f7ea783035428d53bf8da24df29dec381058e09129d9cdc91c4639449d7c0391fd94eae1c08e38a46748cc72f53918ba6147a9b1c7b918a54c862ef87b925d317ec02991a2a2671774899501f8ba6162209cc13909153c9e21e901e8c273c9c30952ab84024a8644d85f68553118c1545253833a115416a524f881a1f0c97552439f02086a8fad0271f0245fa8edc35d26a1152e2a58d54a29f0cac97c504186d20fb4820511d868a10f47df4473865611ca88bc6010bf92186153886120dd444e21b8202825304a42984df988b645da6facdf909ca))))) (q (q (q (ReplayFast.packedGroup 6 0x277e1ed934493af19343e449c987be4b4a4d3c655132b1c9436a4975814600f4109495985ee016c7d24953807a01940f680a2829b0534755841f041d048622784330b9608143fc812124ed24ee1f08dd88403057410049178a3a459428c48dd865e14fc3e8467b80220b9c17180a91ddd18c621484230731187600880c51f09150600880cd11b9127663981db19e1126e008865f1e4512660068f74891f0fb47f0403986360f64991402386524be2008cdcf0021007e1b490028023007c008861d1c7227ea008c01118f9006629f832f0a81004600f89d70072245c2288011132a0ca497c886d10c617f429b853f0a763894500401180220c8c00c848f134e008c7f9893b0bba22ac73b93d10ede39ec4e4849b093a404c40189f31e7e25d200cc63112b100460088631134e256449d801910da218c247ce530bf900660118e5b1fe62722008c4510bba004482e9333091e19ec06f8e0d0a6e280435f903c8023114401c849b0032004424c919700ae22ac36d8e7b140248144ba89530146277c3568349190d37762e591970c021762318c01f0c62275a4dcc53f0bf918c631885cb16ae3772318c0390b9618c421989171276114417e89b90ed611442ee84330b96441442b8995065e2804727c6d123a9392e7d888ac862b0ac419a83149bd310bc6f446c59cf639dc72e86c527a137a61f084749bcb0fbc8014dc188d240225abc89b232d278e9c58f6305e6015a4cec53912bb2d5c83747f58bda393a318c01f13ad00e601c8c7d0c62277c24d80230a9e14c408180e3003e38e42ee8de927ae2802318d3e513bd176621993dc826b1edc821401f803e18c41a5861d13f6008c77489e31e2e17742ec81351c961fd2490c0e31b811fd66f28de88bb3176478b87f50c3a27ec77485dd0bf622ac73b89e30c62007c011892120de40c44ae49218bb23c5c3fa861d13f617742fd88ab1cee278c4ce906f124126762ec87f50c3a27ec4f185a5003d248673d849b124211741e5917f0bd626723fac631003e18744fd85c70b96401c4ac45d98fea28042ec8f178fea18749f945d98c62126c01185370a62040c071852d0bb23ba46f4c975134e37a41b24ee9a2f218c631889169daf1ee49e44ea588ba43fc8bf4631803e39a44f1801f11c218c24f1c7f5140118c630e89fb0a7e1fd44f193330c62269a748c5cb1caf1ee43184e55887a0d1475f4e538a6e123a31dc45f0c750fa61f48f109ca31774837463188b64f2209ac01f087a3b2400f8631003204d2725c46106663b1271ec43d1d9137960718023134e37069cc929493d7118c9e547f5803e0d343fa496f81a60b824a9c023093617bc2a6852c92970d4c759486182aa080a417c439257918ee1f48fe88c6f0ce46f0462988ba45fa27dc3530816423200fc0391b82007a244c7c30d561e921f2c45b10c1044e19c90428157040c189401f893612641f2801f0156027427c40ab905e008c24c849b015644fc7e240ab87ca007c314863b093212742eb90bd1d3e252a00fc9950046126c24c8fc51bca0f94055802309363d0c24c85170a623e7c1f280190022007c0708113087e118424486368157126c011853101c64a347cf8499016218744fd909f026613ec49d86ab13d625bc4a991270b9602aa6f2c6f30c6f18dc31484991bca008c24d8f42905f18dc3148499105d38d635687409c6311841a084829c4710fc7df4489a40e1c9439484889b83150c4ef4023804631f630e89fa92971db4927493f8f8637d2476c3f300a123663e193ca90f31edc80547ada3fa4a4a38dc43b18f919be2ee87ac8be7115c03d441184ba0a8a011c023082249ac71c44118be6008c379849b0932104438d887927721c5433744118be61b5c24c85dd10f225642e5807b0bf6104422e8457115a25d44e487f9040a080c05885190b7e174c65e88d88cdf38c471e8e4b1296191c33788ed1f9223040008f9690f3151c01145f3893214dc71a85172772146c2f98dc11fba388c29b86d709364f8443c893f01c640a2711cdc10162171c29b86d727c2388a727c0ff23dd38ee1a6843d1d7d370629b8023122e14ec71245f3893214dc71a851b2772008c008801f0f6e17cc0708e39069a245c3eb853b13bd17ce24c85371c6a3f742f987b70a3602c49dc80230dae38e41ab895927c2370271cc7bd13ad38d601187130a6e4fac712d3d713bd37062e58e23132a25d422e87bd0872275c1029043101224ec73d8e77241a086c3da89c903321dbc22f83f51b81388e4ba90b911ee26543fc92a89c1f113c8a74e0d89324e426f3c44d08ed379636a8516905f20bc6f24de38f72117402b49e19fee3c6c131494b893612647188e3d09ae392a49ac1550162080248ec43f1d91123e24c85d701be146209cc3330271008e01183e50c6e18a424c848e905f1b549dc40238c6e18c437880390dae277c771861d13f6126c0118019093212742a184f909ee379c081809d229621e42ec85eb1bc6073c774894b123a24d44f08d0f27d220ba48ec0230032073c24c849b09ee18744fd85f9115639dc48e8f5f0f3636a248ed0b91239379e9f98de513f6379c9f68d9c9bcf1f243cd80509bcb18dc3148499227e1b5428d4de38046004424c849d25723ed40c64de1887e120a6efc44f08663a926eec8d91cbd37669498e7d225137562e58433278d) (ReplayFast.packedGroup 6 0xce7ed82ef133500c64be891f02b62502001c031022a049410a89cb000602e401980b1001e005c1fc8cc51aae045c0768c731286150c64180a2824b25c42f78cbd000602e405889550c7218ac2eb87f10982160c28c851f0a8e1b52018c00300663b8c092803112e1049611a833907e2190c164403193a610c4194844f08e2219473d844f0476179410d81991c31000e1fc8033022a000c4bc803108ce256c4e580ed198900c60018237006634fc11a8d290c7218ac11d83a5079e0f3401888211e023a3c4618f7f1ad216b411686d5024908b626986f30d5e31f46b740318062363c11686511ade1e2c6ba4003846a00cc69482371a7e18e4315823b074a0bb423291a7079e000c4168f01048e193c6b840039efe098c1308d690ce2000c2d68d6f09e231ca327c6d5046e08e419e912f0e260c42321c6390c560ce48978995091513d60508ea0806700cc4c8412592f2262c26986390c6608dc11a83a50d621bc436d8db31a6e352c6d6864f0ce2375c34c4033824a00cc11a8115001e005c27a80a31b420b2c637893700fe276a164c2c91a6a0b146ae42c985960b2469344f5817202c48f48954898724dc4da83e113a5130600780210bae3a72019c12507b2130427a823704760f3431c862b0986190c36a8115001e005c051853707b218e4319862b046e18f411a86f30d5e44bc19e87170e5a367c3358d25197e19c490a803309de34aa335c4d30a6e02dc05886490cd6230c78082491fda350c1ba86748cd71a5c384866b1b7519d6315800f004218f441181930eda33ea321c12507b2130411b823b079a130c29b80b10c7218ac90587050da9130e1ec80b10986190c33a920b0e0b1ca47cc467587b208dc11a872f0531190e31c862b0da9130e05b81150c7218ac007801701461b5426983d9046e005c01082350de61abc897872f1a8a34bc6ca86490ce23f246bd84c309de361227ac3d9016204540078017046a038c08d8119022e190c27a86bf0e0a028c3578675225e1cbc697470598e21cbc65646438c7218ac36a84f5846a36841658d30898302c408a8237001e005c11a841f08be119c23289cb0982046c08c81170c860d6414c912f1a1a13d40514643846e003c00b82350de61c146938d2518de34bc14a80a30e5e1c8c69984d31a6a190c69b4705859608dc0078017046a19d405193a90e0a0a7a33ac6f3046e134c357912f0cea35246d58d970c9225643918db28ceb1bcc39787171a8a36544f98d988983119c23289cb08be08dc0078017046a32fc66082cb058a3344661835918fe1cbc38b8f99199e332c66980a30c9219d42608cc709de3322092c0b9024a255263fc45f08ca272c1ac872919a11c1663f8eb70e52117c2328358824b0f640588235216a049438289b4990708dc11d85d70fe208440f6841f0799049605890b50c5618f486c876d0c7208dc11d82351a720b2c1628db51ac21b542eb87f10e5e08446cd841f024a0f340f68c82a58b117c21f8eb6877f0d741df52b987b64da2546c3db15194aae04a824d05314a861348f10a29717ac262914aa27b44f410d528f86d20fb41ce522f889e0c8c9179246a4fb152428e52738a7617f291ac19f05a9489636b807aa43f040474d521788d203fc110520f8dae14c2903c7c91ac9480e857853103321b5c7b651ef88c20ce473951dd8ff604ba8e8c5ef2397089c94d8f22a393176c8504637881618da8e0c01b002a40a28dac6010bf146ae2e59196a34b177c9234c2d817230b48875165886602e493e92a8a2b70f8468a51498f7a37a23f4c7bd0fd13e6e2628dfc8afb15942fb8f9b0af9126e158830f1d6a126c170513f8562031c08480aea24f101c0fa4f6b8866202c2ec480583d6201423a4c25895230926ebc8c311823c047478d8f00023e2268ac44f19cf485c10d48939126080a473c09b03f51fa622891768ef717340b28ce685bb067c96242d985b20b7421546479fda1d1441088e70ef50eb61d883ad1bad0ebe68d83af1a29023604b808d004902164748f6a81071e140de85b480ab191c02a87e9010900b601684e300aa020a891c0a90086004288ec2270c5f107c108462d8c5a0fbc1b4862f0c4a3bb288dc329241e43ba86ac2b11d8a107c17150ab8d6e1a1c31f4e618256398410250a18b9217e284dc7c11c6942362f2907ca10712b406d85189f4715147d1507d88ba39ec73b83650f66038c36b919aa0db15942ed859ca0c306bc0dc861ca0bb177c9d285f69d0f1efc16a401180223a1a81ec01127b50aa600882a88c8b0044322502980224eea804c011240532360088c8c9ff300449394ff180224e7a7f2c01126e93f76008921e9f8b004491a4fbd80224cda7dbc01126151d2e008874a85d700441754e678022399a7dac0111fc93ec600893089f4b004498b4f9780224c527c3c01125993e1600890d49f0700448e04f7b80224a3a7bac01120c13d460088f829e7f00447a84f3380224892793c0111f6d3c8e00891aa8a5300442944f1b8022469278cc0111e453c5e008915a9ddf00448414eed8022472a775c01123693ba600891d09d5700448e44e538022446a71cc0111dd5389600891229c1b00447764dcf802241b21e3c011078d321e0088f328c7f004431f40258022009263ec671213528061a1831293f70fbc78846438c8625624f9c64912b1)) (q (ReplayFast.packedGroup 6 0x13449ec89d9125626b48ed89be8bd31ab42f486468c27184c6b047058f2a1e5c897461389860084007818d19de09842ba82351a4e0e143098bce87fb20841d780050c9a1c5c1fe876d0e261c1423a832b10ce254449989b30ff224a2323c3af000a0084007818d002e08d43cd87951aa20ff43b681cd19e23d7c6948d75070a248a2f4c3af0042003c0c686390c6608dc11a83a507f244bc3ca878f09820f4c1fe86f10bd233bc6af85951aa2349c6b08d63006a19cc3234745898608dc2028003225e107c35687451aa235943c78f11138a0f7c49b47458006107c1d78237047241ec1fe47058e0a241c4c444c3898610142218a2904cd130e26187f10aea237c3a28913065226423a2c267046e003c00b82351aca358469387910f3619446b1829d1ab61d14051875909a63cd443a44c3875e193438b84c3132224dc4da89f7121e0fe44e2882106ba4d144328e7b231225c43b689a3054e2162487c2351aa234a41638639225e35dc4d38d709043112c22688210eda2662483c981130e262c9a28539222d1fc6010800f032624dc3f88cf691bf0ebc46f912f0f2a1ab43c58d651aee0ff4260800491bf1e5c6d448b38aae3d62425c5df100520de21992c7257d20b61b293292171209e25c81990b392086227844b12c11fc64da815f13c91db611b823908d20c3a38bc42f086225f2389c9b1138624bc42589688e1317743d94697854e1b6c41b464f817207fa130c2610d2e24b2130c2610c9e26ba357c44d10ad170e35785c3120e0cac48746af921a27341968984800b00143574705930a247c1ef89808d5f26a44dd83e112490ff61fe897913360cac4cf43fd87fa2614192898a87fb0c7419089cc875f08ec11a86af083e1c14200839b11660ff21d6c709075a0ebc68b43ad87720eb46e947099be20eb468d47058d5e118c4b886af08c2268c38286af08be271411b86af0bca23dc2248817043a1c243db9043241a24da384c4490f661b5c49047058d5e117c22489b513222b0c4e246d58aae478a1fec3fd225d1abe2058991090610b421d843f091626d489786ad12aa27f43db8237047208ec3e286b10f1e27dc4ed8b730b96177429c89c506ba0f944d183110dae17ca34ec15b126d0c3e07f830e8d3308e411d843d08551a5e4918165123119d620592868cd710f41a686d10611193e0ad89488bd308dc00b80210476073c8ac81d28abb173c2ae85e88a9717442a546438f6e40da307c7bb13f9181e73489548b870ca4197898a898308dc11d88de87ab103c47343cd881e0efe04d93a885df243c076899e85931de482b4267846e003c00b82351d5244ba131c779077d09860ae815f1289091e2f1819f1a2908b603f81ea84131ab4897418f83322942092c1bd0b25045e162803080b71f5489d4033886e0bf2002c00507ba0f6c493400592460f7c4d54003801e008411d823507360e643b5818e8003045431c862b046e003c00b823b046a00741d2800307f200143a9803300b6045c1e68125073640a41cf843b01c207b46518ca50146194426980010daa32cc4c882c7194e0a541ac8cb105da19c44f0400189a6194437986af1962183c13388c300023f4a092c05b1369045e02d803300f200143a983f9000608d422f846708ca368c4d5895f022e265c4be83291ff6481202dc0050ea60fe411a8826806700141fc8003022a08d411b8299053e08ec1d286ad0d6200cc1ac8465234e0f3c2d68d6d1a8e361c11a8f7f105a3c0469893f518f500ce11b800f0476007422f83cf0f1e40b421f8124800b0fe408a8237046a001422f846500660a6414f86ad06b100ce02d800307f200cc0028115083e18ac00780170c7a0074051820903ea091c65780e102f61db2104c05b022a003c00b80a303b20e9400183f9000a119c232841f0c6608ec11a81ed037a0e642688209045a32a46508cab19460dfc6a0422d801e00747e580e0841304544e58237046a34fc6928cc1041233b202dc2371a8e0454002845f08ca0fe41d284670d6244bc1ac86f3045a134c4e5826109de016c43f8d8880b719c430788c11d1e3dfc7c4805b199109861d283f9000a117c2338465022a1ac489783590de6134c4e58d9f0ce2183c4608e8f1f12016c7678cc6845b08dc11a822c848f003c00b801d014611ec092422d85320a7c357835884130dfc08b40058066000c08a800f003a0014092c0e1195d001611b83f904760f3c001862b001e08e400b863d003a0e943c2878b0f1244bc7cc831b1fba10ac3b685d5024a083400292c50411001611b82351b3e00146a3420980f208dc11d83cd03320f3c3b78115001e005c05183d522e2276c9ec85370a1204c42c587f30b8639ec73b8607041229444b142098cf227da002c6710aea134c2548209000a3eba104cd671a563c246794125841232ba019c3f9000604540078239002e08ec11a801d196a35d469c80e1258a40a40928d61006610ac1048cfb06fe25f419489aa806708dc6a6846708ca272c0198cd4824b007400783f9002e04540018cb501c240a496282371a9a08d469c8d75047208ec1d2822d06b20494356846722e23e646d7842b014619c410484d31e1233ea116c2351a7208e411d84650856082467d837f1369049611b8d4d046a34e44e5835919aa1bcc356805b1b5e1924338869d0d29045e4af80ed132d) (q (ReplayFast.packedGroup 6 0x11442ee822b0a76276c36a89e50b92215c2198607273508ae48086f3046e08ac11a8d951b2e36646a28d2f0ce2192434a86b3118622ec1a4877104c22642000c91313a603844fb8901003a1bcc11b822b046a0bbc1858d4f1a7636742ee87350e5e1c8c6d88db91b7619c432486950d660d2446188bb13220004130877313890bbe00e89130f7a14ec4ed86ab063608dc11a8d4f1a7636c43248ff71186230419e83491db23a544d1899100024e6c7f58f29089a4be415389c51b06364443284a9098a225442c89e513de0ecc83642cb8e6e1cb4390831b046e08d422882ef1a8a365c6978d99067a0d244d1899105ee0b2c3f092f885df14ec94689da81c341fc00ec9fd003a18e4319860f01c225c477189a30de21b6c4eb8dba81c3038400e860f1226209419889a281c3007430789d3122608dc1ac899127363b8c4b88e0f0bca000443289c51cf639dc35089c914a2420449b83b9081e34fa00ec91301c227dc1a2833905de1ee4240843f00390386070843f06720bbe4d186db05de3ada070c0e10ccb1edc30140e192261f141a2801d92aa003c00e899101c202e465b458f9cf639dc5288447a0c6468a185c7bd13a50ae60ef8c7a839b159c2f584cb05e1053e19e86ad0dd607340a787912501053e335833d0d5a44bc0e687810efa1bac2b385eb057204b43d387411dde3ef43b5852521be1714824830b0baa053c78f848b088d0ae60e68789021e042419e86ad225e1e143c0877d1dc617ac4b78fa905721534292863f2092163c7bb80951fc9163e0878109020644bc7a880110362163c0518665054525be0e6833d0d5a44bc73341cd839a1b1c15c41cd9dc617ac74985670b5e13344b7833d0dd60084007820911be07324b7c5670bd616bc26584cd1d261ab47718fbd0f46103c1fc8ef71f25042e3a086b70e8504160858105004a3edc922496d8d5a0cf401fc2a1007e0a6a4b5c14700b21f2a078c059014a03c2393c727044925a67ec807492c71dfc1b883d092c315a4785495f8d524d224adc7a127861e9a4a8c3371d6918be11182210b7e18ba4a4c34720b525163de8aca928724a444d918692830cd41588ffe92773edc7aa492f8866215a496c7851f4124ae36b878a924f17f4300914e924b157c9e04363885e0d8a46fc46511bd232e1f788ca90eb0c7443a46d58ba61b52491c5d7210518de2308636924310bc49d42018b9a080248dc43b1235247e1ee91da800b0d3c00249198f723942092c3fb0249243e21e9338921700348e043e988be0fa2484c4271e4d241e36591f2857f10e415f42078872081a20bc41712d5241620b9360920711947764301886a0c021b1c44b06c5237e98f8fb0919711947d24875889a4a42322c4430c8921ce7c18c8c90e310bc438465588a6492a186c655061920b622f8a949043101c80d47ff86a640d23f8c3fb0ffd1e2e2a48fd48edb159c7cd474581c619ae2f593308b57113c01144c185623cea253c31f094d0f0e1e18318806b372c2fc400581ae4a5a001c745000600d44d180050cd6244c19389fc800b0c6c002403580061d1411a831b006a0b944e989a30646035c489403580061d144e986d113460c944fe40038006274c3288744800b10f43ac40038e8a00d4001831b000a107c18486d10f350016001823704720c6c18886eb0f35000e11c823506361dec4aa831b0866000c002912910da218c1df85cb05fb177c2fc40058eda25c2001c31b07b208d411c877b0eda11b411b800f002e008411d912f2752000c002818d1ffe13047a782fd02661e2c0e7858f0ace0b942d5915480070f642208002806b1d1418d83cd063600d43cdc913065e27f201ac237046a1b4401a477b888a25ba01bc03722511d1618d83af0e89128e1b282f321710bbe3bd82ef0946183c6dd44a38ef60bbc2318461134625c480589cb122603b466942ef846a1dec69b8237083e08e44eb846308c211fc1d782e10eb20af418489cb0a26143c6698d811b320bbc49084a30a7a24220e6c40f03991dee3cd89d70ef51e6e31c86331e711dee6d4860f8c1e274a3acc239046a035c1704745805a261234cc699075d1c5e2278def23c11c4e1928e8d21750e2e1ed835d0715046e219844f0bbe375423b811b1cfd194623086988c8f10cc9194613805202fa177c2ef12d917a622887bd225502162628084898714fc76b44a7a34a03b475843fd8db63db217ec3fd12aa10cc11b83bf0b9627944da93470ff2219c456918713de114417e8475126e0f641ed812513890ff63de83bf8c9a27da161c5650ef5099e1f592a084c3114401687b106364c0208bc86510ce21643fc82c3255100de4328e7b1cee20b201ac6eb21a900c62078208805b0ebc016840f077e44bc35685c31ab100b611b800f002e008411a801d098600b413380e1080a063401a87050f221e6c309829d0146134c0188cfb19f233ac67e8ca10ca23c0c7f7403180620ca4481890b02b6241201ac021001e063411a8d3b1aca33fc08b8cb6805b130c11b800f004208d408a8745031a0ff469d8d4f1aca33fc0188261006a0b141638575196e36e428785131b3a360c329802d006e129c6428d7710e60a5c0998e8f1b62232c66c43fd89861d14010800f031a08dc11a87050c2617a4897829d07b20fe404f83fd0c8e098467b46478c66005c2af85d31d0a) (ReplayFast.packedGroup 6 0x37a4435886d1102218c27485fd13ba14dc25486ab0a3220a42f782210d831b047854693892e12547dd45a18332067c2d08fab12e516860cc85a10e0a4d7c4b345a180de124c6c344f183b613c434989570f6e279c4c0901d0b4226da349c4f10b03134c3de89d489e3076c26989570b021a4c4f3897309e22752360c56b077d1a4e0ed89e709a6176c24984970b3a255c44e886f08a237a4310d01d136d160624984970bb616743ee88af113a201c40f8581112e171c4ab821b08b2112410c862113aa3eb40aa81e707b237844d2833f122918864ea8fad087e05540f281e7023e0f646f685fc8c3f00c47c6461b82aa061c0ba81e70332181a30ac7c900bd16862f084570ef2068c2d083dd06ba417a279c0f90eb113c621f84630e6513b621f84630e29134e32689f883b719344fc85c90bc215d42ca86210922125c30d86150c3e124c24a88f30d76225c446857b0af2057c0ed8fbb0f721ea43ad88e31e6a233c46186c109e22624269869309e613bc2768c9889e732542798e3e9313124c4c48e41192a010432e49898b6e327464d88eb001219722dbc06922da16da278c491092613c471b8e2d192601a447544f18922186c30a849309a61a4c7168c9309e238ca4c3c7c3123526163de84749303255c85489c692fb06644fa48f3892e12542f088828d77125c24986ba912f125c2498896900b01fc402475981e600c44f4458b8412005c259858a89d706a48f084eb0b391bbe2e785e71eaa04448cd87590dde3c1463346bb91e61aea442c8850af516062f1858109d64a4a4bcc16d0c9121c60d1887092e305540af91bf136d25be35f87388e330da493344af898a37f48dc90af0ada15bc38c936b0c1612bc1df49598162208a44bc8f3112e16724aac86f1c1d168624b84930ef2168204fc09f126124ee0348016926f027409e4933898a480a489d08d10c9160624b8493033e1672181c26907f211947bc8303063115fe2bf85bb0b0124361b483ef25e208ac7f44903817e29fa02dc451054e10c402d4901856210841b782e312a2011400b431188ca09a4188803708520f6471444a39cf639dc25148f3892a125c42e48cb88ca433a460c42f02b64b1c0ff40e78952174c85e86d50a3215ac2b4812b0192023407348738d56155c280483190c64282388c71111e642e21d8cd6d0762343a3f0c06f114d1e6e2a08f45015d0cc61988ffe861b1a8c1258e6f061a408c15a8763004111ce21884728f13117c19c91a721a609a4214876f1b7e0c420a6c5ef0bae0efc0a685c48ef710c42f447598a8a14ba3a5c7b90e6b14fc8804105820a1cd4545816515991cd60ad815f166504165888ab702ba3002000c00102091cce00091d08e5f000449d47258002448a046c00101191c8e00090608e2f0004855462d800218b238ac001239519ee000867a8a8300042a0461d80021872008c00100211c16000903c85530004154464580021912378c00110e51ace0008ff08d3b00047f2469980023f1234ac0011f791a2e000868a8ca300047db464980021d2a175c00105d518fe0008e668c7b00047da46398002232a319c0011f2d18ae0008f868c1f00047c2460b80023e0a303c0011ef50f360008f74878f00047a843bf80023cfa184c0011e650a760008f2284c3000478d423b80023bba11cc001120508de0008eea846b0004774422b80023aaa106c0011ca508260008e3882570004712403180023832016c0011b9d009600083c68043000431f401780020092007c20b041a107c001c5bf044900060008239004208d4001877b077e08ec2f880010456181a001c60b00420f341df8003047617c41158001046e003c11c8017046a0984016803104121ab4379844505c20f6414e83090162349c69e8d651ab611e403c80a30e2a192443584d31abe1fdc4ac812b1225182e010823b13a5170e22d8e8a800708ec2f8822b000208dc00182bd0b86182c486831f2566266a305c23b0be208ac34a426184760004734826100590f3601083cd000239a411d860f0c0f00b44e9447d915642821e6c02104760004104864d081e10141fc822b13a627144b889b5126e0ebe21789c88477000473483ae8043000431c86330c5608dc31e823500420ebc21e82bd061208ec0018d650d321944231847d05361c943ac8f391e564a544d1423b8002447a010c9550c16274c1e68001001e008411d86b3031a26d430380010d3a33ba359c001047208d435986d11cdd1ace000802c8d2b0004303c003057a00b211dc60b13a6000434a823b1aca181c4fe423b800208ec38292c900591a5630589d3079a19340078021031a26d43e480011aca33fc303815b1265182e326822a879b1934000840f041209844e98001046e08d4207829b079a08ec016879b1a4e35444188d6120960e044da4031800200c2303c32b0005130e2218a28888f200c73e8e5a86170a9c97742f7885e1c5a000c00106aa0bdc000830b06a21edc305826086170bdc00085530616098613089f685ef0bdc6d443b981aa175c2f7810122390ece2a480d523890bde000835105ee275a185c35100010bde1aa800085df17bc29942cb88b6130a130c9d30f7e27f2115c30b13ed038635f9098803b39dc73d85e5088e086a000c00106a60072000c0e1003a244c18d89d313ee00043db87330e421cb439b82cb13de)))) (q (q (ReplayFast.packedGroup 6 0xcdc3349209046e3b14136824b04764b0a4d3c5cb08a21ef42ee84330646215a276c4ed18c1183e94f860e89db29ec169884118c613b47718bec89db14fc22d8ed70b9617242f78b4109da31624cbc5cb16810b4e1698c6093130f7c8ff42d3970a177c1698c4515ae29ec4c487bd132e318c29f832f1baa111c5a08c2f1cd226966318c45089e2f0c8a7826907f200744324997988a1ef456b89a51786265c4e48b87185d269662287bd089e2b5c218832913924be461788651cf639dc1b290b901c6266636b90ec932f10cc7348b409313126c53d41278242046c08cc119024e4e5a24dc5dd170a31145f687bd245e264c21984311682471c5e142d398c22b5c53d82d3170a126c2308989066626624c4ca7b05a62e1424d89971311268e73b91a30ede39ec528819907a609cc801836f0c5d265e21f849b18c62f0c19683390cda07448b78c2e931329ec4c489959682318c2e5853f0b4926262ef8a7b0e972d04631874b1785126e56b893f09361f0c80b449b96822f0c88788091cf648347fa8c2e85a729ec4ca835314f62e1424d85dd17da481440b8e7b107222ac4c490a118b239a443b901d178602c4609831f054e10d425382d30a761afc36a8c50931329ec24d843f0f6e122c1ec89971311126e1a98ad7170a2d045f685cb240a205c3fc902720f2304a16cceb505c2126c1b882d8933f067482e499b8da21f5a4ccc2b113222e146318d530a7e22ac2fe4997887e0d343ff84271e7526564c88993970a2fb44128c6293231ee4631498b88ba481407682a720561dbc45c49898f6e2b5c5c28bc31d6630bc0e8819d131242745f64989863e102c68b49818c763d341f4490184762402001d2991d3e42d40bd85c1018e0bac001842502a619224b9c45f07e23782427c84f100525c63e28602927311441928e6d20dd245606482ea8fa30c9422687d08fc31f8439c48a78d56229a1dbc45d1cf639dc1db8858921f0da41f58e28911b05d4992485f8ede18ea409c42720051a4e0cc863a8b7b0d342c0c7c31d65134e12583a889231dac98941db89a6177424881db0b961a4a24bc0e31fa912563b5894c8923134c24889e70b021edc0ed8497092a44643dc85bd13fe205c409885f081a018448a910f132627ac4878973234a269242fc5bd1026076c24a849709a6172c2ee885f127224a44db843b08021dac99e89a508b641cc4c98439054e080c8e1841c8923076c26985cb092e12542ee8883111a25c449c815d092125c626987b913fe16040ed85bd10264d1c4db933d134a100421d8497092a446440b87b700c24adc48a920512e516f60ed84d30b96125c24a85dd0b79259e34a879f0d4a4d5401049658ed61e9a4abc7810efa00824a3c0b10d7e49f249ec2b70ca123ce2f781010a9214ca471c5672631233e2af814091871e1431d48bf87ea22fa44ec4c50a8646e244bc5d70ab217ac8a589230b8a03dc07e856f002d162e23185ed0b160992442c5d5264a12a42a1856b0a32248c31783bf099223a2440c44501a6084a414c0951d06022c00b481f837218ba403c559104508a62f6820d04511e5e2a1921c8eb7159c8a593250e4a208a38ac4cd0c5f032406d801681cf155c07340a9898e04aa01dc0a903e64a2c01d80168af31ecc36b928c855312ac30541db83b627c43ad893912ae18bc21f84d30bba0aa44b985d70af21edc107898102aa4f1438a89b70312279a2bcc5791fb217244f342a98bda0aa42768155100d18be3ad84d312ae275449c87bd0bba18bc7ec89e68c5f175c4b8862e8923124424b85c90af51d6e3ad84d312ae1e5c0be81550bba201e38a89e68f2f3ecc4ea475b89a61ef42ee895703b627c43ad879713ce172434947979ece46a480e8ef119ee36a402689b71a621e5c1bf8d6c8eb71ef42ee815502fa279c317c491092e17249fc90a08553124413293cf01520aa40238d7c8b171c941124579892e12542ef8fba89d706dc0bd912689d315bc0e081731e39124e081878a88f71efc4dc41db83b6255a183c30703e3026c0f84307835e06e42a0430581f218ba0edc1db0c9a175c182918b01aa08444f48421083e0c1c4fc40f981f203cc00b43078bb6055424884970926279c2e4857b111a13a444a876f0ef216744e3819907f60f42182c1db08f615e426989150bb613ac4e38ef11326455c4ea83290862113c2eb87bd245e11dc4d2886510da0fec232932310c6007480185fd060a0c1c139836f0a6e4cbc462858a88f715e44b9817d08f64b443ad457989a6176c2bc897313ce24547e785c91cd226dc4c9843525be271c3cd89d50652112c3de88568f374b4435dc463079915e626985db13ce24542758579138d13ae24b849309d515e62e485db0af21dbc35d45798b92176c2488497092a217444188ad111a17dc2bc853f0a761d4c4ff89dd07f6497a3add0d90842032470f82eb002e107c94582208eb311a418482208e2b124424b84950b922212382c3fb0c4309a400e41db83b624e22d0c4f108ce175411081bf0a821e6c30f44f181f2441a274c5db0d75076e278819f03b624f40d1894708ce48b20edc4d309e2076c0cf81a30b421c540cc84e912ce1c144e044e98f7a067c4b986210baa06643ac822109e613a448a47598346119c4e34715833225944de870588ce3f42274c3e1003227fc248849308a2) (ReplayFast.packedGroup 6 0x13342da488d80d216d2435c1b1002d20f63dc8b8a8fc706c40b681f48f5f005c04690ca8ebb1ee4540474b8f722b723a4c7bd14e114868848425221606dc083864912f2430a029c5dd123214e40298520894b06dc20781f9012a1ab41a4910b036e17b408386490ade436c25285b10c7a14ac39e44af8a9a12ba393c5df0fc64692342c3452065064e00a80090325192e8d280ed1ff518ae11b873e8c270f840ad883c8b6f09cc75d455186be016a2a2c7490c55107641c842f089a0a9c4648f6e81b3036400b4241847e090448643638ad6223209ad32f0ca104661f78fe0816f29ec2a280b7023204d45e1831f17da0cb44c98c62826b151408c8a7b016e38f418d8bed064e318c204813511aa318208cc0b7063629ec622832f0646318c5f6855118c231143de80b714f60c8c5f6832917863b8c5c28e691682172c08c42eb88ca4292168c68d0f0d0aae135808b15a909fe356840f0f5d06e618d904482fb1a143a041218d5a347208cc1190241046e23482b1088a0f1408d875906124ad4175411b835a05b439340b78c9a046c2a28a7b18c202dc0be81b913262f0c5a0910f101239ec732843917da0a9c22d91a5083a2e1496f8c2f06ba261c60941b9816e151421f817d122602dc2a2817d18c2046c5e18a7b17da116c13f8b8501da469440b881b1f9e175c43b884318263eb47b7816d06ba18bc0dc8c2e84ff118c3e190a282fb318408d8a7b0bba1d2c05b8a7b0a8a046c5e18c6118c626440be891d17d9090e4d1887682fb177436d82a71232170c47b80ed0ff22e1488787c7168102de630811b1786151453d8c4502fa1ef422892f910ce1fe48878b4104fe31843de845125f2219473d9275170a0d9407185dd1cee1ecc36b85470a624cc40728e5d00b2066417688670ff2443c5a090810ce620e4379843113da126c61781a50ee60edc1b182ab0dc2234c45d807d016e090c16886bf067a4d2a24dc46507f600744b189a3114649ba1b1cc610f7a114497c88651cf60d9407185dd1cee1ecc36b85470a62039472e805910ce1fe48878b410bae420433988390de610c44f681a50ee60edc15586e111a622ec03e80b704860b4435f864b0a2e0d8c609861322e602842db427f8f8e126a0bec11b178631142188c6114f61514631853f0f7e1f242ee84510ef624e43a5914f0b8e17245f6886518b23b8c73d817d170a39740cc8c63188a046c5e18451229e21ac3fb854514f609fc058875d026109fe08d8bc3188a10c46318ee3170a11448a7886514f6084c20f827f134a30ba13fce7b06ca038c35083b7054a4c3493f828104fe32e208dc64d0a8a265408d843d122626ea4dec437040926ee4ca811b069a31842a28a7b026b2fb471d8b850bbe469422c881d11fa04d41a687b30dae1f0c957411b932a318453d8c4513761b0c5c287bd05a62d0408d81209377318453d8c4509362fb42268c6114f626542a286d11cd22d042e584330f7a17742f4864708ee14dc29d815510ca219c6288e770ff21b543d9820518b21b5c05893471f3e146c60984ef211126566308a7b137a39a44dd89bf132a2e124dfcee3137526f66308a7b18c614fc6228e691682172c21985e8937731846318a7b0a7e2fb47348e91168126de232801e8e231b6c38843f3830207d21e2c445078906e622f83f30372105a04bc3cd0a8612b404b8500936b102473149b38c5e21da0a9c0c70b821924175815293270d048224915887a244e2068e30848b0ccc1224887908e221a486c7d9110d1f7e1a48aec8f8f17bc96885d7029a3a6c48a911c8f8311041b481b508ce443493286b3121919967c0910e8ab705e406c93ce8a8b29ec0c5854506361994631855b0f8e31141948bc30da21f0496a47c78cca1f1c6314665865e0cb41938c45178626cc5f64545831615144da8c451326318c3ef8b850cca1144489847725f210cc5e182d31681264e4da8c4503162b5c2a287df170a113c3dd85e5088e30bc83e886525f22e1c5e147df9dc61512387c82f18b11516387818b0f821edc53d89930a8a1c3e301818a8a8b26dc5f6818b14f61f042a287b7089a2b5c6318fa3168210cc23b886710d61fe43ef92bf18b21b6c49c85b90b0e02c48b488230d7e314429e870e936f31144dac971031515463758551213526ce3e2901692d71bac18841db83b625aa078c1db01e11f6e0ed87da8fa7076c3e9400783b6001a3e5c1db0f95221e0ed88869177076c45d462383b6188a3ecc1db0fb101f60ed807c93630acc32849af8da24d2a4d5c07f230516f621e85bc934f056c0ae8c0890e71d8c3b4860a8e6701fc96b44ed895221ca0c5c18b18c11306222873285a70cdc26040df81be4a5a0c5c9a709da0b4c53d8ad7188a26ac0c58c628633037c8f5418b8f7e14fc2ee89af17da11a40888f5513622f0c158913f0316172462c925d232600c46098071085e0f8418c86d71f1d062e0c586d71de926c622887bf065e4be4436886308f526be2ee87bf1272395c2e4842f086231646099193178526ae62289ab24ea2fb24d6c3290ef526ae22887bd0bba0c8c2f791c717864be4432886d1cee218c3d990a10dae3164878810d020e053406d861e934f13b453d82d3188a2d042e58433134e318c29f89a9865e17a24d3ca7b0b962b5c3de845122ca00cc5e18c130882269c5f684690562)) (q (ReplayFast.packedGroup 6 0x13148db8f9b134a41244ab85c10ade14441c493ad056a26ec33d8449228e3d7c9468a970a6e279a126c43d068a102c09186b1054201b43368c7c845f452c0314123890619b42318b8080ef1a846b6406b845e1bd2031c10508160144082834508161f0c21e806b00ee018c09191af1e4234b470385eb1fb2197c75782e10d960a3c4ab89af0a4a27ba091c345081610f46ed915280ef01ac03b809501162654091878f21b5048e03b806b012a022c4ca81b1003604141a2840b087a048c33681f518fa082414d87eb0bd64c0c28688f4845f07cc72386fd1c9907ce37c87031c91048e0358077012a022c4ca856f020a0d142058d0d1fae142c702407780d604141a2843d00ee1e543c786a3051e048c06e888c82470b9417089cd0852264a03bc06b020a0d1420587b71cd210f403b80dd014601a40338065090616d414d84490f021df41278021120e1b5c2f5852f1fb214dc9d6807a80ef0d1420580771a1a3f5c36586d30a0e17ac4d2895703e501de1a2840b087a0194051824d045d01ae0828345081639a403b8123235e4db49d88fd905ce1e543c7806b18fe4192173d1af27624db41a2840b23764192091c345081610f409187950f1e1aa435187510042273415a890726ce0b9c29580cb00d608342da47518ada1d44212848282470d14205843d054201b4241866d08c62e0463e4077820a0d143db8e69087a32143c7811d0a6e17ac09180dd0a1a1424981866d04ca26543ef84cd180201dc2ee93ef275a066450185fa990b3f64082840b068a0a843db8e69087a4eb4241811d08924e74641c5370bd6489429a4123868a048a63fc24b244e3aba63ecee11e8e16d263bc5df1b864692237c74708dd31d632e851880d7381c03588a28cbf0b9c32f82e08c1b31d4306810498eb0d14082487d8bd621f4215459384e6072c2c94c71802e031c0574c6f881604124d7c7a30cc626ba1c4c56d07124994010488d8146019444649afa3ca1e8a43ec3890b5e16cc2668ef88fbf3b843c7868324f216d2353c6a70fbd1cae21b8b30820b1cac36881050c2f1edc30b47f1889e0c8c3f8487b8f7a21ea395c72b020a21ee3dc8c4a8fe347f48d2472b8f7a0412334ce7b14a1185e2a38256861b0cdc4d742558e821cfc34f823a820b36a412a887d020a19a4956830c894b4c0c1e3446b86d21e1423283ef12263fa41ce919d1a150e862e0851687231b4412b430d8bd61bc4174c60b09960e5212ac1050be2185c20382e904aa0bc4956872b07410bc63b486a50f4d095e1a492d484ab17c4082861705d2129412a86d11176101c2f582a90a8e0bc43f584b710f6095c97b902285d331c43e4840705d211ac3f88125037a0a1c0fc42e98496101c9568441061a1e0463789cd056a499417480cb01ba03648268ff8861b101c3d087a50ed21a8c4e69009061a0e448eb4c71836e442c35991268c2f04144f9861718e200a46d44c7185521b448a991d510e6498230bc547222236a401490d106921ab430b8fc698d305fc942490d9eee342a395c7810de10e863d087a50ed21a7c37842f1a55a11042f5890d134a1b9c26582f1036e06ec2968c690e561cdc69642558882095406e817f074131be20387c912ae1da435487a69803159c2d780731d25160e3b585671f26160c80f4bcf939a48025b9c6b123792d5e29f8c5e96230c8c6f34afd8dae4b723e5c7cb0fd92bb62b39120824f172c0934acd8b962cc255bc5cb0b922ca2545c4b301ba146a4ebc1651ed51d3635687f0872b151c29641059b523f644f98e69020a0e5453893ad144a29e452f872196ae4d1a1cac2a90a8e0e5461d84af8a76364a154c5470bd613141544395a75a0e5429d8b7b024e2cda1cac5471b25041608289f31cd24eb40db8721099a2a2c3b7878513ae27cc08281b70e42133454587850ede12bc3618e69275a17743a68c3b0a7617ec1ca917495171b440db90db13aa27dc06e91608e9b39a44f981050a8e1b4454593ad0fd21dbc20781b71ed227543d1856d0e9a145a54ac53b189d1c862a386d10bd614bc7cf8dfd021a041c390856f26ce005a545c1b7134a1e3c3528f690ada1bc2530c3491f8d280e4558e7b14a22dea082c9f30bd60414262854d05531aac83a84f705522272082ce6913e6199c2a3810493ff39ec73b89fd86ca2bf485c4105832233dc6c9853b0209273e4fe89ff09ae273a4ffcd8909ca31da4fecd791afe137c63a49f9881e07d24fbc3bf132907ce4ea85b30a3e15b44e640418082012c0f949ef93de364a4fac04b032920ae4158f8893e717c4a004667832227ca12cc2590ccd26564ca80cb002d27ce67b89f1940629e24f7c53b0a7e31524f3c5df2729279603c81ea93c30c8c1978ab293bf092c1a48e6e93bb0f847c749dba646294a4ecc451115622dc350886f13091c661f7871893af45dc3f4845714c127562e08fde84af095c913923693a70da41eb49cd8da61b2c0104995932a005a4e5d0a114ed271e2e48a78938b11448a449c3a3ba17f24e0c451072b116c1ca43a18f9248e421483a10c6126fe3e487a693770efc2b788ef1bf9269626587810b69268e2b685b2932b321c05749938ada1d42489c1bd091d21ae21789de81b306ec43540c7818e0362486c23b0de21a9490848d59cb62fda469c3e1006923260dd904e9177159c2e990589147) (q (ReplayFast.packedGroup 6 0x35be35286cf0e85095630582549ad308ac3d24d6788a220243fc84a324ed358e1ae82c89ac34dec54e4d5f8ef24ae26adc0e3241d355e25188649a9f0c741ed835d00b535368f89080950f4dec5434a0586560cbc5024a0b820205024f0ca0b155627845034a0b864a0c9c5054d4b8bc223026a4ca9715ae35168a08ac49a870f7430cc619204d1f962dd87e49a83177422b87791a1616ec8bb4d3d8b9633ca685d0130346342a69dc6d706a638d269cc3e1085e11c249ec43f203118660ad86188b431a64109429d86ae1c6a079c1a30ef23a9a066c4f10b4203cc14e861f0062108406685410ca2414a428c8511d4d237e37588de871b110423383ef06d2419c8ce839b24ca498c1c6822b127934de40e88fd083134d60c28baa9a6706145af4d2d978606145f64a3d8cce28f25aecb5d06562d22695c32515fd2c560e88d0e8b3f1dbc2cf49a7934e2c540af8b389a5324a45a34d2799d62dda692c3e1065211e268ec3e10031346e2288de88c630da41f5824b07324bec82540d381a60d1c1f5824b1d5e18c41598699011209bc83449b18852108c1ce493d93623f02000c3f9067a09a44b680011ffe24f417d4d178596312a260c467098134564558e77202629a2685c77920ed33fe083865099fb094c1154c7f86a225ca49ac24b18fe24d41cf4cfba03a310267cc75321cd33d6373874095d745e45754ccf8aaa333a679c45d246933b61ab88be89df13bc2984ceb88b248d22c9c5390bf9096e3c2846508860fbc3168369255a04642c98f1f0042070c31c92f104b6005c1cd82b7071932ae15b84230baa084c65580fb00613366227898899ab11448b249398866172c2ef844f0bf200d449c82d499a7113c218898899a314dc3694ccf8f8632ba665c7f90da5332619e915c998f158c441425184a20a8a3c4c3f10f1132be1a18cae998b0f649918a9c998326f4889816102ae03c265fc7bd17651ba619e86e9263532e63dc8c34996f0ce49ac4cb596ee32ce2288022996311947924caf8dd638d2656c18702ea03d407d8016862b09a475c8ffe85b3119422282b101a60cd416c8314995711941a18a01222a09cc0184ca58f7a2dda651ce0f15ed328657a8e0f163132762188ade99371ee45a34c9988424a22649c5df1b8d323636b80aa990f1ee45f94c85902243ba641c7f9105d2b0e22d8ac298fb428444d882e985b1e146164c71887a0d2c3364c6f85e2182a616c3f5091130066c987371b512e5626283ca8e7b22a439e4b818f863912509c3510cd9280e36b8e3493df1b3c90049afa4a62f4a4cdc089028526561a88e72930b494c61a43cb8bd60f2a4bcc0e325d91a263448740927307747254901990e31c247ac7bd1e252386228898480331efc00c48c18f7624e2389c7bb0e251c1e1f088c08cef05e44bc457d8bb615f2333c677022a199a306cf7d0c190e4e1a4899a83e71c1c0f9438d87260e322ffc40f0bfd0aae19e82aa84ff0d2413f430b86420c2a131c45704c522363de8ddc891b21ec246472b885e1caa43ec063016d0cc6158833084cf1194133462d88ca18b208bc439022d15f62e4857c8ffb113c89e46c58bba1b12131c1a304c51f6621c8c2c8f03113c74347518b9617da381c0f701fa191237ec8ab116e128c87c46f98b9610cc01a46f587c210bc01a40f987be03e2369c8f7102e125e85c83650dae125a365c7fd000d1ade03f89c28cfb05743234305863a2a92111cb9717a610c48d64185889a0c7497c40f988664d12060c5ed09d2061406680c101f2083411141858bda13a40c28305041a03e433741858886061410546778cee2f741968b8c8cef0c9c18f8bb08cdf089c21380ae8ccf0cbc89883291729189e7708efb0dce14c2306c6270e2d16ce9d3872b1ec91396802820480ab139402a45099a5201346b342758f2216ca082c2b104e9018e08288e10c1a04143e1806289ff1b6c02b42658db62332047c5391cad018e3068105068a10f4336806304ca04141a2840b1cd2023c05084ff21b9018e0318e69177609943db80e3020a0d1421e840b090611242318a75150228d429c89e684cb452c13244ff9dc20d1421e840b0fbe120c27f84fd084e142489b4265820a0d1421e866d18de09947708105068a10f42418e6908921edc0318bbb0bd6320c297465f950242ec51a42e38d2a1e8a132cc6f0f6e04141a28063087a17ac2418e6904ca109c1de8fd90cce0b8c125828f0fd619bc04589950ade06c42d9876f0cbd19be051819113e2133467a8cf319f2135c53a42e385360b84171850f0a0e14ca333c105068a10f463784831fb2109c1de8e6905320a84125878f00c6199c86d90648cbf2eec51a845d22ed143651593471425142e64382e08a0f1adc33e8fe2871303a407287d886e31024150427584e610ac1b88275120104e6139813885cf1dbc36b866e85cb172c33b42b583be3482127c5bf0a2d09362e58b0c80c7018c306422f8be24d8c62a41d5920e1a52036c7b918bd018e082806300da11846f582b1087a01441fa8791081a21f2036c063022201b2091c1d518f501b6132810480c7018c734810508160d14358812301420a848a5806d05ce13140e680831df5048e082834500c639a421e822f0cda023e082824d0132023c21e83450816048c1a286b1081631f414d824f0496038c3db843d0bd6) (ReplayFast.packedGroup 6 0x2afc111887d00c614fc2f785db0f7e10543e885fb086622dc547886f0bae49748c9847902aa2b4c2b983d924ae15f220ac5cb0b922a3c8c98ad284471774460812188622a9a06fc0250f7e048452f8bcd0a7e037c52f8223179904860128121082a294a38bc76b260d10563df85dd20de230447e8433270e218c512887d2392464c53c4121804a048419787bf0bba114420a887d1a82006404c8bd307b22c341b490fb24ba12f40b989f6882b17c4379846d0f920cbc3df91fa84471bcc23683590a7e1efc19785f10de611b43e48e090bba41bc46088fd10c6150c9398eac824317c4379846d0f920cbc29f87bf1aca0d6406fc87d0bfa4b6c4554025804a2b743de8a11157e2ad422683230bba037c23383ef06d2048456985c9013245dc42b8a8f0ede10c478883d1154e06fc0388fc3077e2402090d01d0ed62a3c1c685cb22ca2a9a06fcac501be404c47e88ff10c621bc8e4818515a62a9c3b58e4e81bf284405b887d05522a9c5678fd90a762b4c2e489ac804b037c0128a8108da1d2422884670be2294c52f83ef0e32062c0908c9f138e29e49d08565115617bc2a38222824317745128bbb0132015c18d831d0dae0484522402581be11b42f88025091a037c01285f118322fcc38c844d0646062c2ed8099168e327c2218c5f0b92428442b88ad0862223c3188bc88133172c49740258f7a00945e6844d064617742a38099082a22ac45b8e7710de1ecc58886d703c21ab45304415a4e647248c38c07181e2c6c8f5921d063202c435f88751745026605b8e1f1f2201fc29d80e3138500962f88719031610542c188ab08ce0fbc73b86790ede3c447f484510bb61ecc36b87190bde151c29692e7044601d408380250aca02644988be68b0749cc8e4918717c22f9c81f8b0c882b0fbc2c188ab116e39dc41f886f1622105438b48278da2486a38bc323089a176c23387b30cf21b5c3b78f1104be0be407192e68b0711341f7846724e64e848e485fd230e16ec29b85ef0446219458881850b06327c8e38bbe8b074e9c3988b3d0da24872111c5db1cee22543d986790dae1dbc29688271fd1037e06f846d14d21d242ee8d41016e21f42f69387235a21b443190a11e1a29e206fc0df0445124693985dd0f66428436b889d1899088e23685f1186a2fcc24683230896396c432886d1cee218c9398c550bba35043d980b70dae227206fc7bd0b062f345e98491116e21bc1118e5b01f20c6c586824b01bd12469398be10bba350485080b709222f9a2c1c7bd0b051a2e355876b0ba612a490e879d09ee1b1c366868a8e2b151c1df871521e214bc36687168b070c8c2c18d0b116e21bc46a4d0b8b0649cc70f85db274216ec6858bf69c3f02dc1548c068b070c8c2c18e1f116e21bc72d8b11030a10cc5d5824b0692037c5924e1f8bb64e848e49273230e16ec6858d35964a309c81f8c2a8b070c8c05b887d0bda160c45b886f1cb634d22c1d2730bba42842c182a9189d38660cc90fc8e2b175c2f683bf22c21c542974e0d8abe1b446e947ad889e1eb2703ce7d25250f062f281a90ef20f021b9c40906e20a6435483729c0b49348014df18abe03540a04caf8aaa32ba6f7c55f07f21ab46e982610f3d37b63f387a28e270d443898c48939b4df44b089cc9bd306bc9724713982e0d5438983db18664dec19d8bf118ca10bc5c485e511811c4e1a387131dc610bc6f4831b17e23b9c432883f1cee219c5e3871306aa31941858ac319ae038c97148f98a9241ac47c813c8e272e241aa871306762fc2389c71318c937a61aa848c912f175c44b4de781c6105a6f0d36f192d377607988990831033e06791f89bb710cc4604009801206326abc44f1aae37a242dc1db1fcd0cc673d8331003a0d9413780e30c3a02bc00b47d390b61f4a079c5e101e5375e2aa93b681570d0c37580aa9ba70d5496a4dcf81ea44526e5c36f02e2414a6ddc501009a0a8a428d3030c39098e2f082630ef2068c428438ba41a4cec1c544f18abe13c267ac55519e90c5622e8e7b1cee0d9452880e3033243b481d831489e3119c27882211b7605024f2c9e50285371e08082208fcb056c0f387e50c311cbe08185eb0e5d370e56188f69b7f026c74c480187f63cc23f2c7e5100136ee0df861c933715240a2899b0c39224e2e683691f720e6c0aa8753112535c66b880209aeb1b5c6ba4897912e32ea6dcc2c110b136d681788fa9b670d6c800472f8f1617142b686328c1b04042f785490a661834297465781fe3e442f78f550a9214cc0e281bf0a5e187447586570a3212b43974daf896614624a3d1d3128e0b32495c8650309058e0a3816301e1245e071892a883b1fe420e81fe908b21147ab48978bd603542a48897122d36b615381852272474a18ac4650629366e1a1809b0d5a44926ccc23d211d360e19d8d8291f303f400b441b8bca116c0d48779083223e447d841b205d204e016813a866310a4409421f866a09a4741833107ee087a6c8c087002d363e3c7922a843f03ec07a92ab002d05fe40b821e810301f4040416f82de05fc00b49378a9e24da6c1c3f705f53606159906a846708c411988588b87178c928847686cf0c9c2e1400786ce001a6bac0e31ead0c166ba8305159135d61928321153d266e07e899a9ae3119413483f904564332663c5e5198e46c269bcd3723c1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17c43e485350316018c1ac8a3d1c2114d653890fb1a8214d42e48c21193e310229ac45b059637e402b8c350ede1b5c23383ef13f63f0467f85348e3f0efc97347158b9233ea274d2ad09d2183e2f687148b17118c3078a250876118c3ff8491115639dc48c8b468a6b17bc29985350a861c7a248c5fd072f14fc5a343918bae3eb42c58210819f000c1c884910f6e246c4a287b7123621ec2aa85ef0202033c1cc90f1200a310437392bd101239dc49b81010bde43c436b8397188a1064610468ba0262b02248c39108b624ba177c54905de1b5c02b43998abe17bc4f782ee8723000c1c88490804b0c7c0124391872224c4538439187321edc1c88439054e443c05c831f004a202440787f90d7e225441d88ad059a08f44c38acb0bba172c2f8868b03160aa43f0cc3b0eff14ec2fb468b8a8e17742ca868b0bee310429d80f318763084355848507de1ce48e7879f0efe182a1c8c5470f6e0e4447244858d56151c3b188731f3e02a439c439988b61edc2f8874b10f61004231843b090a0c6c1cc887d03163bfc88787e1101214ec41f8893045d0e6643d843b0f6e118c200848506361ee422d85cb12de10e4153910f01723214407880d06b620ec44882cd047a0e6c1cc87530ed605548738c5e92df21ec3db86851dfd0b6e90e82db104524c64c3875c914b01fc29d81308fc3443c40787f70172172c452813101c601fc8a5822e8d17151c2f789ef0d164b9c3f08f9e91cb261c65f449192621244472896f08b617742e580b700ae37e42fc86db0ef222b456e888f18be2f2461a815d19f20e324b7c8e508b6172c05b80571bf21b6c3bc8bc9186a1dac1c648e588b617742e58057220a1b6c540476d85962b72248cfd9092113fe29f88e5221d124603185cb09fe0b2c2488bc889ff116c27f8a808923116c2e5910f059620243fc8e77115a12423adc5430eb61db2498c003126225bc22d85470bde172c02b86d721e20e5408689f714c3229c530496f92de02dc2ed9187220a22b453c8c83142125be2f7854713de43c41ca810d016e229c3b58b3f159628443e1831f12de009259fc5db0b9635048828df914d229c43b783f50f861e7a498c00300c624c44fbc987176524c62ee89871261273629d91009263441453841778dae23ca001c17700062f32177c10105dd000e498817700060ee458d49318f7a24c2347c0d70da21a3c00244b7888216320bbc003096e05dc2618b0c82ef000c4e6846d020217bc2a485330dae21ec48041519b1605dc0a88f92939b1ef408089cd25cd0e5e08092e70dc621cc2f7855f0a5e119c1b483ef1b8e0e5c0df81c50d5618743d18261247608aa4f7c6e712c2182c09584b125c1273636b890188a2240246ac7bf15b91f5e18e8d2a8e1f10cc23b88670ff202642ed8bc30e1e2b5a343c31d064a2f2228dc919186a404c59f44b78f7a1a1a067c34f01ae1b442af87d713de033c3a1926f0a361a7c4e684b685670acc0574831979e0082343c8d5000624c4261844d0bba04042f785490a6614bc36b86870e12273447e8831167924c64988002925f04042f7892e91ab1ef446a49e18f4e1c743558c671a3124de95688eb8256374a0d9c1010bde4e0490f81ad03661524297861d0a6624dc47548d58006130c0018931020217bc2a4853316021b5c22688d5030924c62f78101089a24be2a485330dae24062e5805691ab219473b870891431b5c97348998b962c6a449d14b1aea227243ad2a50b0d1f465dd809910ae10c450a467f977a0ed459d46178ef2404c44c91b2876b172c3de8cd4804b0a9c3ec4003804a0ed4001861710fa297c5e685db089a20d47348b1a8c2f00941da800314be0ed40128003179a11b47b287bf1622219c3fc8ba3221e19fa001c61710fa018c22080030fa120d63df85cb086623723e8c5db0de611b42f887c908a216349d687d114a6376c51247d18f7e14fc46e85fb086622ac41a8b0c8c2f1bcc2368a3d06b21efc2f89206876b00941da8bcd0f7a185c001887d0882101c58685cb0866114412583a917ce15948bb88930ef22f4a30bc7bd14a62e5c194845125f2219c3fc910f082b3f3c58643b5804a0ed443e84150c2e297a3c3c77f26a9185e3de8323089a185c33fc7c71635185e2ed80988b1b101c3b5882120821e9c3d0836d0cfd105620a8025076a101c001846d0e922eec43e844d22ee1dbc3bc8d2314d110563de84148afb1b4430b44cf880e1dac41090410f421e9c1b6869f0f0d105601283b5000621f420a83230bb6113404c8b46882b101c20a83230bb611349d68df901321dbc3bc8d23164910562a385ef080e060c93d876b0ba622842c6896124b227dc36088e9099e1bc21dac41514be1054540846d0e920ed22b9d01314c50ed61da831d14890ed65228025080e0a9c226938708ee219c432883f1cee17743d986790faa1b5c3b792e71a46038c1da8a68882b10543de85730f8e00922b9c46d1eca2c4443387f91636443c5d14415804a0c8c23685f1082a21ec275c359240d105620a80b70f7a101c7e793a71622219473b90130cf21dbc6918bab080e348c58888670ff23f3c8878b24882b1ef42ee844d036e13ac9d38b1110ca39dc3d986790dae1dbc4ea92ad036e101c4d292e702561acc4dd92cb22c1037e21888c0804b037c50880250de611b406f89e1156a) (ReplayFast.packedGroup 6 0x162e2e4858388ba450416a917703321dbc31d8bd289a705542c54415a18a2d7c20a84d317e6321c2e5845d080e15242c1853917c202749da81f88b07177c2fd8d6b264222ac3b78e7b0d4229443498bd289a72d7c20a8c870bbe294c5cb873517e50c1e0bd83072169085e10b858317be1adc14e800316be134c5f39191161a172c2ef89a1022a17e40b1c5cb089e177c45588ad1cf61fe40b146318f9602f20b1ce5d043a058c72f4583842e0a7400185832302026c201819916be2f7c5868e5d1cf622ac45d8bed0f7a461a2c1cbdf0f7a000c14e858316be085c5ef844f274e2c345f385df066204540ec86310de623941d2892f17da15949c58099006a1fa402b8fbb0eea1ad41f1888b11a2214a497c4070f0a06f404d86ad2546423a472c5df17a627642fc463197be113c5cb89a10bbe18c45f9886510ce0cac73d87f90c8e397410e816382c6161a2c1cbdf0f7a085c14e800316be2f7c227838d02f6101c2c182d4842f000c10b893116bd085e47282170539239614e8407000623941d4876b16be24dc74b828f0f4e1edc4974937993e062405b8bdf17a61ef48a049318d6e24be5ef8a53024e2c32472c00316be294c5ef8b9708620ca43de844f071a3d822c5c3ff0436160e0cc81f0871f177c73d86a11cba08741c78f6b034a162a198c5cb0b922c1214ecbcd156a0cc40018583190e2d7c3db88e517da18a440b88190ff21f744978357053a157c5e98a031a6d24be3db840114a624bc586848b221e0d345cb492f8f6e10ec497894b17a524be200843b01e62f9c3ffcf49084a1ffa472c92f19ca294440b87f908ba018c5298b9711ca443c5868189071a4172497c199033a230c5e948e58a760aa45f04583956a000c2c183308fb322ac8c3458396be160c2ef8401161a1f642e5918c8b07427c2ef840114a61f6445590a10b062f9c0c48bec8fb339ec4258bd308be007a198c3310d6f1ef45ef458b805e03c2198cab50006162c35b8e6916be177c80e838d0bf21f6447283ef116e21bc455844f21f6110c5cb802314a632ec0b9833091cb0e344d747d9871a11746798bd90f37015c97e912c8b17000c2c586b796be2f7c49c8b0c8b17000c2c58b5f19c20e3492986b701a62f4a35bc5df0bf222dc437863197be2fcc7078b968b1717c473484eb947a13aa2becde309e7245c89644e988722182256d0ff10950e362e48be6831714fc5f2417588620cac2e48f62819f2bcc1958b0a8007000c0678175179a13a45ef41758006033c0ba917917bd05d60678bcd02ea062c0678ab5190e294c0a6843b09e6018c43e84ad115a223c58685cb1a822f4c1c6876b0c622f9a279cb0d0b96465445687f9221e2e5a256c5fd0a7e2c2c8c38bea85b7226c887418b819e05d44c38bcc82eb033c0018bde819f033c8bc858a819b033427981750442324409e40cf819e12b416d818b0006395452b44ad83160b6c0678003095a1edc2be879b081a3b7a2bec7b713d62ffa256c18b05b6000c06786b71caa2ff42ee853f123239a447e8b0f10c6172c2fd418b819e297c16d80cf000612b435b857d0bde1e6c231822717462c6c60c80e30b96062a3cdc7b917f915f63db8003136a2ffa256c2db0b1646bc06780b70bb61adc3cd86bb16361f6429b853b0afa12b4450c0951da91f662e591011cae2e8235bc2db218a162e067800317fd14d658d910517450b6e06785350d6e39a43e0858b0a860b6c5dd826514b90b6e60c853f064e1f6416d8e008b1715f42c585fd115639dc48c8c188fb34eb472b8c188d6f14d406786b70f831ee460c46b7819e000c5ff8535029a239435b88a10a8630643e087d9064228e23e0ce010f82382a450c0cf00062ffc29a814d157e17bc45046b7829a2afc2f7831b25da038c35b857d0a8630646cf8d930f8314fc37d8bbb11991ade2c585fd115639dc35b87c091cb033c29a800317fe053455f85ef0d6222862be858b0bfa22ac73b87c100fe1f644bc89c28fb30c9c18f8ba08afb1cc42be47c1923229722c5c5390a7629722beca59059630120a6c5ef087e227c0a692ec8a6b000c0678bff0816000c06790c117fd00fe14d803f26e1121645691c8831714fc8be40cf819e06cc06784e903150d6629c8a748317033c001848510f6062c03180b70f820d6453885cb0596162c60f418b90f628f41ac8a7108b617742e582cb17620a9c88791010316202429b853b183e39dc61c90130af202da242c0cf00060d642ee85350afa1d243db8407197e443c3fc88ad0ea214ec61d848525d514d600180cf06b214d403180b70f82172c610858b8ef237e229ac00314e214d40149005176601e42c545359766116c2ee910f15fa14d22c5c45b0b96443c05c831f1012398473b80e311421c2229ac2a722020c7c71587d886b30d64274c3ff18d21aea1accfcf1661062e1f6845b06d24434691917101c61dbc12f87b11d120be2067c003019e062c8bc84c31661062e067800303161edc48d8003019e062c4a28003019e062c598887b0e921edc27491c7197e0c7c80e85470bde02dc87d8c4106b21b5c37388731bba308423383ef1216181c1df819913c214ba274d0fb09d221ea1ebd2d907ad062e2c58acb0b162cc487d818b09d214d2449c6ad0f3d14d605b845b1a82308464f83c900ae1b5c1acd0fb029a4b9a0c5c58b1662)) (q (ReplayFast.packedGroup 6 0x2dfc95f8af0860b24c4111cb7719d61c5456640ad80520a7400180ad044623545658305179e2b7260fc6b105452f3e22685db064a26d604c8a8e860b235480e8add136a2b4a111c87b044639a41828ceb12724a4c9d68e7b168e22ac2fe847b0a6e14e4512873101ae208a182c5db17161134192809915e1088e7348acd1a4d02b6014829d000602b4565822315b902b6182887b179e172c4fb8acd16021a1c22c80ad25252f3e6758bce860b307c182901d10f630e2182c30511ab23545654305860a307c22c8acb0242407456941218bb617240908856987311648bf8e7b1156219467591c9079206145df4c1f983e2f3c80e8936983f2e2c3df8b76979f1a4c9d088b710de4e3c5bb4b3b99ae30fa54ec5db0bf20b5445b81a910de30d45608e0f1539217e0aa84590bb61654675819f0b76339c28283d90ede3fa47a68f108e530b540cc8ad724a645dc42f8c2e805300a4394820119ca02da579c09b22a121863fc886103e11ca614e80290402264439448c3a13e02da394c72918c6172c1324729816e427c5a042ff9f9e326a100c20115e600a414e82ff218a1ca43db900c8e53018c2ef8fcf0eba491c77f88170ff2443c64d472782860504043861c85ff0bfc10090c500510bfe014820105fe31e439444f389e6015a269c8ad0ff222ac73d843909a6080a17fc29d15e608047e78fd9275a099454084590bbe491c393881d0a6e14ec47e857918a90bc651288e5168d080657982ff005208042af835708024ab43e182f10697182c39f4201853a3f6459d806d213e2cec22c93ad255a10043a587b70bbe326c10086d71bc620c440b87f9069520c610d88030332230c61a434b905e2f241a5848a8403427c64d85490bbe1e2c44e91b901c608bc265821d102e39ec3fc88ab105e08042fb80b10a722f241a5890710612cee7ec909f1676038c3c593ad0dae233259dc4590bbe0874896881d0b96172447e90bb1675224e2ef93ad0bf222b43fc925318562eac4178b2485ff00a414e800305fe0a740018bcf1fb21edc03185df183e224a602c5470bd63012449c401187228444498a7898734ab463792609127291495685470bd61164071821d102e206c40e87f9108623f44178a250bae224c36b8c04912710042a38f570f6a0c6c3b7873f10e6224a60fc5470f6e018c22c85df248e03b440d8843183e17245df8d3b1355307e2ef92471036210c40b87f901da116495682a90b46018c56785470bd6313c5dc882f13562cdc36b85d7180b0e548af84cb17fb04ac8b04bcf853a177c2f58fd9179e271c57e4bcf8bbe491c40e88fd0a8e42e495687c30dae2ef61a9873e93570c7c7ab42ff80c611642ef8bbd0e961d7492380ed1dfe206c153831f10860bfc36b89aa977b3f645de8987104a271a5dec5df253a17e452bc8ab1cee197a4d5c89d045e14ec4d5472986a2295a029c83d1716014c5bf471d8d3e1c7439486bd00412ec60488d90974314e46c9408f9716023c5bd4b758e4a07e25a6cb8b146a2d5427f8af095e700a414e800310822bca39fc73f0e821a7c0954b3f8abe1ab46e98cf502552c3e0aa871695e72ba441e89ae85972e2c1658a3495d324dc0c489f6935f09945c5402993c20a745748029188a1ef462280b7135e33844cb8b41127210cc56b91731ace27fc102886501624d3469649af8bbe1f844d78b41152b10cc29749af8fc2471c8da8d2c91d702c48f547e18b923162014cae913c20a7401487bd0fc22b342a382a916623f646208af3055230ec2d187490f6e151c95689af01c6498437388ea935f1edc80292ad08b2177c10e88170ff24af4565840705e2182c4d746118c221d023f0c7bd0fc1267e0958738914717244cf47e1831243ec2ef83c90a8e0aa444b8749248e39ec45587e0912f175c1d980d518e9168e29d8c768053278414e8ae9114600a42a382a91fb22bcc2d14645954e24e458045a3a74e3f649d6852f88b2278a014c9e1053a2ba422c80030312175c2f5854705524c0c2e280290bd6175c22185a28053225c2a385eb0bae3d6c32284cd0a5e038c8a9912d005217244e38a951b39228e4f08ae911462b342f585df15fb17e452cc9ff1155228e14e8459088606242eb83c90bd6151c2e2930315fa168e203817b1146084c2d18a5895fb17ac2eb912d1eb6191407190be95d3000c652800315d22e124d7c5eb080e31e42af90f121d603dc0b789af03f52ba67ec89e100060a745bb854705522bcc574893095e71a3c43e4ae9926e21b4431919694b318bc8b1852e94af026c4cd49f78b962bc24f9c857013232724f5c5cb0b922ba24f0c87b13e526d62e48264935f024400b49878b92317a2d3c98708ed022e2038c790bd6110c2eb817b1146171410985a70c5e022c0fb498790ca25e673b891892df2d5405c8a34914731e422185d721f605ec10980c90c5e0364451467d952e19f457849378b922dfa498c18516a924be5d98acb188231f459848978886225a472c53f0e4d23462e585c91675222e57485dd1bb51f2e2f58549217d1a4e3498325063a2d4a349cb7506422d322c5c1a920b9160e0cc841582aa0f640f8429d979a085e14e8003042e10548238415080e162c2e585dd16be160c6388c8717a617e403b88aa8b0721f464385828b1710545af8c870d26162c43e919116191a4e586915717cd) (q (ReplayFast.packedGroup 6 0x12b445582dc895b100473d91e1003e2b120c4c6690242427c25290fb06ea00140c482bb8bae0aec56985c9095919a625281210e52230c334909f150233cc4c38c9f207e30d462a884b102a49ca334c1210e52230c84f84a503fa19a42ba91f7193e40fc05883590bfa22ac4588e7b0fee212c69a8bab14d20cb439943598a7e0d62334c19f19e6271c29f85fd0cd222aa394c121213e129487d8375000a062412d867d8cfa17244e38c2b033a212c7b68e7b0dae22ac387c89d24e6313a33ec5d724a602b4256c45d00f6279c36b80e30bd612b2252c1cf171604840e784a5203a24dc5bb8b55065610c42f9c5dd08a2215a252c1cf1716073c54b8121213e43ec0e78375000a28d429f84a5170a176c2fe88ab112a31345c284610802110c1b48c9f1e3e2dfc31c894d1962242c4c082b7002e1dbc9369084894b427c0e78a350a7e43ec2eb8375000a096c5748b710be61b5c2f584a5095b4c0c9978317002d04861ba800502421edc1f4887a824312b456e84ad024219f45a38939189519f60e78b8a895b04840e784ad0cfa2a5c5658a8f154e113c1958dd50c8e1c3c29c81550ed64734567467d895a04840e78375000a2a5c5658a8f154e049c1958a111baa24d4274c539159d12b633e84e902421174256872916622a745a047298b9624e46798c448cfb048427481cf170a2bc45aa8b770bb60cac228809889d313a42ef812106ea001422e867d16622c049d389891c1e2c94432871788ca0da46f2467d89d2177c09089391fb224ba274c121039e2ddc5aa832b08a219f47ec8b7e8243048456e8121039e13a45c58c631a7a2d1a274c1cf02422e2c22e85df168e2f2441888170ff220bc3428b0f18bd04860e7812109d22a5c1ba800515ae3fd46a244e982422a9c0e78a9705e62a3c22e85df0afa441450844ad97862c042e59234824312b40908375000a3fd427485cb10fe265a274c45d246a1ca2256c121095a0dd40028ff516022eac2e59252895b04841ba80051fea224c3b593130e2e055427485cb0e622c9429c84ac89d3238c40489b48243073c6338ba716aa17744fb8b8515e24e8409088ad092a1fe42744c67839e2e9c626c22317092e9e2ee8ba698731fe445690a116fd2e9e0e78fd9024327dc2fc88ad0ff204824aac44f0bbe17248509235116e25545d34a9da52639f470740f5953a113c22a8ac0815f0adc07a80c5015d2f3e5a091e1164928365d59253154d26d68b38a8f24a62c9249ac103229524c67ec80b69147115445144a58bd6129246ac7bd18750b6e16d875090bf1ef459847638c5a1da43b18639121204ac11b86bc8fff4d04456424f844208947a9926e808f49bc023824e8e2b3c7c31c425181260942168c2d10f491a1621c85cb04050fae1f582fa8a3722b43fc88ab1cee172c87790131755143e0a1850f02750fa621d90ac839f0dd47718005800a073c1f4874b06a6100495343e9800a2104001829d005200140e783e9213e146a31dc5050bf1146e179826515b90fa620085db152e146c22f8369200622ac8e483e9193e0bcc15d85fa8a37351454b4505a00622aa1f4cad1104a2832179c5cb151d0b762fe82bb95ba14fc50841cf8006001414e8029039e49ac200883d08b245fc40b87f90576427c64d82dd0ed60bca182c5d301fa03dc30e8daf002d0bce2e584010f6e10ec1a8893527be10941ce8155040610e477f42dd8b9645fc40b888f0f6e01b416e92bb0ede0c1215dc83d0eba03b422c917f1036210c40b87f90f6e1a1477f910f1356326c3d4819f08b20b74282806d0b7640fc2d1822e839f00a4002843b0bb6165414e80030e2a11640cf917f19d6206473d85bb0fba22ac282859d0bfa1dbc25c853705e6117c42f863b07d2125403893ad039e427c3ff936d057614c2179c45919d645fc40e88fd0b92172c43a851b05e621fe6a08b248a37165480e851a90eb45046154715800a000c14e843b0e2a429c43a8c9f13ee26ba43ac937135d1ffe1b4840124c6117c21d925d24ca08ac4c047158006088c01442f3880210ec3ff42239a822dc2090caf116fe20bc5aa40ad986a14fc5344005815a1ef4056800500520a741118121089a45045628c9f151e172c21989e2824311342ed8ad30b924504466938b253a2b141798a11136a034c0904223800a000c54b40ad95960016001829d005202b400287bd044513668bf8819009e205c4478714844700145bb8223203a2b3426c86d108b2067c82e8537243a30ec2d1937d14e1136680e8459033e1edc566905d0a6e45fc40b87f917662cc48878a710ed61ab46f7835518421d0436b8d3684472ddc22c8005044631048bf8819009e205c44782dd16621dbc1e487b702ba1362111ce6916ee088c002471585ba19163b784d9a59e439c1ec83058ea61e82111c4430f6e0f2422c917f10321f74027881b1086205c447819f18822ecc2b282dd20da1dbc1118a7119760554967857b21ce07941ec84d90ea61e7c3558c3a8447116407687a9135500162ed8223089a0c140cf8ceb22fe24e42dd881b103239ec42187dd10ca22ac2ce81850e2a407432286d10496277c00282a5144a0c8c93980ed088e209e43f82f88e2b33ac61c882727590c161118715203a27dc9d088ad116e1fe443783050da221d45784715844624dc9d088ad116e1fe443783051cd2) (ReplayFast.packedGroup 6 0xe6c1c7426781ea007c18382c107363a7c2e383b1076e099c63143b7886203d474f85c706563d8a1d8cbc3175603d474f85c7089e06a416a42678862113c16a8f630352099a1cdc17b08860da42328715251d0e3e8a08baa860f03d400f817b2116007c16080b701ea49a42ef91ef060e47242fd8c3f0a7e29aa183c8ab1cf647844878c20858303d4045801e84e70fb41834039889e10c42ef85f91ec600d41398039115509ce21885df0bf23d8c4ec8267865630d2118c5c9177d058e3fc88ad235502d6195807c80ef172c093844f071e08c41db401f9dc601dc5aa8077003e4eb407a8b01148a2efc75e8bb3200a02d45e48343089e177c2fc8035115627641ec8159a6462eaa05ac98f148a177c1768163020617ec8c385930a6e2f0c4998bb880ef3b8c03b8af1087201dc00f93ad1dc603d451a8ebd16ee465c3f4888d08a201f445588ad0ede1fe4954826705822dc41d5885880fb177422889f280ef007c9d6807700fa177c2fc88ab1cf603d45128ebd06862cc4218938b1cba038c0cc83eb13b22c92003c5df0bf222b445582d5225a4f9c42c8059000d01f69d685df0bf222b43fc9167255202d405d843900ee22ac73d837501ea07640ac8273089e4e2c37c8e5d00b2051c4ec83e310aa4f9c03e427381ea3af42ef85f9115639ec1b280e304e505669d685df0bf201dc00f82ed14f2244499e816314e101de9d685df0bf222dc437801f01ea01dc5128b471d7a383c5984077a75a177c2fc88ad0ff222ac73d801f05da4aa48b380bb00ee29e4488815901e101de2ef85f9116e21bc07a8ebd00ee31047078c5e80ef177c2fc88ad0ff2459c0ac80f51d7a4aa405d8439116e21bc4558e7b05da101c03b8f631c1e0c6c1609323076e30d203bc9d101e1007e00f839b0bbe4eb42fc88ab1cf603d4203807708ba45dc528876f0332123c1d88af680ef0e6c2ef93ad0bf222ac07a8115080e01dc05b89b70bbe146c2fc40778736007c2ef93ad0bf222ac07a840707de01dc5d5401f8736177c9d685f9116e21bc2d59105115639ec07a8115080e129405b8b3123c2118400f8b24894b0e6c07a840707de177c88293ad164a115416a8199076245da1cdc39b1dc62bc4252933d1dc612b627f8b8a894b4eb47718af121de1fe44338cb488d7114497c43ef8f0a244a1cdcee316a903c652880f106c90e262fe85f90a7e234216ec5cb16010abe1c482ae8577039c5bd426ba02630aa12dc5c9239215947ce422394d202b48808baa81eb03d41ba800504d603ae11181cf01ea0dd400280eb1289088e07a8375000a20cc0e780f500c6096a0e7c0f506ea00141588223039e21ec0e787b701ea0dd480b8004839f03d41ba80050562073c111c6d113bd073e07a8375000a20cc2f88375000a03d46f587c9039e088c15d8595033e07446894223839e088c15dc0f510fa0dd400280f504d70ac419a80d71d5d096e0e78d48847308dc1b483ef0c5a08e409589090d7903e6350886481eb03d41ba8005267a03e44a280f501f2073c1ba8005267a09ac80e82f304b509ae07c80f502420dd400281cf267a096e2ee85f911562a5c38b8a97154e2b2c562843113b2465a090c5c915a504663de8c4081f303d407c81190f7a0dd400281cf267a40747e681550f6e32940908c41188a0f240b9c45d09b10486956825b0f7a177c99e87b71882308422a819d1096228c67388190a6e0f6402781e5067a1ab403c873f0e860a848ec8f18823303e43de80f506ea001499e80f90f6e04642ef81211fb21dac0e7885f197e05cc1f7818911aa09ac6f7874884d714ec16d41898d5625920b9cc45033e2c52090c0f90f7a0dd400280f501f20464090933d02e6067c9d685df0f6e217c65f8c4102ba20bc404880d112a013c44886451d4d05ce1ba8005267a3112090d33d197e1ef43db933d10be4ab49d685df188220bc40487f91cf622b442585f70a6e30841f7862d0ec61e14095846b0f3e108c352871d0c5504660e780f506ea001499e8ca501f3046407c812106ea00140b9901d0312243c16e418986ea001407a80f9023205cc7e6844f0bbe494c2fc87e927160b5402b88b70ede038c0cc86d710de4cbc34c8189141a16ac534826b140105ce49c93a71392243c592411981f2048408c901d0792494c0b9411982422b3407c845d02420dd4002925322ee0b543b781990232308215bcc011ab109ce2fc88ad0ff244149548a7101620d0c46741739f9a05cc87d845d06ea001416a912d22ee0664071876f265e005c610818988ca09cc4e940f9839e03e480e89370bba073c0908375000a17e445b886f16ee2d543f484310ede46b40c440f98242073c5bb8af113ee17740e78375000a17e445b886f0fd203e43b7818984ce2dc2090c0f506ea4cf400240fba5fe07aa07ac0f510f603d409087b708860dd4856800481eb04840c4901d094a03ec15d8ad30b923f340b990fb08862b5c15b80f485770dd400284a50242407407d90fb09860aea07dc0fb024206247e68173203a129487d8443056e0b742568984856f0dd4002846506d20fbc78f863919620e6c15b801704e633f44fd44ad85ba494c6108955185503ee0908fcd02e6407425290fb06ea001412d867d015e005c07d87ca85bb177c2e483c9177e334c6154189894a048433481891186427c1ba800508c2)))) (q (q (ReplayFast.packedGroup 6 0x4d1c62045678dae423c356873c89ff002c4f584ff232e22b4296c7f9268e2dfa27fc42f00162b7c2ee845100fa00d418e83db15c2366c5724205800e2b8c4f58b4b0bba465c22883b7040a13fc02b4521889e177c2178f630bf20b5401a88b703320f6c43784ea8a372b7c05a8aee8a0b001c5b480b5169505d60038b1916262bd40ba8ae289ff0a744cc8b6089d7033c6c18ca31869025e0da93428017025c00581b3016e134e2e985ed036e159c2d885a91d2502a61ae83db26b5002e3e3800b012e134c05484eb0a6e14ec27f8bb889d7002c2758c01208913ae27585cb09a602a400385b30bb617ec45b886f115639dc5d9901311ea2c444708bab0ede2e5c1ec936489d72c04054c0a9218a002a054c4d3001613ac05483b50a7614dc04b84ff187502a629d8537012e02a427f8b268153025c29d85db08a2008c4328e770f661b5c29b8b370bde258405444ff8bde25844f780a98a5a02a436a44fda4ea000a275c4d30bb6440459884e588a2445c01144a5894a29c2269c00b218a06cc53881b3001617bc93a8cbd000612961d88a68892b14fc2e584331351123e05086b1053e3b8427e400b812e06cc2f78ee3091e118c20686bb2536002c04a869c891f17c427544038eb205c40fa43b7889a0eda1f7c53702850ede18e80988757103404d835124520dca01dc00703c21aba007d10b036e148400681790076003a04bc7c7012d0e3e1918098812f0eac1db8097235e3b8c0018437071e17741d48bad17ae443c880845b101214dc29d8e770af230da1d4c5dd0b9611441da8835171e19fc58883230a8e21946448e770a7615e45da438f876e3b8c0018437012e46bc1d581b3149a28fc535845b030a0a9c6a788670faa298c1ad846714dd025e1db83ab03660e3c77183a907de02dc23192df177e177488791010e6a202429d8e772026308c04b8c2887df000c21b85cb17ae2eb42ee845b054e443c642880906b60d7473b8c1b0f6206d423383fb20010ea67718003075606cc5268a7b075228fa1c7c3b70b960eac0d98433016e176c1f78003071e11441da83b1171e2e945888323036a119c1fd88650c8e32241108e7702aa14ec083867903ee2ed43b78de901190e3e1f78003076e10cc1d581b3149a114451f8185063a0a9c1c7886510b206d4233910d07f620fc6f343ef876e0eac00383ef076a2e741d8923117490fbe1d581b3000e296c1d8923114c50ede1d581b315f6287c1db91af1652114401188651cee1c2436b889d166614ec9d689ac876f0eac57d800716262ce47718b0525be2c7c6e1901287570edc2ee817b268e1fe445690a0840b114421988ab115a22dc73b87f910de19e410285d925f20eac6dc43e3800e176c8e488ab115a39dc3fc934708a2404c04c8a5506522e621dbd2df076e0f8c8d78b3087c717240d985dd0bf222ac73b80b720262c921dbc5ef197a3b8c00181b308a217242ee842f08da215c01a8af907b6286a1d8d0131cd621aa04bc6ab012d0ea696f838f94c6370c2b942cb968e14fc5124273836a36fa067c7d7019d099e081813a849f0ec42fa4047844a011c1274223915639dc8098ac482f73b8c001401f8352185a003c17b000e0dd400f800301ea3f3c4fb417b844605ec0038375003e00a42ed8003042e17e445b886f030a2dda111c00706ea007c001821701ea088c03089ae8447001c1ba801f0006085c07a90c5059505ee0038375003e000c5aa400781ea001c934817b04460dd407a8007003e085c01485db0b2a4a742fc88b710de06145388273060d05ee1ba80f5000e05ec00f821708b2101c94e82d5033207c4522422386ea03d4003817b003e085c2038029218a07ec111845905aa06a41328c34844705ec2218e2305163ee2003c375003e085c22c80f50052176c00385cb275a0b740c18223159a4e9c18e8185245e1f4443288f104cd088e24a83e2800f0e3c1ba801f042e00a411183a9074a176c2fc88b710de061459885db0bf222b43fc82a7200a139405d845905aa069c89680ef000e37e21d4c375003e085c014838f044611642ed82d50bf206a445b886f030a3082111c01f0446117c1b4837501ea101c01485db0c75088e1ba801f042e116401480f5253a0b540d4822300c229a2111c375003e00a42ed85f9042e116416a81a9071e03d411184d316490e3e1c783a906ea007c10b845917664e9c4f143a986d20dd407a8407003e00a421d8821075247245df43a988be0da4282438f86ea007c1c78028874749a49d640078ee2001a1b6c66523d90aae18f898a84cf026c2014253988a06a46104239889e0eda00fc0f5003e0ea4129876b080e060c77188bb04ce0aac0fa81511f26075c2b4823884cf17c407a801f07521dac20382671d2e0a3c4df426781ea0ea4129840703061dac4d883a308761184410836d06d6099a1f1d14116490ede8a785ab1501088e1118b2484cf18cc1e38ef2803f03d400f840715e6099a1d8c8ab1cee0b065b890131709099e771826701ea007c1d883b7058202dc1f183eba3922dfa1f1c39b116e21bc4558e771966404c51643b79dc6099c5aa43b19dc6099c8f78b76860f0ec4622426781ea007c183826721223a7a183c01f01ea49a400f826701ea43141cd82c1016e0c1c1d884310bbe17e47b183291a290ec68a08c20860f007c07a82c1016e) (ReplayFast.packedGroup 6 0x219476e83d9102e1fe472f815503f6049c003818514be02f4435809514d2294c08e83c6814b002c5aa80810016029451780770b9611ac43387f912de161a052c00b16aa020403b85cb0016001c052886710da1fe443190ef0a1a28cc7ec80efa30e02da052c0a50016020403b802f01c6001c077810908a221ac21985cb22ca11dc516831b04d220a456a40ef9456008c194844b1b922d8429d909716c50296005808100ee04c451a408180ee00bc04080e30b964e2a040c00b16aa00bc0058077010203bc2bc855f000e02942e98305001a338c84740a58a5a029208ec1af1b95020603b8433005e002c081816301022d4c5a4844d0b4d020608185cb0016001c22892f910ca219c73b87f90b0e02c408e862b100e023c0408bf2823b2da448c829c81df040c0174077805e038c00380ef0b52177c227821d1cf6207443288fd023a285457a842f10d611dc57b831b00ee2be208ec44f086216ac0c292f92252286450b831b07b601dc50d40ef805e16a42ef80e3089e087473d886502062c040c28b0c80ef42e436b8310805f01dc5d985dd01de4414017807714e103be598807781de01dc093800b005e051c2a3817503b60c6c5138d0d023a1bac3748889014204a20edc451024e001c5a584330b9617a432384770a7605944338b4f16a21fe42d841758b9633520a3c127001604c424a8b528263049c2e580b921de0ca48b2911b101e112c1ec87f717161cd429f85db026202dc03c81f9037a2dc203bc14701de00bc03b8a450a8e10cc2e5800702ea076c18e8567040a291c1fb823f1cbe161c9a38155058a29340fd85d3012a338c698423f8bbe440a102c0070b9610cc0ba81db063619ac53d823f040a0f64446423fa662151c375853106260e9c3358a7b118a12942648465222908162b380bd26460f8c53141759ec60c7414e86eb0cd643b453d914114a901de01780ef028e177c219800702ea28e452188c100ee28dc51d823f0636081211fc5df0866230422785cb0c8e11dc0b0815710ca219c078930482eb001c0ba856703b60c6c51e832b14ce08161fb858283b710cc2e58f6282eb05ac52e4147801600bc51a40ef960205d42d480ef065216ac4368863028e17f429d93ad166e36a46ac872d0da9051e2d4814701dd05d658080ef0b5216ac436886308f62d1a0a3c32908623d8a077c02f1449033e0058a34817b20249a38a78805f375c017405981de1b7c36e8361048100be0a380bd00b20454067802f02ea312a017c5df0b9617e445687f9000e260c5cd8b8d137a444c22c802f225a0b54077885a82eb045405e80cf02d7177c2e585f904ca02ea0a3c0cf0b9602f42ef85f9115a1fe44558e7b05da016408a800714a20d9405d898319822e6a05dc8ab1cf6294445687f90b9610e434292a90176051c078ce7b08ba08cc07840cf80b22cc205ec00b00b22dda05ac42f118102964338d32810311448a7886512f22d7a03ec00b16a9016605a811503b2001c2e980bd00fa177c22780a502d6172c0678b0b129e2bfc58c82a71a9e10c497c8c3510ca219c73d88591072397410e835f00b203bc4a3823f06ee020404d83f718e505ae05a80bd00fa029422785df0bf20b5445681db03321fe42178521006a105472f40a5889e15d405285cb019e05ac217847710ca39dc85d8b0c82d715d405285cb0bb102962ef81d927161e042fc8059115a22dc3fc886f1c1e05ac21785211ec6397c2c3832502c2055c05289770c6101f600580bd02c627dc03e40bd816a05d405e82050b962d1a102c0bd05ba02f42e585d9040a17f4227914f10ca39ec72e81990a7214dc73b832b015e19e485c876f0dae14cc3c588c50a62132459a82f705f9132699284c904110bf61d38ebb163902f62ef85750bf202f40ed84eb0a41076e00384ff163102f62ef85f9116e21bc45687f9089e0b540cc938b03b2383c0b5842f0a4221ac7b18e5f0b0e058405280bd0fda076c6c1897e82d701640038ca112f6397c2c3802f028e05ac05286ca82eb002c4fb80b500162e2c0ba807d0dfe3cda03ec00b00f905d617e85fd115a1fe40ba800b0a362bbc5bc85050b0d146e2fe88ad0ff205d4005851b15be2d3c2d8c8eb0b0d146e195877a8a0b02c440341758016001c0ba853916d22bbc2e58fd91706114402b917707621b5c3b7830316dd05d60ba82fd8b9616a20bac5fd116e21bc45687f90ba6002c00385490a0a146c2178e5f0b0e02c428c804d1a5e0dfc47040b5816a310405a82fd0bbe2adc0ba42fd80162dda0bac5f9115a1fe40038b31268e2ffa05ac0b505fa05d22b3cd4f00ef10cc435807710c90bf617e84eb8866172c22785df0df20b542fc83d90332218445642fd96024eb417e855f089e177c00388ab116e39dc43792f90636026c09f85670f6505d605a84eb02e9160e71484291ffd13fe21985cb115622b445b8e7b0ff221bc72e82030b0644a2275c4330b96113c2ef86f905aa17e41ec8199115a1fe47d3820282eb05d405a4205889e22ac45b8e7b10de397443592f9033213aa0bac00b0b6205d205ac0b5001613fc102462b88a2191c0b28b7d11162d6205ac00b016a15e20b1c69316b902d600589eb0a3602d43908b50816b27ac28d8163016a2df20b1c163268d185e0038ba28bb3001c58d45b1a75a14822d4c00b15e115e60038b6a8ad3)) (q (ReplayFast.packedGroup 6 0x2c00380b70bba05d40d28053253a02f431b8be0817b007420685c9017a069494e91c9115639ec73b8565094218dc5f989a106ca294485c8fbb01ca03a40d386d90fa5014e00e800b00a62dea0d2d1c9115639dc00e800b146a197c5298d1508c2090a0bacb6b14be4a7431b829c80a718dc029402b8056039e862801c80ab47244558e7b003a10342e4808300162bc48f08b25144a4a745868341264500ae00e840d0b92020c005802b086a01542ee8af105e22c342308339086a01542e485f915e222ac45682f1161a4c8c98680e680ab17240b28091169900ae0418175003a11b4206800700aa00aa02ece1b1c4e15dc680402b83b235646b683e710aa341478088c700ba34c4163802b1b42025431a865d1b4a4ebc6be405d80ba025413d828f04ba4dc46a38d9f0c82368433893fc80bb07ec0fc80490362065202ac40d08da07646b683e710aa214c7808e8f00aa34c40158281052a351c6cf805d1dfa343c0f68cf6805707ec0fc8c7b036200ac0ca82490096194c6be4055809a09e4145828d1afa351c63d80551b3d05d600380b70bb62c6c8828a5e82d32dd40fd416786a20dca0acd09f003904ee2ef9243268d039e3fc8b25268e30aa048c5df0ffe17e2041c01d010605640738007081a31fc806835101360dcc1ea83ab0fbe37b4151408381ce00740038083081a40341a8809b06e602041ea81b1032a010c024813b0546040c3ef4083881a20040de8785024a020c22f9145013a02446f483a70f99058e6a9918c82b310fc0a3c40d216d039e00e909f003a018400e800701ce051c0ac85df275a04540b185f9115a1fe49a3816b18bd058e20693ad168e058c4c6809d0ab207e40d78195009622820b1c45d08be177c59b8539133a17d458688ab067e42dc73d8e770842108c2b8870901c61b5c80a41598bbe4eb40ac85f9115622b473b87f9268e09ac62c415996822c9400f8b3c828f039c08a8007163605ac60c413197ee450460940e781ce0074206800b000e04c45bd898d013a07e40d78195081a26340258559114104c6005801d01ce001c029833f013609a41b940e7803a002c00380e716f64eb45c585dd0a72093a073c40d131a02749bf81f90292075a05ed1c9115a223c2b2800704b615ec1c183850a11020604d935c806b177401a402f889e10c44f1402787d62e1200ec027003a2eca013c0e71fb2039c005802f010200742ee802714e202f41e485fb0a760aa461d40e7801600bc040801d004e29c405e92730262039c61d4131810202dc017801d004e002c04080bd2392310205eca710de6177445588ad1cf639dc5bb924706ca29448d190b901c6039436b8673021202f47ec8e7721721b5c73d8a5103320d94071845d17be094c2a389ff093614c205ec3c910ba165c05e41098d6a1b8442388d6817b498405b4027803a312c01389b90179009e08480bd003a177445588ad1092312c73b90b9234619cc00e8e7b06ca03a40728a51248e001c5ff86d9086a27445ef80271842094c1ae81a50d421dcc7ec85eb04820e1c1e48c41198e059c3e94109801600745bb40bd803a0204538402788ba1c1200ec109005e04c400e80e7017a009c9398bb8803b009c05e807d028e21940138131017a042403e800703c2177c9178081003a24c20a3c44f000e078423b832f179104c60058027021204c42ef82310bf104c65a885c9232d042605e8027001622ac73d8b55234a113c45b886f1156001c0f08b97225211dc4ec83d90636056205ec02701022912013c081028e02dc7ec8081028e02dc05e81090b56219473d8e77004e17ac4fe40278102051c05b80bd0bbe113c08485ab10ca39ec10e80e310da218c8a58027130e1dfc62a40278102051c05b802f0bae02f42ef844f021216ac4328e7b043a038c2f5930301d2039472e8867109239dc218922f03fa076400388dd0b920e3433c87090d8a08cc0988c0f265e1ddc3b986d9099a0d741ed81a50482005c1c380270d9605a20a3c0bd0bbe04242d5886510da218c218922f028e007673d91e1089e00bc23d85fd0a6e14ec0b180e7184e0fec00e416397e61c1461a4147817a04242d5886d10c647244328e7b23c2177c2278431245e04c65f3870518550426040802f02123f6405b80bd089e177c218800714be12941fd81310a8e039c00e8865030a11dc529831b12d500762ef8e7b1cee007410e870912d2356a098c44f086208e45408865118218845294109817a020408480b70bd6271c2ef8afd086208e4540886506560f2c9e384c506b1042604080bd0862001c4e3844f14be29e425291c907f622ac7b189e30636276a067c40f014236ea05ec109017a00bc00580cf09ca14ec15d8b7e819f033c2724109817a03be19484310b9217ca067c53f171502f604080ce806b114401a4081805e01de514842313d205b496880d52316152483588f9011a225a029c05316bd00be005802f00ee020405e8b770b96038c5d980ef102e0d92077c7f921de29c205ec08100ee00bc07781091fb202f408e83068213038c0038365102e1fe42b48bfe81df002c03b8b76817b152418240a5853a4d1c5eb4081966201de05e8077014a177c01780e3089e087473d88651dba0f6440b87f91cbe055445581270102001c51c886b1476451407740bd814a020403b85df005e038c227821d1cf6) (q (ReplayFast.packedGroup 6 0x93e1dc8249805e250c1248b311a8233b45924249805e250c2ed83e1085e2484578823982ee3e3a017c1b1048200bc66781b1005e427c5478ab5086e116c3e18e0d154e0a9c8bc8a971a8a117c1fa8e050fb107b656980a9816247ac567402f836203d455f81b1159602a411c802f036203d454b8d45007f0b4c1a186ad04d20fe414d803f009a2492017c0d50abe176c2ca81b1152e2ad46a291c7005e2a9c090818523d621941fc81ec847302a4124834303620bcc2178a97151e351411c87d8849306c417980a9049200be54b8ab5005e2a9a124c34f0362157c35682f31f8e1b5c12488cd155509260d88ab5089a06c41798056848706c454740a9877202a2102c34301fe37c2054c1b10b2a08141a180ff242e13c4054420586aa090c12781b1040a2aac9bd8248840b090c12785db03620ec454383b70b2a06c49bd8204849f06c454f83b11ac1090e2af824284932b046e1868a8487035c505424181ea2afa11fc1b11595086618d821884734c8c1ec80348433450401a80391989085e3528742840b2abc55583b1155108060d88a968153066405441fd9dc62a5a054cac5159602a456b41ed88ba39ec73b858f043a42e403a8d5a83b7110441041cf8e1636c20b1c5dd0b96058a0a3c6d126fa051a0d8c01d034f026c2a48948834b0cd46c64197863a36b20c7c5c90efd06062a4889682eb151c4f741718f7209920b5c437267d059e227847082b317bc36041478abe1a3a085c5cd2575039e2ca8200818710fc1c840bb81fa1f2a059c29d179502760ec81ce800b0dd4002402986ea00a2041c0cb056501f61ba821680e7030c6c04061863a154202dc31d00b500ae3df88dc803b02742ef801d0106172c015807d000e2ee48f580b11746440c4de405391d626f200ec061003a01f40298a45179214ec2a38b8080a701f4015800b0106007420680611fb202dc8c388ad16aa1fe44558e7b23c2172c0038a451746263c5d591ed086e444c4de845f2006378c0b0815701660d6c36c805280c30074015807d00c201cc2a48bc917422ee204ec00b00fa2d52041c07d003a00ac8ab8b0080fb0074206807d013a12243b780830176172c015845d234644cc47b85370ff22564954409d810602ec04e85df220a05ac54040bb803a1034015807d0106455c05d80e7249e12243b387610ede1f0c81580ed161a153431983410e7d039e04e801d0056455c04180bb00fa2d1c4128b0d21e602dc8a08ff5164902ee04e801d0056455c512409d8056007403e8073813a10340fc898d02e21564254882309f201cc30e407d8176020c073807d0bbe441453a40bb8176020c2ef80e70b9600ac00e8007081a1f0c4ad83530d5a1e9486f876f0d1a1a54085853725d102ee04185df01ce273404180e70b96177c03e8a8106b217ec4558e770016197c05d40e7800e007401580e7081a1f0c4ad83530d5a1e9486f868d0d2a151c08540e7803a00ac041807d22ae28945a38825161a3fd45929141126101f600e8061003a020c2ef802b0016001c1a8809b00fa10b404083d50332055407385cb040620243fc8e7b115a08642fd80e307dd039e015801d01361024003835106e60204038869d07aa002c03e841f0842020c8ab8b3701ce0a8c34886a90d464f0c9a98021028e2d1c8ab8539161a0c8438840e7809a02f413e85ad139d020e00e90c50105023e8718725276d020e0058b8b0016020c07385dd011d039e00e802b22ae16a2047c7351469020e00e8007011e0d443588082811f026c00e840906a2403401591570016001c0b3808107aa27dc03e80710842107c10480e705461e3c35486a326a6008404781478dda373a073c3d50102026c0b38409009a09f405e85ad139e2dea047c08f16bd02f613e8dec80fb051c80683510812026c509837301020f54038818102e2075c77d87df0c4a1042029ce7b08ba0d941578858805700ac5df80e700562f2405e802b00a601f400e85c9148a239431b8b96819f39ec52884b90b320f2c05b40bd82b201f2041c54f019d01f601580530c2e2c0402ac4370179014e03e802b803a431402a8083005600740298c5f104a18dc5f340838056002c5bf40558056020c53c40538056020c0058a7916fe177c8828b3c8057014c015801d000e103492787c30d5611bc330866300aa10fc6fa8ffd091d01560158053003a493c3e18007081a1aac23786630cc2196c0418055016e30b40ba86eb032d05d600e840d091d0156003800b003a020c0158053081a12243b781750bb6441402a4175946a289452f93471e1e2022029c01d02ea00ac20681a70106014c0c781b1034a02da0d8c5c908ba177c2b2929d225a45dc02b8fbb01ca19cc084418f80a6007420685df0b9214fc2fd88ab1cf602840c781f880a70074206805314f606963f181a480a70074206800b00a602842ff81f902da207c43b41a78016020c51a85c9171614fc2ee81a712ba2d7a0d3c01d0c6e05d20d2d2d110ee03243d7417582ea06940d38435017a17240ba85df003a020c01582cb05e217ec58688ab1cf62e547fa8bce834f177c003910516350696003808302ea297c21a80bd144905d60058083146a12b457840bd8b920594048402b803a43140154053946a007c534402b803a00ac029840d0fc64b4443b80c90c5e03648274053810600ac00e840d0b92) (ReplayFast.packedGroup 6 0x2b3442f80cd008e21f42ed805d0f6e116c0e6811904ca4d1c161853b10121d4c46a8e770d5648f481d879c839b011c36880cd10fa49ac02e92f50f2e02c446a821d1379011e93580470d6d04be1ed82ae808f49ac65f87bd04920a9c02e831f008e49ac1ba80cd0f6e25142eb85dd08b604bc08c83c902be151c0e68ca50bde0a0c35f86c70d9a093c46a86ab055202dc1318c21045637fc1fc879e849f057c21a818f049e22b445780b11072223c0278519059e08b424f83810afd0a0e93589450a8e17742eb805d019a1edc92a851d277202c406d80c9049e235415484ab016e182c1318c2108ce19441fc8962849f063c3fd88a4839b251408c831f019a1edc16e85a309b21b5c46a889d016d04be22d85dd063e03343db806911aa14ec03f8d55194a151c2f7817512c249542998f9f0256038c25c81cd025e02dc3f987f7107e22544588f570bee1ea42dd938480d31aac2ab84ed09520d8c27b80690c5e208a124c7bd008e49ac12487c71949092602e831f24d61edc8d282dd102e1b5c3d4824f0a8e49541308da6808f49ac65f926b10be0a9c02e831f086a49ac124845b0f7a172c87780b9004a3214404880f040e1afc73d883b234a0b341be80cd194a0a542a385ef08ce0fe4023822719521c946784249a4d632fc935885f054e017418f843508b61ef493585cb21de3214404835d1cf620fc8d28ca51842103c23381b51bce443210ec89b027505f622f83f5117105963fc89bc8277176c3bf412987f635a202ec0cd0f6e1d24178812905060bf40a68a25177624a40ad880d009e017405b813b14d20d741ee84bf03d608f403c84fa82770fd493384211295017617e80cd0e9205345128929101a2244404815b086e2eec1ba824914d20fd42de813b060a06441618565148a1d4c2bd845b054e127c42c837b00b904ee06687490a8e17bc3db896102ea2ef2094c12905060bf42a391c70bae03343a4843f146a17741ba87b7060e055410980db19c60d4c20586ad12960a6c344924082530bc409480cd1776289451a84590bba1d243db82fd1b7a24a40ad80b7278a20245348e7b08be1e141fa902d12fa086a094c547019a28941788a3508b217743a487b7081a04a405b85eb1fb20c149a3813b1012066473d821d01c6498437181650f4227542a24165819a1d243db863f12ae1a941a9874282530cd40668749081a289421b8bbb05e228d422c8129060a05949c19347058604ec2b28a69101220343a9819908be16f444a8891249e29142bd82ef054e135442c8db3270904a62ca80cd0e9210342a38bbb144a0bc451a84590bba1edc09483530d5a1e943a3817c8253174c206854708be16f41a791610a2e02c489a8889096226f44048e7b043606644b1860b0a621ce434086d502510d3e36382612562259a19ac5dd019a1d242068547177628941ba85f7115a1fe48899347137a0c140588f150d363884368804d06fe34c2183c0cd0e921edc9e2894b14d10a0e06687490f6e0a0a182c0cd14f10bf60668a1085e3033452942ef819a29d2132c5cb04c90b768d280ed08b2211216ac40b1a110b1e1a2882c858b10bc1f087f085770cdc76242b38a8e267a157c42f2659033643c887b019a1edc657428b820619aa066c7bd05160334146c7850f6e094e35683f90f4903365ef80cd0052042c129828d13821edc7068295928a308465f885f0e560d74153881112510a363db80cd0052094c70689450216308465f83b9194a212c127881684a71edc145874d0aaa1edc1aa840f0d5a026c129428b819a1ef4622427b984231046498aca819b1edc80580cd10f509e622a858a84cb374462042498b96092212dc42125e5033643c80cc84a718449db40cd84a603d4066810b8f7a2ffa066c0cd10be094c4a2810b0b960e64652845d23e9042e3de80cd10be094c4a281190b9603d43db8e0d0b664af4406889102161d4c5ff82491bde3082055c6eb0156040c92442538f6e0d5420786ad0e8e2cfa124c1a31a8502960528b02819b17c4066909f091905ce0cf8bf3189630640b983e1085e05543d6925d0d0d05ce625915b183103363de824900ee001484f8bff0f6e383465f89450abe175c06a859502e60334652845d22fe205c1d98ecd049e09845ef8f6f06b64d4c30583550e7d093e5ef8ac3184105ce1248077000a427c5ff89450f6e04641e4815f077205cc65242498f6e24f4657887a8473027c001842f07c2176c11c409f877245e40d88acb05e61144177403f8ab2027a017c02f007e0274127909f17fe093c017803f049202742af85db16d6067c9498cf31eda206473d85bb0dae1f74432859d238e12e45d181850a62040c14e424f805e00fc124809d16d634f458d4249807e13f2102c5db0bf222dc437894319e6271457340cd9452107c4f480d5019900fe124824f040a427c06a802f1a8200fc6108b7708ca067c22e92351eda0f2436b8cab21ad00fe0178d410492093c1028375124200fc5b8424f849e092484f80d5005e176c1298bdf16ee116c0cf92350c5216ec1e48817103239ec8e391eb009e1f744558bb3187616742fe8f6f09ba07a41bc81e484a700bc6a0824f0492175c06a83750abe176c1f0842f124200d44e28b7116be24dc43291c71cee2d5484083b31d9a146402d876f0d8e01341ad935300421a7c138835519d1))))) (q (q (q (ReplayFast.packedGroup 6 0x38c45c4047804a0074508401f80fa007c5f3829d00aa2c3200fc01f00fa4eb4105401f94a629e403e845d0052011c22e85df004a21f48e4801f1156128c0128a69144a16f404c8a7080fb00a403e808d17ce1bcc07280b70bbe0094074d0a10bd62962073c02511a50236014807d08ba177c01291a5103a23f43d986d70232001404680e701d202da084c5eb21663012074d1a51cf622ac012870e81cf0094076902b0ede117407691a5004a303c5698875238e0b145df8c41086a0c7c153817c811b469473d88ab004a177c850407d805211748e38047808e29ec22e89c7004a1e6a023c025003a271c91a8a108053011c0148b8a808f011c0148b5f0a7e009448c938911f900ae228802a80f710bc5884047946a00a60128047000e03d4220807d005201ec04691a51cf622ac939914101ce208468183691849039e01291a51cf622ac103408d80f6011c03e802901ea0094003914114ce0da404681db14ed02360128a57239101ee023807d004a209403e837501ce009400380f50bbe01ec0c1906f0db623f47b6881d03320d946c580e32326020c5dd8e570a7203a41ff81f7011a29d2074c025000e11042f887c90b1901ee012802900fa177c83788fd10c6472453c4047808e01ec5f940e588ba177c01285c90aca45dc89680571f761dd4072810880f7011c0e680e910fa02dc7ec80250a7e177c1c685fb115a1fe41138b0d0bbe0a7422e838d00562f7c21f85d70a7e009403d86d713ce038c2f5831726060842113c025003a0a744948735153103a60e6853f008e083c1178ab503ca0934012853f08ba0a742ef85fb2266279c03d88ab115a03a407286d91cf629442cb88830a06089c586422f839a14fc107802508ba011c14e85df071a17ec89989e700f622ac45680e901ca1b6473d8a510b2e220c2818227161a08ae08c8ab4844f1fe421b911327ce1f6a107c0251d49011e0e68025104a083c4c38931039a46940128825041e172c4c3821d1cf622ac2ef914124e630d40238b4718aa2b7418c817307ea2f2422f8435055508760f28b46841f0734105c0252539081e8e48c5e839b073452941e5804a3bc400e41cd94be073453d81e503d705c454041e59fb2271a0e6c0251502197c36d88f711fa3db43fc8863033e47245088a79003a3bc45dd8a251cae26f44758358805710bc0154189889e2e8c55f8e07004505ee0128a5f024e2c6a0bcc02502db06c455f4153813a2ffa02ac02500a9047e012801917920ca423c886910da013c4319273023e315209dc0250bfa0d6408fc61b1109004e0128013003904660128e690039044e3fc8484821728145078329154903ae4408cad05b103361e48ef11599031e012801d000e2afa045c87d003901b64a18a24808f00948d28e7b115626e460c402580da011c012817b194901b6023887b011601b406380cd01d6101c29d80470f6e235435582a903124bac3d280b702321d1c439876f05661e0c6e681cc818f011c012810a8117011c03687b7018e022c1868cbe811701b406380cd022602dc02380250216033407585df05b6022c42f41138b2a03340368047004a042c07585df0f6e0b6c42f84430736133c0e683a304f1031e02380250bbe0a748d28e7b1156031c65f8e690ea2217a063c047004a042c014829d019a03ac1b684a724b6217a036c047019a1d22023c04724d61edc036891b107901b6023926b080203343ae80250f6e03ac03680631bd612dc14e83a30b4608bc1a28b7280db011c93587b71dfe0fa4066804724d61d74075802500520a741b682fe808f49ac3e08025808e21ec06380470f6e1d2c012840b1cc620f42ef806d1dfe49741638155278a32e2036c047004a1edc2058e63107a03343ae843f213a321c8d28819009e206c421845901da031c3a585d706ea0af4153831f05ba0be436b825f00da14dc29d822f113a1ac4491899119c6067c14f80790c964cac0f2406d808e00943db840b1cc620f421f909d190e1164066875d063e469440d884301da0a9c17c825f057a177c063874b0bae3554253807900fe02c411782130d6201b414f4025808e031c3a587b71936044c41e8025190e0ce484e84230b96011c7aa811103323ffc6a18cb880db1f9c33a4025808e03343ae8c9b0f6e031c3a58113107a118c7a08eff0172102c494880d009e203c3fb8809107e056c21b85cb004a0a9c18f86bf114a08bc3cb806d0bba116c3a782e5040e321465c861903d6066408f84168227031c023874b193624a44048e7b019a1d743db91a51096321c65b8cb8818f011c06687b70eba103406391572146410c731806d0892118441e8c870bbe4694076881b1cf6210c455818f045e044c6e28efe82270c6c20682bd054e0be42ff867504be1f9c27a40c78f6e044c02387b720860c6c64d84370b9603343ae840d190e031c23191af256e264421e8eff054e02e48878809101e1fe496f85ef107e20ec4568cb9044e0b3409d845301c608f411782f904be13d2063c047107a177c2e580cd0eba321c92388171cf61fe4455910f137a4d1c77f80b100da21f409d91eb045d004e0a9816d0cee05e400980c682a70f141e68425088a082c0a9820e82f317bc0bc816d0cee0efc33742118c5e0842023c0470f6e0cf43569282839b1ef4610405d8d5622ca023d26b0d6e1ef40238e6924d6) (ReplayFast.packedGroup 6 0x4c0898005004a027c508418fa68e2b4a0bcc5470da205ce0ba8a8b02b24b9a089c0250362007443e80050bde17740018173085e2304540854702261b4454584a502ea047438f4173804a06c45384113804a06c400e887d144a29e4046c0250119004e002814d000a004c089811508b61774001802502f202dc7ec8173085e2c44432886d1cee218c3d986d7113a2b4c0c78ace82f3001400981130bba000c012817902e610bc4608b1110da218c9398add030701a45674179800a004c0898003004a05cc2178b1110da218c8e48ad282e7004c5654113800a00942f783b90226118c97682252536041c50881ad002e156c00e4113800a0ee4012811310fa002c5084113800a000c012809f094a4b7c50840e98b9600ca04bc5d3087a118c2f786bb12c2089406e84b3012e0b5c28f408d82264d1a02cc005004f009400fce55003900160138b5f004e009400f81b1000a2dac074808d00b2009c7ec8109804a2bc44a18b8481d3007c01281b1000a009c5b5808d004e009400f8fd901d200bc5c240e98bba03a421788c1171503a684f8b76811b01640138025003e06c4002808d15e22dac2ee8025187224a2046c059004e009400f81b1000a2dac84f845b0bba24dc0148b7680b3009c00f8055804a0802013c027053a177c012805500b2172c4a189290ff222b42fd8cd117d9016600f802700aa0164586801f1fb20154013909f01aa47ac5f6829d004a00bc490820f17ba14e45ea4059871a11742ef8b0d053a427c0148bde80ab009c012801f008f06c455a4027804a007c0d88005004e011c02a8059004a0424017808d01533f646094059803e009c0238055004a06c40028059004a00bc2ef808d182603a4607408d8b96009421b815b01210166012802f0abe06c40b9405580aa023402c85cb004a06c400285490152409c6098c1921e6395c29c8c068153009440487f91cee1b4c85d8c62811b01642e5802503622b5c56e90f309d2395a02cc5cb004a06c40028ceb011a1fe456e8abf1cae14e405489bc80ab172c01281b1000a01542a4817300b21b4c3fc902702e230620b9c02515ae2b4c55f82910da501662e589a700b205c460840598b96009421b809080ab00942e581b119d6016402a8ad280b305c455e4047804e009400f8047005e0184012802f0bbe2cf40748b40808f009c00f8059008e01867ec8b40808f0094023819f1eda1b6c5a34059a75a05c45a34047804a090a013c025003e06c40028027008e009406a8109213e00bc03e85d708b2177c8e3927d1fb22f0c0f086bf13da304c0cb83e10ffa3e3c9c9806100b6066c02c4109804a00bc073c1b11fb22b5a03ecfd91889011e00f8027008e00940d88005021201f42eb80d50bbe49f47ec91eb0d7e039c21788c118c5039e6088c030a723b1a023c0471fb2427c6224047808e01f6012909f0bbe06c4002819f1eda1b6c0b94029885e039a013c5df08b2009400f802703620014014807d02f2471c2f589ff10ca061468d8ba282f3009400f802f036200148e381e10fc2039c609407d804a06c40138029005e2b5c8e385eb154e27fc4954029804a00bc84f8c450bbe00942f58c4113fe11f2013c025213e177c0d88005005201f4084802702f2306401281b1000a246447e88632142303a0bcc02508b2177c21783e11f1e245c9c9402782f230240138c1082f3177c012842f07c2230437e90a118ad042601285df03622b7405a817880fb427c62583c902e1011e012803ba13e08fa014c025036200a401d8cf31242067c2e48f6d0db6303201dc025036200ec2178abe8077177c01288c115a217242974029804a00a467993790b92207447e8b3a80532b2456380278b9205c200fc01f16be009c002803b003e00a40128a3515e22a5c5b58929128602dc3fc88ad055249cc5bd4027804a0074031887d0076007c0148a35004e009400e86d10a8e1e5c2578b7a804f116c2ed802515e2009c4558e77058216f41c78b76807700ec4988029003e0464012807d007600a400f80471cd200940348b5516ee2dec0c2860124e500ee01d80b7003e24dc2eb802908b6009402b86d7021100ee014801f0232009401d807d887e2a5c6a087c312962dc201dc01f1cd217740128a2f126e00ec5bb4047946a007e014804700fa007c14e8025161a2ad449489430ff22fb42a386d2803f007c49880250306469473d88ab230e00940c18029003e011c8d28e7b115649cc0768b370a8e48744118ccd0da244d20c1ca53008e01f40028029004a2eec5088a2514be33ac4948547199602da03ec0470052009400e887d00fa060c0129141161a2f4c09385bd17bd060e03e8025003a21f4023801f0052469473d88ab24e64504012801d0da21b540128b37184e049c2de8c3a82fb1b443cb407d94a6011c03e8028811b177c0128ee480fb2eec012801d10fa45045128a690b7a2a545384047803e00a402381e514a624c40348ab517c214ec1074047803e24c422c801f0bbe00a40128e69008e4694076881b103239ec42187dd115649cc8a0806900fa33ac0cf85bb0b3a2ee418f82a7104d01f601291a51cf622ac939801d159d011e7348025000e11642ef802914be4504023937919d624840cf820f103216ec7b88f6d0a6e1f745388a4514d21dbc36b859d087e0fd422f8581086a0a9c25c831b0a62)) (q (ReplayFast.packedGroup 6 0x62c2fd402b800a00a48bc808b003e17740098003004a285c4a1892914f61fe47ec88ad21422932014c08b003e004c0028003004a00a47ec80e9128600ac5858d1d160503a60128bd9160e1144074402b800600944a18a1704722c0a014c08b003e1774009800500060cc40b9802b17ba114401441738116004c198801f0bba0014001802502e623cc36b872b13ba2f7a0b9c0251492285c228803282b3004c0028113800600944a18b0c8117007c0028003004a17c41dc814d0116044c7ec80b7123e1f240ac866723f50566002801309822f4a089c005003e025e0a685dd0026000c012838d17be114437a408b800a0ee40098a52803f004c55a8005022645e400985dd004e007c0ac887d011610f40018375012d0566012800b15322acc39a8a848117009c00983310226007c2ee8005004a022c29f85fb115639dc809815925be2f4a0acc013000a000c542808d1559007e00291790026009400f8a068227009c036801302262c3424a8bf28227004c5ef40a5804a002c54c8a85076a2aaa015c013066217740028003004a14fc2fd88ad0ff202942ee802a8117004c002800317ca0234585406d8026294c023c025008d016e00980250116281a013c22b0027009c08a8013000a000c01285ef00b605340368547022625842e98fd902ea02dc87883951286038c03d86d10256131c0ac411380b6004c0368005029a4eb42f78027022a116c2ee8003004a17e402b8df9115a1b5c3b787f9111e43c41ca892901c60434089887d016e22740acc025166e2c0429d807f063e270a089d3ad004a247c5928595167a057c87387c3114e0fd49ab406d804a009c036800500b605342ee85f90bfa172c1cb406d8026001402d814d000622ac4568e770ff22464694405b800a17bc01381150026116c001802500da05644b085d31fb202dc4a181130a8e05d47cf85330e5601ec35f86d102562c042638b31166e0f840cb880506fa016a089c025022612420acc013004e045403685dd000a000c0128159275a1cac0c7927321424e8405b887d02e60ea41548b32831f22b445b87f910de24a44e28b3082b3004c013806d0bba001400180250712044e45588ad116e39dc3fc886f123224a44e28b2e80db00142f780250bae01b408985fd0a6e056406dc17501b505660028113002600940368027022a3f6405b85fd0a7e000c48f8c351896119c26083e1023d044e01280130bba01b4850802724e6045422d80050006044c0ac93a1016e05c436b870911fe21bc4e28173855230da0b8c5470bde3e7c26680b482b3004c0028113238e151c01285dd00da428401392730bde116c00182310792313c1538435063e06146a783e1124621946158f8f00b639dc41f84670dae0d6c3d885330e3e1dbc07181bf07ad044e01285dd00da4284013806f96ae17f2036c0130bae00142f7845b0bba000c01288ab116e39dc43787b3138a1b5c037806d0a8e036e878815901b636ba03dc51709660562037c5dd08b600944558e770f661b5c00285ef004e045403791c721e2043405a807b016d02d61ca85d72606132c2e2862f0ada2ff203dc5dd08b600944558e770f661b5c00980050bde0e5425c90f101c6000c45b886f138a1b7436f87b1115a223c44a883f004e247c3b883c913a231045d9815f20da439c153831f03421d5c17c882b0c4501be4558e77000a000c00988b710de2714036c9191895009e00985dd000a000c0128027029a45e45dd8a2500a7440c4944027804e004c22d85dd000a000c012806f00a623cc1cc86d70e1223dc47e88ff0ff2218c437892921422714594405380de004c22d85dd000a000c029802500d901be009845b0bba001400183b900de014e05b8fd900a501be0098005004e471c1dc85d70a8e17bc22d85dd0006009448f805302ea3e7c87884b900de01ec2dd8a7114d229141f089c500b6119c432835b112a01a42ce88ef233225a490c407b800a004c00183b9004a4e8445b886f138a29c2029c02514e2271c37a4027802617740028003004a009c0a6917900f629ec7ec8053125220243fc8e77115a24644e540539776014a03dcbbb004a250c029c1711445009e009845b0bba00140018025004e172c4a18929006620243fc8e77115a24648508c431fb230fa013c027000a004c22d85dd0006009402988f30c1a1b5c38488fd11fe218c43790a1138a2cbc59487970b262c9a029ca1d016a288a013c005077217740018a71016a2a02009c02700f6001402985dd0bde044c3e181731fb2004c4b0854702ea3e7c878873f00de0d3445382b3098e063a0b9c113004e01ec08a85dd000a000c009817310fa02dc154818f804a2a9c4e68ace82e702345694013804e004c5474113804e01ec00982f30ed9009e002802700a503360c78a8e80f7014c00291791422014c002917900f5025e04b8ebe80f7004c012801d00a6411c5dd81ea80a7044c02980cd004a0014001807b10ce1fe419185dd0026116c54785cb191226f49a3853b03d9033656580538226004c08a8025003a018c43e80050bde116c2ee8003019a10bc460807b10ca219c4368e770ff2218c3d9927323921b5c029854725ce0e540868a6080a700140018c5f043a31542e58052819b0454012801d10fa00142f78003019a151c3688b31011a05cc62040cd804a00740668d168227) (q (ReplayFast.packedGroup 6 0x15c42b802b8ede0f64014c6d70636232a00fc32f0f9d006621e83331aa63afc1604013804a000c476801c8017004c005805b0005004e005909f0026027400c8e691eca00a400f8003004a177422887e900ae00d442b876f0dae0f641ef831b11962fda014c5c9181d007e005909f0075002e0158019002602745b5801303b200a4005801f000600e400c809d004a0b4c7ec8189016d00a600580390032004c04e8003004a2ffc21f83411fb21604098400b803e000c009803905a6006404e80250052002c5b280ef1695002e009809d0032303c00f800300721bcc17680e5001500a60098019013a2dac01c801f000600ec21f8029001500ee00c8153002500e601c80190026027400f8c1916d614fc10780a880730064009809d0006009401d8e6916d6303c5d185c9007100ee00f80190026027460c8bff16d614fc107803b1825007e00c8013013a297a00cc00300a6016400c8003003e03542af828b23d602aa00fc025003e004c4e2886d10c601b493980590032011c0348b7a80db011c51a40598006006493a805880a749d400cc00300a6006402dc0d5015e28a4828861e8033014c7ec8053008e004c00f83e10006009405b89c5123e21a4436804f10c617f405684650032016c54084c1023d016e009801f07c204ea00ccb8b003228d2029c01f085e004c1f08003004a014c2ee8f8f0dae124c012801f0bba004c1f0842f1f1e1b5c029846d013a076400185f10f92016423480ff044228a44f48d770292108c0c983c303a5016601280130bba007c4e2886d10c642840238b7e80a7011c00f842f00260f842eb8003004a17744e28f8f10da1b5c43190a100a62dfc2f68f55022214cc78390f480a7009400985dd003e271443688632142219473b8047000602dc48f85fd00b22d5c0294059804a15cc29f8c2880a714dc53b8a330a7229cc7aa8111124604d2005c00b016d011e0238fd9004a007c009842f0bbe33644908c2f0026014c06a8025003e0f84217912910ca39dc2ef90810ede3e3c36b844f008e000c9c980e3265e1ff40cc85b70c3d014e02380250026007c4908930808f009400f801307c210bc89488651cee177c840876f1f1e1b5c227886d10c642849c980e319b2000c1818c2a80171bac005402980060d0437982ed004a03942c08874803f007c014403b8bba009401d88ab214201ba01dc5eb0bae00941e584cd260626ca018d327090e4c4a014c03100fa004c4f0803100d230ec00185dd004a00bc48f8a71184249cc29d88ab041e22540148b768063000c00989e103b200c413d927516ed00c600189e10bba009462090a111560cf418a800116ed00a623285d7022217bc7aa932f033207140df80310c5e084c2e2826907f210842b1859f079d007e31b80028027046407a8abf005210bc00f85dd0232004c08a8025158a0ec41ed80b71f1e1b5c01d853b113a2b3a01dc0250052177400f8119158a21ac0098115076221b443180b70bf63f64090402982322b2c014893f0005007e00f803b08a200a437985dd0232004c08a800305da0094553802310ca21b473b88630f661b5c02985370a762b3c93a928d152e02dc072804715a5014e08c80250bba17ec09080478232004c012802924e6060a00fc003003e00a608c8013022a0094023805304822b141d8887d0051014e73480c702322b7408c8047002614fc00185dd1cd22b2c2308115004a2a9c562843506ba014c05b80c3152e3f6409085fb11560ce49864053808e0464562845700262b2c21f800308c203d401282230ef2404c8e4927311ee2b4c56787d506c6369c1528e02808f04640098115007639a4014c10b15ba009408c80f508a200a4436886308f6004a01dc1191596000c0fe80339fea000a014d2f9005211da015cee30005009e36b8ff2803f111489f86eb066e119408282ba8027000c00980250362007c01385d701aa3b8c2a48ecd0e5e2a4a013c027003e004c01280e6804f009c00f8025002606c4001802b0bae03542a4810321c22b7414583430dd602ac277813e805700940d8812108a215f456b401f804a004c0d8809f152e0094009802f0bae06c406a800308ba007c0138d4501d6201c5678add154e14e44934027804a00ec009401f804a004c01785d7036203d484f81211596401c0f0801f004d00a62178a9a804f000c01280391541007e0018025239222ac10c8f62802728440018025003a046c51a8005004a4504001801d1c7a004c52f883314d1004e0128003003a046c51a8005004a00740018b870949002e2f59261021e02d2002c025003a06c443e4003802600140018025004e002c015801f22f202dc7ec83310bba014c014401f8056007c0028033073224c2019c02b0016009c00980050006009419885dd01d244444e0818f17be42840198b048057002c01381588017004c00580591569002e0058027003e00142f7801300da05e40524029804e004c586400b802600140128029005645e443e800b156900ae0138013000a00ac08a887d014900ae009804700b500a601380050026000c586808d17cd009e00f80050bde151c2eb80db000a025c013401f800a004c01285dd003e022c0149179005605cc7ec811310fa2fac58387351721044e002801f0116004c089417380260014001833102e622b43fc8929161905ce00980252142) (ReplayFast.packedGroup 6 0x294c5f98b5f065e178c17b8bd30f7611dc1fd88650a96163c73b80752102033c6c3401f8bc6190c917401d802610bc326800314fe2e242f1800300be1edc91740138006004c00e801f0c122fc200fc013003a1824001843f14fe2e240769047178e1f0c7fe8c33158605fa00ec01d0c06004c3e2801d800639a42f08a7f18ca2e245f88bc700be03b436d82a70f6e0d9a009c64d0017000c624400780063a02002c549020617ac05d88510281000e0018ee3004a004c00380f500060914002800b0b96007c00e8b7716e21de43f4401f802603d400280250362001c0018245228220cc610812714d100760018025002620cc003400b80162bc40128013000e03d4001800b000a45044198b24802700740138013199e000a009c01d004e000c00f80130fea00940178c12803f000c0138025003a004c0d8801f005e0a2c0128b67157224e45fc4027803a009c8bc8027003e009400e801317fe05dc480402780262dac0098c19004e009400f85cb08ba15f400e4027804a007c2e5802719e6004c6094027802600940b6801d8bba0074009800b004a14d4014401d8016004c01580270006226443e801d004a2afc6798d410da22dac0298bf68057007c0138013004a00ac0148031024e0ed427e8b4a8063004c5ff401d804e000c012801d122a009400e802b804e004c005800317fe05ec3618b6a804f004c0018025003e172c01585dd1832297c29f873517461694013402b803e004c0148c19092a2ffa014c01314bd009e7718b6a803f004c0058b1a80330fec037401380060094009801f0032177401385cb086e17e445588ad0ff224a4014833f0056115c1ae805710b21b5c1528dc100a900ae01281b1013e2a42014c5dd004a172c2fc88ad0ff224a40d88028804f006400f80250026002c0018027005600c46a080330fea2bc2019c00b15d500c6005917915c9009e009801f004a06c400580270062350401980351fb24eb201ac025002606c42ee80310016063c2fc403380162d02013c00b1649006600f8025002604540058027006600649d68b251a82018200cc115004e00cc012800b24a633cc00c8b20806704540138025036200c60058a8e804f177c00182ed004a172c21b80910bf205840ab88ab115a03c40b2401f804a004c2ee801f0b9617e4012800305da04542e58437115622b43fc89bd222605840ab80f1125206c404f8a96803f004c00f802722f2002c578402b804a06c4005809f1505009e019801f803e3f64013800b132e00d45954027804e004c00f85d30006002c0158657001600944fb8204805700944908acd19e5009e01280130362002c1798058803f177401280130362002c9d68035007617e200cc45d004a13ca009c025004e004c00c85dd003e172c2fc88ad0ff224a42ee80250b9617e44558e7714222b14882901310fa2a9a014cacb158a0f6c446401f804e004c00c800b000600945478a25164a350443e80b7160210d400f85fd029e0b2a00fc00b07ba0d7422b85dd004a22ac45688af1cf639dc424804f10961ec40188af10ede2cdc70c93348033000c012801d000a018c158801f230e22ac73b802908c20062014c025000a007c8c388ab1cee404c2e588ad0ff226f405885db003a000c2528c2108a222343f484950f660f643b78c350d5a45ac36b87a3231e075200fc01f004a007421e80030666118475f8028803f0014005802516620ec45924013803e004c01585cb004a17742fc88ad0ff224a41fa8003142244140288aa68057007c0018339003e002c00180250056000416585fd115639dc0018025022209a487b82e7062500ae7fa8af08027004c00f402980060ac40058025144a2bc46a988ab0bfa49cc165817d166d007e00180250bba00a400f85cb0072114444687e9013200ac02b40398b96177401285f9115a1fe44948aca803f00a4005872b004e000c012803900fa114401a801f05e62d1c4e2886d10c649cc59b92750eb62bc4490899680531774001802500da172c1fd8029004a00740368005230e22b42e587f9137a02c400182b108ca278419b86d112a2058c2108c1516ed00a622887e90132015c3b7802880db000c012801d00161cac036807d08a2007c0458b8700022bc2045c00b168d01f60058b3080df06d41f98402803f009429f801f0bf901b60058a2480b71b946b84059806a2a2201cc00b177600d450e4027801600949d680270bba17e445588ad1cee1fe402c8039268e09aa02cc00b004e2c9459e800b275a00942ee85f9116e21bc43588ab1cee404c002803b10fa115c8bb835d115e013c45688490ff2000c0668a251602057c1ee843501f608b41c38079166e08f419c840b183d00ee005818f1511009e00593ad004a17742fc88ad0ff200ec49480cd00164eb40128003003a004c013802500164eb42ee85f9115a1fe42b4803b807602dc00593ad006a000c5988ff51f2a2bc201dc00b275a00d401d8b3c80a71194158843d0a4e10ac06e80cb06de0c2409c80168077165401d800b275a00942ee85f9115a1fe445588951cee39ec0018565019a2cc43148109008f1e2484390f68077002c9d68003004a007401d802788a2009c02b403b804a0074005800311da2cc201cc87d000a002c01285cb0bf222b43fc892922264d1c4f89105154100d6228842f0bba000c01287e9006a)))) (q (q (ReplayFast.packedGroup 6 0x30643db815b03fe1fe44338d25029d02ee045807324ea009c04c831f24ea10e40ad81ff10121fe441f88670176118c04c82a708b621643a7811b1f2207241f88de68177444408d812f0015027e1918098811701cc00e81ad020245e47c8812d011e046c013828b013e02646a7805880e700a4039808a80cf1ab420290d12376019c313409fa296051a045c029035a003c045809f02720a2c075409f811600a40808f9122f2045409681ad013e0f641ef812901761ab41aa84690dd644541288228813f022c0149179022a04b422880c1035a027c93a8098813f12340618fd9106e02fa045c029018245e408a812d02023e44228800f00f306b40478131023603a402c83df063a027c1cc810e808312d41d0403d8b9a05b2007c64d2216103c0db81f903ea00f408386490ade37f429586b3021a003c9c089a5221209dc8889271235e010406e80cf019a036c093832307b610bc0978d3f1ae6219417a874e808306dc885840f03f207d401e89bb0b8e055403c80e322224e0493891af011604fc08f812908660c8c0b68e61026a02e402080e68117442c20781b703ea1acc083810d04124e040fc803d1376171c0aa911124e246bc07280c70166044c0ab8f6b151a1edc045813481cb4e0400e910b081e06dc0fc81f5007a041c324856f1bfa14ac9c090db0efa26ec2e38155134a0394219816d0f6e04d435682b281cb442c083840f036e07d4359810d0412442422491af01de04640d8835d01fe074c02080e483a710dc15380b910b22024807416d90162c42020c1b713f206dc4d2910b021a442413b8427083e17b40b6804103de1a9c1a4867b0de21df486d4041a216442421285ed036e26940b68ed103a6149429580410d4a1e4c3cc89930de10106768910b055206dc2f6873904ea00e42e08057008226ea0e9d10b0bda06dc4d2816d0b6a37f483a87930f1a170437889bb008209620e6cd6f04a904b6052812c8367404c36d8ec2836306b409686f302c101ce0398101068e45ec90f84270382071c1068e79102506b6771917900161bcc0d6818f0f76481a0d6d179001611443dd834700b210c418d833b013206b408d869710ca11cc1ef81b301d106b619d809902c645e4005834700b210c438c8d4b021106861a38ec0830343ec0c0419b886611c443387f9257e043a0cbc4330c25062e2288d4c82d71f942dc8618822f0f6c1ae816b0b9a0afc08b812e829f023c3e28c4a8217062c0728325027503ee07d814f0216247c073419382720c840a7418f80160c9404c418b86420cac06341898aba00e20c1c13302d105fe1f0815f048d05f619c864d013105ee3129142826b1edc02f87bb02690386193831f01c105e61918433017210740134177875a046a0b9c1f300d61bfc3858e5882db18f44d1823a82cb108491f400380062d6a0b1c0030e250586001861482b3000c504405f8006017a0abc00323cd054e0018eda829f000c551413f8006299209dc003172504e60018ab0826b000c53e413180062d12096c00314d904a60018bd0824f000c591412180062fd208fc0031839046e0018c328233000c61e411380062f8a087c00318b9042e0018bc08213000c630410580062db207fc003188d03ee0018b9e81eb000c55d40f18006302a077c00317f503ae0018ad881d3000c56d40e780062ea2072c003175d03860018bc481bb000c59640db80062c5a067c003144103360018b088197000c5f440c780062f6a061c003168502fe0018c5a8177000c61840b58872193a056c5e5089e0f7c0ce89c91006104c1dd40a98ba23a7c03040a5800631242a980031892179c30280030b9e312204fc4330b0a4afa04ec7b70761025e8238dc51c7a395404b808e8133000c5f8409780061edc5f88091800620945c4408f80063192046c0d719b501d600180750de61934389848d182e318421784510bc206cc5c488c100fa2fc41fd932310ca453c10f8bc681171d4c017407d8006305c0188d63186501d6326806f800631942aa83d5011e0202031c5cd13ad0186326800b00ab193400980b7001e000c30a8e6900aa004c05b845100c21edc02c83290e9a00c403691fd00dd01867348013016e000c228861500da018c030853700b20ca415b406f800648141b2874517e101b60018b8880c7000c0118bc680c3219473d8e77092d01660018bc680af378402b8e4309c638ca02bc4e71c5d014e02980032309015600192c080a7000c5368a41063a293a01dc0030c2a007201cc00318a500d60018bee8067000c0768bf08063000c149401380264324014402b867a103c356802f21be1d1c16840138c9a000c60b802b123a004a017c40f242500ae0018013001629fc30a801f1866357c910401f87f60cf4741826912da237a009c02b2192004c5e6802b20721f1c734802f005643240098b6b17fe3d9400f402f805643240098a5e8057004c01380298006240a013c003182d009600180be80271f1c009401d800629fa009c01d20aa000c5f8801320aa0072009c0030026113400e842f14fe2e2419185e301da48bc8f682f70f6e205c40d8e7b186620e4421886508e21ab40128bc7054e3dbc4d583770dae038416740258d5a009436486cf0251009600183490d5a03b412b873b025a14dc2a6852319be355462984df19b900760018013085e1654228801d17e2) (ReplayFast.packedGroup 6 0x1fe4433833b030a0262097c34700b204d4096817d06ae427c0478131035a17340ae806d22ce04bc4044139813604f407e80f702de422a09ac10f06aa023c0d68351067604b40b183470636407404c80a500da11449d3847710ca04be73b90ba825b0d5405f4127803e0262016c3470059001629e80048247138c002412189c2001208fc4dd0009046626d8004822f135c002411389aa0012086c4bb000901ee2e9807a8203053403640738bd601ca07fcce1030101d623680748157155405540cf819e1272030c11500c103d60528a7081e710c44a340158f22363a004c015001103be24c8f5c81d7424c15140dd81ba388205fc007011d01fe03f800480d705cc03580bf00d61bec3808e1681cb1c94091402d805a142a06ec2b5192d015e02b85010009036e2b5893b11d1033e0ee81df18d503366ae8d970e1636aa043c0871e59001e379848d0f6e1bcc00340a9a016007204fc9cf000900e62f286db21760f9419088fb1086241201bc4430b41008e0378058801f1bcc0154005800a00e430187c50071001661d8039000a41fc62a400580462cdc04f88670ff2219473b803708661eec00280390bce2dec3778be11182335c2dc80b704063c340078c4f02ba2b3a04fc03708661eec0028451007211dc1978a4b0dde28c201bc7bb000a00dc4328ddf14e900de3dd908d0071008e0028a750f760014228803908da02a41978acf013e2dec01b8825184e2f848468b8710ca008c5dc409f9f4600e2002c18916f600e42e780cf019a10cc04f87bb08a2179484688c110ca11d423b83d906362f84081919b0dae3db40cc800501b62edc17d875e81b725043af8c50819f027c0c484510f76453c4328039211a2dea066c0391ee62cda04fcc550ac200e204bc09f08da04543798096813f027c04e844f1a722194019ce7b00660d9204ec025004d025e02d80e480df069c04b801c80cf03b4036406388b636d43da4055842e151c1a540378bca111a017c02f01de10cc06d402f885e10dc06e402b811e019c074806f218a00bc0128027023604540058055006210bc098802b01320c8c097886510ce39dc42687f9268e043c26981090e9e1de432a84188057009408a800b00aa04c408d844b005e009c3618059022e043c2698109013a00aa017c025004e1ab4207811b022a01b4420800b00aa00c42178131019a026419e8d511abe1794194810900b200bc3db818b006e018c375876f04da043c48382e2805f1ab4207802f0f4a1d1c3a9863d151a08d43b3810e819b0c8c6a7807d9aa20d2402c407983520422037c01d00ce01bc0744067819e01f408d800b00da019c00e8029004e03341ae83df011e1de448f8f3d10e21edc36b8323065202640a98cc880cf046c067800b07be01f4036808f01d603cc08481a301ea04c43bc835500ce05ac01340678236112c0ec8caf0132040403c855500cd03d61aa811b0986009c2aa810906ba002c1ef8a031e7903ce03e80f1807a01b2075c0cf00fa01b43db811b00160f7c01e81090bc21de49a884130315039e749810e819f01f406787b7023601b48bc8029004e247c06640cf9da6023a066c03d021101f604780cd1da6033404780e500fa046c05283df0896483473d886501ce11c421980ce81cf029408d920d10321f7440b87f907be0c6c0738059063a0264356840501d603c408480f30592043c1ad8f4881e3101435692ad0f4e1ab43b482370abe1d02075c131257e259408740e78636029408d819d07be08540ec844104961ab420291bb011241c468440cf8862033c098407d81ca033404780a5004e10bc08d835d07be112c906807d102e39ec08488490faa21940b380eb0d5a039a075c15502b6057c098810f0baa3a144408753212a0162072c0cd011e046c22a819d0016007401483df004e10bc9068e7b10ca46840b380590646039404c40e78bca213c3b79011071503962f282d3072604c401c815b00fe078a066c0cd01ca046c3db800b00520ebc01340e5819a1edc04780a502362724219842f086204c401380cf9e2e0162066c7c3011d02e60ad80b919de3a8c65340c38812239a05dc33f01761f149ac40bb87e209a405d876f08c20cfc336848b1f16108c3db81991ffe0c3c07190b100d903066ce81cf1ac902fe70986f71c2902ee1fa8465193242da059c1ad00d9016e0058161003e03a4012802707c2119413483f9067a354419480591fe6463c353805a803f007c0b0408b9a3e38740ef8c948083114422d80c6807b022c2a3803d0bae17b40b893030b8a1b8c373856d02560084020860e8117022c01e814d02c101ce36682e9025500f6098803d01760d1403940839fb24dda039c073004e003c074815b010617b47869376810702ec01e843d063602cc7aa8111056207040e38083077a005a059c03d08c602ec0458099064e2364047403d9dc600f4005809f011500f60078073007a02c401380e9001611440cb403d801e444404580bb00e600f402f86d101d2002c97a803108a2066a01ec00f22223b8c03987b7007a03d4059812101de3f6422683df106e03c201ec4370f6e022c771800f1fb203a4087800b0132056c01e40bb811602ec05c80588177016404580bb065a003c7ec80e9021e467c404880f107e1fdc39980392296038c088830b013102ee00780e90872022c03980bb00be)) (q (ReplayFast.packedGroup 6 0x2fc047811500c24ec400b402382fa0bb4037840d011e1e8c14f80570c6a150c28f809f0b8e3b8400c80ec802b02741ba816100de017c3c780690b5a008c0be807305da0054026809e8047017c3c78161081a01bc00f809d06ea3efc241802308c201343d5407382c202fc047817d104a025435d806c80d3045404e837502c2004c2a1809d06ea01a2002c161013a0dd408a8005002710fc8ab8012800b02741ba808f000a14dc034c6b1014217fc76a914d01ed00a6014806c804b00940b0403d82960634024804302c90096012809d022a00f405b80bf00da247c014c0190235009601280690242045401e80b703b2023c05f8215033e00a4048807c805301cc1fa811508be076403481310052023a03ecd0701de33ba039c115007a02dc05f9141023501a60128115007a02dc0ec808f017e0534034807d02b207440398d07065a0c9c07d82d507b245040934073807a053403e8115016e02fc04e891f020900f601e806d02c201cc3c281d900fe0484012808f017e0fd40458083012320940be408b88be0c6c2418421087a03841e74029863600a203fc16100fb01a44b9407382c200940ec80731fb203c2039c08f017e209431b809880d325c41a9817d0202019e05f8825011d0186033817c802f330c048817c802721dc7d9889f019205247a580170376004a029c64d00a601fc030405380a6117c1fb8483084229ba029c0531001018600e8161125a0002029c2810249011e188806c8083022c07f80dd023e0ae46474019803245e400c804125be21040a683f5006a04c4233808f005300a4013801d090610f402c832d017101060238019003a2bb4084814d02620d4c0be80bf011e4b7c01a8cd7024223dc3fc80b5068a016201dc059063a026200cc03b24ea002c03080190076011c57684670082041c00e80b70052014c0f086ad021a11dc4338869009e04440988069004e03a403e83e10ede01cc12980a303320fe42e9878707a60f4412d827104de0dbc095862f04263c540c3873701d5028e1fc80690ba6028c1e9825b04de477c4ba40a387f201a42e98787038a254c8ef80a3042612cc21080a6822301640bc8098821b00ec3db804704a617bc2a3826102ea1ce2083c03b0732011a053c467097a0f3c1e88271037e04ac317851e80c300ec02384670da217bc45e8547044a041c54586508033006402381b5023a00ec233827f0c0d006600c804715da09cc0098131003a00a41fd803b00b2002c04c817910ce06143db85ef0a8e05d41a7925480330064023403b811e06b401d404780c2023c0d68047007501f62f084511cda4202023d2df007a018404781ad006a02dc087814d011e06b4098801d013a10dc2f080bf257a15944048e77112a335c023809880c3044408a813f000100be1fc8cf0800300a4013800b005e03a408783e1025a003c00e800107f20184020832300fa007419183e1085e11c4434804f10ca20fc0af8467054e079c0cc822101c6105c42c406180020262017c6f3005600a4087802707f6054c0208029003a0184098802f003e17349a388090ff2225411988670d5a002c23b84710f6e1d3405b85650132178444182c30ea61d5c3aa837b21ca1e7c42c876f014e0ab42cd810d110d054e918812d80520074096806d021e009c09886f3268e202473d92050056016c04c412d80160074030806d003a025c0744123885e002a059c21526f602ca090c12d026103b600e817d00da03b48be805882330d1481041179b462652089c42f0f5903fe68f8d21023e31b207bc14913e902c632680b081cb04cc07240f39bee38040918c8a810f045c0438d7f02263622043c121023235e2042c71b031e359201bc0ff0f0a17ac2a784c5236e072c0e180850b5e150407b85c1006d01ee0a98033026210cc02c806d0bca01ec2f5890f013223040c2808f13fe219203dc90f0bca00a42198099063a23040c282a7011e21944338e7b107227fc04385bf1b3203ca019c03300f6054e9bd802882234dec00e407b826210cc013937b003a22f40b081110a8e1b4404c807b162206ac08740338262054c0368033003a02c40d380d70a920504071814f804e03a42f283e1029d00ce0368451026210cc0aa847710ca016c019415582c20c6c191809905621bac175415380da04c42198029034e035c2a481a5013203a42f28d6711824af404793bf021d000e0018131086601b4084818f0b85053e9d18edc828f01b46ec8108825b056c04e4087813203a49bc810880ff06f46df401b8a92021c03f801b01ee1c9a03fc16f025a06bc3918bb1028901ce03f81e880ab01cc02a413f86a622fa09dc1ad025301b40ce811a824f014409440f181d2009c087811b02620f7421b8db7257a04244048e7b241a03c208bcd851af6045c6ca403592e203a2011ce0b1bee045c6fd401f806a007c047832d004500d60dc801f803e00d4379802b00160c8c093401f803e002c197802a81c309a40704013802602da063cee3013100d601a808f064e031a070c08f01c20cb409d413d8a92007209ccd731902077c68841358db6106a097c765073a144491140b3816600aa058c35101620cec04c412d87da07c2058c0a5025a0d1c02c8163025e3f3c0988549026a17340c288670ff2161c0588138825f058c074812f09860294074834700b204d40968131257e) (q (ReplayFast.packedGroup 6 0x3efc216806f0176117c1fd800f017e023c002806d00b2005404c85e5054e1b6c01c876f00c6097c00d4003804203a40068001003a02c4207809b0542097c011800300de003c047800500da046c0848015026a0262001c0030047001c000801d01620034207809b0542097c75e800f017e0014036811b0212009c1ae83c0804303a4003840d00020074058806f001a026c06188c90036008415180af1e8e02f2010c001003a103400680b10136030c04082a30092036200dc00d00020074058809b06e1003600d8007006a00340118026801b0094010800d04be046c1ee835d26e50096002806c8047001c006827d050a000400e80b109161e5408b40218002007405880211ce200840068269001e02fc0478001003a02c400f80848043001c000801d18fe04c422f800d04d20a1c142801b001e02fc0478005016200843c7802300da009c00b8099086e00e40cc80cf00b2096c1e884290079008e074801b80360fec0068023050e000400e80b103060514000813c8047000400e80b1013615240a1401b801a1a0c0028001003a02c4003801b0f2a1e3c1ea80810d52052403881d71df6118476484210846264c01180430c6614a2011c00d00020074341808100e23bec058828704cd006e000801d201a001a006c001003a0034049828f0112006c14b8023000e10f401680b1213e026c2458051034204643ca84271b46141c17080f1026e04cc289856b204a1622011c289000d006e003801b00430004054401b8002007400d909f003d006e3c7800d052e000400e80b10036007c22f8e74803f003c3e4401b801a000400e809b01d20014036800f011e000400e813b001a0a5c04d878f051e1e5400f802100360052010c001003a02c40bb401f800a01940e88ef7073e4c1c07840038006001403680790235000e00780bf011e0014000801d0006029200dc00f017e000400e80b1191a3db200bc00f017e023c002801700d9006600780bf011e001403680e90252005e1fe8098802b003c047805906420262006c00d0023102c003400d800e000400e80b1053200340078011116a4c7435c90c70002007400780b10a1e22d424586bf0d22023c3ca86b1002e005429b81450a2605a4079819301ca04e200bc001003a02c4007850f213e023c00285491336051428988a902d203cc21d8e7106d605440c986ff073a243406e4015801e02fc04780050e1a236c987806c8023000400e80b10532003416f8cda801b000400e80b10532000400e80b1011a1ac4000801d001a130c32c800f011e02c42a48145028601140628169020603f44cd8ff9002a122c21d8e730f1e109c3ca86a3073a04bc0a8801100421fac35e80f30a5601040c94015801e023c000801d0162042c6ac400d8cb2000400e80b104ba00344cd40138162050a007c841000f0014000801d016202940368013004e048c007802b023600c4379800713921f2407481a700b20cac2078df2801f000400e800f00ee03a400a80010026009c00e80a507c2001403680170aaa048c2f284510162006400d8d571f1e026436b80468037005c146801480331e142f583e1000a01b42f28d3910ca21a473d804f06ca086c071819901ce000400e80b102be279200ac0010026009c00e80a507c2005c2aa8123000a01b40588109028e044c0bf87b7021e00543c381cd0075003e000801d002e15540098027014a00140368131003203a41f0800f0f6e006c08480150226383401d401b8002009c09880e902b60f8400e8555016200bc0c8878700a90066000801d00a601d200bc001003a0294058808f017e1f2400c8033002d00663e48013017e023c00080270246001403685e5003a029405888c10132040c16c801780b20cac6b240138002001403685e5003a02940098017011e02fc03d80d3121e016406f8098802f000400b80e9000a0074052801300da17942aa80190f6e01ec01b8c9f0212043c314819f0aca20647b687dd0dae167425c85311e861c0a00cc013000200742aa80b10d5a1d044398dee802f004c000801d0162006a00ac0b100ba02aa009c001003a0294228800500da02c4015811b0de6001c3e4801301d2101c0d380590656453c07c8df2802700ac00380010236001403685e5003a02940588129088e02b47b6818f04be3232007c00101d2009c002806d08a20074058814f21d21c1a002c00101660072000c0051082002c00280010f6e1bcc04e812300560e9401485e500b648bc04c4001800a004c00080e9000a01b404b800a8003003c002811500020054207834e801f003c0024015800a1ab4207811500021d1c4af80052132182c00240138032003a002c02501d2058402f8005002611fc0be80671fa201b2009c01f1ab100160cc80bf011e001400983fd022a3f6405b809d02c201bc00b808e802704547ec80b70026031c036401382c202fc04c91411fea046a002c115013a0dd40b080130262066402f80bf000a107c2118481002a031c04c806d1aa620249a3810e802b05840378115009601b48d78023016d00160b08199081a00540028ebf0906118404c806d009702fc1fe808e804702740478215002f00a41808058800b058404e8375000a0454009813100e605f4206801f017e023c0fd8149032a0124025804300461a4400b8215235e02dc0d98028802f05840be82ed003e) (ReplayFast.packedGroup 4 0x64d000a01b40038001003a003405d846100160024001800f017e02c4013811b0fde0d741ee825f26e5003604c8005000201b4007808f017e42ec47b87f90016009c003800d0006007484f8131086e4af47ec810e801b001c0068001003a02ec0128003002e067c084400d804a1794004800303b2003c05f808f000a000400e800702b2117410d881d11fa046c85d8f6d22821b5c81880ca80170024000801d0162035c75784271ce6001a004c00d001e023c000801d0162002435f854900d61b5c00a800b000602fc002813b003100260088001003a152400a810301620504000801d016200540048f2f000d002e006800f017e023c000801d016202ec00f80c08013000400e80d50a9202c400a8103001600241898531007e25a2004c00f0002007406a800b1fb2034401085130a2a05ec2a48015015e040c00181d9001a3b2c009865b01b64c442c8800909a2021a005c0150036000c0ec8001003a002c05d80f08043000400e85490041004e000801d0206004a010c00d001e023c000801d0162033200ccf6d00d9005600d800101ea0264007808f00b2000c0ec80bf002a04c421c80250032005c22f83f5033e00e43c28108803711b40034003800e000c00ac001213e0072001c00301d2001c000801d0162)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36348 : (runProg 6 (evenMask 217) (s36348,get4 s36348 0) p36348).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3967 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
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
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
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
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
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
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h44 h62 h63 h80 h84 h102 h103 h108 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R (R (R (R Z6321 u16 16) u44 44) u80 80) u108 108)
  have u77 := (R (R (R (R Z6322 u16 16) u44 44) u80 80) u108 108)
  have u125 := (R (R (R (R Z6324 u16 16) u44 44) u80 80) u108 108)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s36348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3432,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z693 u13 13) u16 16),(R (R Z4716 u62 62) u126 126),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u124 Z1452 124),Z5610,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2475,(R (R Z7660 u44 44) u108 108),Z2475,Z2475⟩⟩,⟨⟨(R Z162 u20 20),Z3656,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1021 84),(R (R Z4899 u62 62) u126 126),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1647,(R (R Z6789 u16 16) u80 80),Z1647,Z1647⟩,(R u113 Z2604 113)⟩,⟨⟨(R u103 Z335 103),(R (R Z3967 u62 62) u126 126),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1173,(R (R Z5100 u62 62) u126 126),Z1173,Z1173⟩,⟨(R Z1870 u108 108),(R (R Z7241 u44 44) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2852⟩,⟨⟨Z500,Z4322,Z500,Z500⟩,⟨Z1322,Z5298,Z1322,Z1322⟩,⟨(R Z2162 u44 44),(R (R Z7449 u16 16) u80 80),(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R u124 Z3033 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3488,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z771 u77 77) u80 80),Z4763,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u93 Z1485 93),(R (R Z5661 u62 62) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2502 49),(R (R Z7705 u44 44) u108 108),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3735,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1040 84),Z4959,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1727,(R (R Z6902 u16 16) u80 80),Z1727,Z1727⟩,Z2660⟩,⟨⟨Z363,Z4068,Z363,Z363⟩,⟨Z1205,Z5132,Z1205,Z1205⟩,⟨(R u103 Z2008 103),(R (R Z7370 u44 44) u108 108),(R u103 Z2008 103),(R u103 Z2008 103)⟩,Z2875⟩,⟨⟨Z521,(R (R Z4413 u62 62) u126 126),Z521,Z521⟩,⟨Z1358,Z5439,Z1358,Z1358⟩,⟨Z2215,(R (R (R (R Z7469 u16 16) u44 44) u80 80) u108 108),Z2215,Z2215⟩,(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3538,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z901,Z4808,Z901,Z901⟩,⟨(R u93 Z1531 93),(R (R Z5736 u62 62) u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2522,(R (R Z7777 u44 44) u108 108),Z2522,Z2522⟩⟩,⟨⟨Z275,Z3793,Z275,Z275⟩,⟨Z1098,Z4991,Z1098,Z1098⟩,⟨(R Z1788 u39 39),(R (R Z7069 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R (R Z2755 u38 38) u62 62)⟩,⟨⟨(R Z403 u80 80),Z4130,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1236,(R (R Z5181 u62 62) u126 126),Z1236,Z1236⟩,⟨(R (R Z2053 u38 38) u39 39),(R (R Z7413 u16 16) u80 80),(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,Z2891⟩,⟨⟨Z551,Z4487,Z551,Z551⟩,⟨Z1386,Z5494,Z1386,Z1386⟩,⟨(R u109 Z2314 109),(R (R Z7505 u44 44) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u124 Z3307 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3596,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z957 u20 20),Z4838,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1581 93),(R (R Z5855 u62 62) u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2556 113)⟩,⟨⟨Z294,Z3843,Z294,Z294⟩,⟨Z1142,Z5059,Z1142,Z1142⟩,⟨Z1830,(R (R Z7121 u44 44) u108 108),Z1830,Z1830⟩,(R Z2810 u39 39)⟩,⟨⟨Z476,Z4206,Z476,Z476⟩,⟨(R u29 Z1261 29),Z5235,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2076,(R (R Z7431 u16 16) u80 80),Z2076,Z2076⟩,(R u124 Z2975 124)⟩,⟨⟨Z579,Z4656,Z579,Z579⟩,⟨Z1425,(R (R Z5549 u62 62) u126 126),Z1425,Z1425⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z7615 u44 44) u108 108),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3451,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z714,Z4738,Z714,Z714⟩,⟨(R u84 Z1456 84),Z5632,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R Z2485 u80 80),Z7666,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u84 Z173 84),Z3689,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z1026 84),Z4910,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1656 u80 80),Z6820,(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u113 Z2614 113)⟩,⟨⟨(R u103 Z342 103),Z3994,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1186,Z5110,Z1186,Z1186⟩,⟨(R u102 Z1963 102),(R (R Z7296 u16 16) u80 80),(R u102 Z1963 102),(R u102 Z1963 102)⟩,Z2857⟩,⟨⟨Z504,Z4350,Z504,Z504⟩,⟨Z1329,(R (R Z5305 u62 62) u126 126),Z1329,Z1329⟩,⟨(R Z2183 u108 108),(R (R Z7455 u16 16) u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u124 Z3079 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3495,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z776 u77 77),Z4770,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 Z1493 93),Z5689,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2509 113),(R (R Z7717 u44 44) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3756,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1050 29),Z4967,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u102 Z1749 102),(R (R Z6935 u16 16) u80 80),(R u102 Z1749 102),(R u102 Z1749 102)⟩,(R u124 (R u84 Z2669 84) 124)⟩,⟨⟨Z372,Z4080,Z372,Z372⟩,⟨Z1215,Z5141,Z1215,Z1215⟩,⟨(R u103 Z2021 103),(R (R Z7400 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z2879⟩,⟨⟨Z531,Z4422,Z531,Z531⟩,⟨Z1363,Z5449,Z1363,Z1363⟩,⟨Z2232,(R (R (R (R Z7473 u16 16) u44 44) u80 80) u108 108),Z2232,Z2232⟩,(R u63 Z3216 63)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3564,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z907 u20 20),Z4815,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1553,(R (R Z5745 u62 62) u126 126),Z1553,Z1553⟩,⟨(R u49 Z2526 49),Z7804,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3799,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1111,Z5008,Z1111,Z1111⟩,⟨(R u103 Z1798 103),(R (R Z7073 u16 16) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,Z2764⟩,⟨⟨(R u65 Z434 65),Z4162,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 Z1240 84),Z5208,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u103 (R u102 Z2060 102) 103),(R (R Z7418 u16 16) u80 80),(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,(R u113 Z2927 113)⟩,⟨⟨Z557,(R (R Z4508 u62 62) u126 126),Z557,Z557⟩,⟨Z1404,(R (R Z5504 u62 62) u126 126),Z1404,Z1404⟩,⟨(R u45 Z2330 45),(R (R Z7547 u44 44) u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3616,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z967 84),(R (R Z4847 u62 62) u126 126),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u93 Z1593 93),(R (R Z6733 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2575⟩,⟨⟨Z305,Z3854,Z305,Z305⟩,⟨Z1146,Z5066,Z1146,Z1146⟩,⟨(R Z1840 u44 44),(R (R Z7157 u44 44) u108 108),(R Z1840 u44 44),(R Z1840 u44 44)⟩,Z2820⟩,⟨⟨Z481,Z4234,Z481,Z481⟩,⟨(R u93 Z1281 93),Z5243,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2115 109),(R (R Z7435 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u124 Z2987 124)⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z4668 u62 62) u126 126),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1440,Z5572,Z1440,Z1440⟩,⟨(R u109 Z2412 109),Z7637,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3456,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z721 u77 77) u80 80),(R (R Z4749 u62 62) u126 126),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u29 Z1468 29),Z5639,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2491 49),(R (R Z7672 u44 44) u108 108),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z178,Z3710,Z178,Z178⟩,⟨(R u84 Z1032 84),Z4925,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6838,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2628⟩,⟨⟨(R u103 Z346 103),(R (R Z4041 u62 62) u126 126),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1196,Z5117,Z1196,Z1196⟩,⟨(R u102 Z1967 102),(R (R Z7303 u16 16) u80 80),(R u102 Z1967 102),(R u102 Z1967 102)⟩,Z2865⟩,⟨⟨Z508,(R (R Z4362 u62 62) u126 126),Z508,Z508⟩,⟨Z1343,Z5425,Z1343,Z1343⟩,⟨Z2187,(R (R Z7460 u16 16) u80 80),Z2187,Z2187⟩,(R u124 Z3085 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3505,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4774,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1502 29),Z5698,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2513 113),Z7747,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z247,Z3761,Z247,Z247⟩,⟨(R u93 Z1070 93),Z4974,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u102 Z1755 102),(R (R Z6940 u16 16) u80 80),(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u124 (R u84 Z2674 84) 124)⟩,⟨⟨(R Z379 u16 16),Z4103,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u84 Z1228 84),(R (R Z5146 u62 62) u126 126),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u103 (R Z2026 u101 101) 103),(R (R (R (R Z7404 u16 16) u44 44) u80 80) u108 108),(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,Z2883⟩,⟨⟨Z542,Z4450,Z542,Z542⟩,⟨Z1370,Z5460,Z1370,Z1370⟩,⟨(R Z2237 u108 108),(R (R Z7478 u16 16) u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u63 (R Z3234 u61 61) 63)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3578,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z923 84),Z4822,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5777 u62 62) u126 126),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2531 49),(R (R Z7824 u44 44) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3818,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1118,Z5038,Z1118,Z1118⟩,⟨Z1815,(R (R Z7077 u16 16) u80 80),Z1815,Z1815⟩,(R u102 Z2776 102)⟩,⟨⟨(R u65 Z447 65),Z4174,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 Z1244 84),Z5215,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u103 Z2064 103),(R (R Z7423 u16 16) u80 80),(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R Z2942 u125 125)⟩,⟨⟨Z561,(R (R Z4545 u62 62) u126 126),Z561,Z561⟩,⟨Z1409,Z5527,Z1409,Z1409⟩,⟨(R u109 Z2359 109),(R (R Z7551 u44 44) u108 108),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3620,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z971 84),(R (R Z4857 u62 62) u126 126),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1627 u16 16),(R (R Z6781 u16 16) u80 80),(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u49 Z2579 49)⟩,⟨⟨(R Z323 u39 39),Z3875,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1155,(R (R Z5071 u62 62) u126 126),Z1155,Z1155⟩,⟨Z1854,(R (R Z7191 u16 16) u80 80),Z1854,Z1854⟩,(R Z2835 u127 127)⟩,⟨⟨Z489,(R (R Z4246 u62 62) u126 126),Z489,Z489⟩,⟨(R u93 Z1293 93),(R (R Z5256 u62 62) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2128 109),(R (R Z7439 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u63 Z3011 63)⟩,⟨⟨(R Z612 u80 80),(R (R Z4687 u62 62) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u84 Z1444 84),(R (R Z5579 u62 62) u126 126),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2435,Z7641,Z2435,Z2435⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3463,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z746 u13 13) u16 16),Z4755,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1474 29),(R (R Z5648 u62 62) u126 126),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2496 49),Z7684,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3719,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1036 84),Z4952,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6863 u44 44) u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R (R Z2652 u20 20) u60 60)⟩,⟨⟨Z356,Z4050,Z356,Z356⟩,⟨Z1200,Z5123,Z1200,Z1200⟩,⟨(R u102 (R Z1972 u101 101) 102),(R (R Z7336 u44 44) u108 108),(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,Z2871⟩,⟨⟨Z512,Z4374,Z512,Z512⟩,⟨Z1354,Z5431,Z1354,Z1354⟩,⟨Z2209,(R (R Z7464 u16 16) u80 80),Z2209,Z2209⟩,(R u124 Z3093 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3528,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4800,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1508 29),Z5713,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2517 113),(R (R Z7751 u44 44) u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z261,Z3765,Z261,Z261⟩,⟨(R u93 Z1083 93),Z4985,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1765,Z6991,Z1765,Z1765⟩,(R u113 Z2714 113)⟩,⟨⟨Z398,(R (R Z4115 u62 62) u126 126),Z398,Z398⟩,⟨(R u84 Z1232 84),Z5172,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2047,(R (R Z7408 u16 16) u80 80),Z2047,Z2047⟩,Z2887⟩,⟨⟨Z546,(R (R Z4464 u62 62) u126 126),Z546,Z546⟩,⟨Z1380,(R (R Z5471 u62 62) u126 126),Z1380,Z1380⟩,⟨(R u45 Z2297 45),(R (R Z7482 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u63 Z3272 63)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3589,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z928,Z4828,Z928,Z928⟩,⟨(R u29 Z1567 29),(R (R Z5841 u62 62) u126 126),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2552 113),Z7833,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z290,Z3825,Z290,Z290⟩,⟨Z1128,Z5047,Z1128,Z1128⟩,⟨Z1822,(R (R Z7081 u16 16) u80 80),Z1822,Z1822⟩,(R u63 Z2789 63)⟩,⟨⟨Z466,(R (R Z4184 u62 62) u126 126),Z466,Z466⟩,⟨Z1251,Z5228,Z1251,Z1251⟩,⟨(R u102 Z2069 102),(R (R (R (R Z7427 u16 16) u44 44) u80 80) u108 108),(R u102 Z2069 102),(R u102 Z2069 102)⟩,(R (R Z2967 u60 60) u62 62)⟩,⟨⟨Z565,Z4566,Z565,Z565⟩,⟨Z1413,Z5536,Z1413,Z1413⟩,⟨Z2382,(R (R Z7581 u44 44) u108 108),Z2382,Z2382⟩,Z3325⟩⟩,⟨⟨⟨Z141,Z3642,Z141,Z141⟩,⟨(R u84 Z1016 84),(R (R Z4887 u62 62) u126 126),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1631 u16 16),(R (R Z6785 u16 16) u80 80),(R Z1631 u16 16),(R Z1631 u16 16)⟩,(R u49 Z2590 49)⟩,⟨⟨Z331,Z3883,Z331,Z331⟩,⟨Z1169,Z5091,Z1169,Z1169⟩,⟨(R Z1866 u108 108),(R (R Z7196 u16 16) u80 80),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2844⟩,⟨⟨Z496,Z4314,Z496,Z496⟩,⟨Z1310,Z5273,Z1310,Z1310⟩,⟨(R Z2157 u44 44),(R (R Z7444 u16 16) u80 80),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u63 Z3018 63)⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4703 u62 62) u126 126),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5602,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R (R Z2458 u16 16) u44 44),Z7646,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3434,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z694 u13 13) u16 16),Z4733,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u84 Z1453 84),Z5611,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R Z2482 u108 108),Z7661,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R Z164 u20 20),Z3665,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1022 84),Z4904,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1653 u80 80),(R (R Z6790 u16 16) u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u113 Z2605 113)⟩,⟨⟨(R u103 Z336 103),Z3974,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1175,Z5104,Z1175,Z1175⟩,⟨(R (R Z1894 u38 38) u39 39),(R (R Z7275 u44 44) u108 108),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,Z2853⟩,⟨⟨Z501,Z4325,Z501,Z501⟩,⟨Z1323,Z5299,Z1323,Z1323⟩,⟨Z2171,(R (R Z7452 u16 16) u80 80),Z2171,Z2171⟩,(R u124 Z3034 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3489,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z772 u77 77) u80 80),Z4764,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u93 Z1486 93),Z5665,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2505 49),(R (R Z7713 u44 44) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z189,Z3737,Z189,Z189⟩,⟨(R u84 Z1041 84),Z4961,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R Z1735 u38 38),(R (R Z6932 u16 16) u80 80),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u124 (R u84 Z2663 84) 124)⟩,⟨⟨Z365,Z4070,Z365,Z365⟩,⟨Z1209,Z5133,Z1209,Z1209⟩,⟨(R u103 Z2009 103),(R (R Z7380 u44 44) u108 108),(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z2876⟩,⟨⟨Z522,(R (R Z4414 u62 62) u126 126),Z522,Z522⟩,⟨Z1359,(R (R Z5441 u62 62) u126 126),Z1359,Z1359⟩,⟨Z2229,(R (R (R (R Z7470 u16 16) u44 44) u80 80) u108 108),Z2229,Z2229⟩,(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3540,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z902,Z4809,Z902,Z902⟩,⟨(R u93 Z1532 93),Z5739,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2523 49),(R (R Z7797 u44 44) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z276,Z3794,Z276,Z276⟩,⟨Z1101,Z4997,Z1101,Z1101⟩,⟨Z1789,(R (R Z7070 u16 16) u80 80),Z1789,Z1789⟩,(R Z2756 u62 62)⟩,⟨⟨(R Z404 u80 80),Z4134,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1237,Z5183,Z1237,Z1237⟩,⟨(R u103 (R u102 Z2057 102) 103),(R (R Z7414 u16 16) u80 80),(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,Z2892⟩,⟨⟨Z554,Z4494,Z554,Z554⟩,⟨Z1394,(R (R Z5497 u62 62) u126 126),Z1394,Z1394⟩,⟨(R u109 Z2318 109),(R (R Z7515 u44 44) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u124 Z3308 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3613,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z958 u20 20),Z4842,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 Z1582 93),(R (R Z5858 u62 62) u126 126),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2557 113)⟩,⟨⟨Z300,Z3845,Z300,Z300⟩,⟨Z1143,Z5060,Z1143,Z1143⟩,⟨Z1831,Z7127,Z1831,Z1831⟩,(R u103 Z2816 103)⟩,⟨⟨Z477,Z4210,Z477,Z477⟩,⟨(R u29 Z1266 29),Z5237,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2083,(R (R Z7432 u16 16) u80 80),Z2083,Z2083⟩,(R u124 Z2976 124)⟩,⟨⟨(R Z586 u16 16),Z4660,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R Z1437 u20 20) u60 60),Z5567,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u45 Z2395 45),(R (R Z7616 u44 44) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3452,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z718 u77 77) u80 80),Z4740,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5633,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z7667 u44 44) u108 108),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R u84 Z175 84),Z3691,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z1027 84),Z4911,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1657 u80 80),(R (R Z6822 u44 44) u108 108),(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u113 Z2615 113)⟩,⟨⟨Z343,Z3998,Z343,Z343⟩,⟨Z1191,Z5111,Z1191,Z1191⟩,⟨(R u102 Z1964 102),(R (R Z7298 u16 16) u80 80),(R u102 Z1964 102),(R u102 Z1964 102)⟩,Z2859⟩,⟨⟨Z505,Z4354,Z505,Z505⟩,⟨Z1330,(R (R Z5308 u62 62) u126 126),Z1330,Z1330⟩,⟨(R Z2184 u108 108),(R (R Z7456 u16 16) u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u124 Z3080 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3498,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z830,Z4771,Z830,Z830⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z5691 u62 62) u126 126),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u113 Z2510 113),Z7722,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3758,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1051 29),Z4968,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u102 Z1750 102),(R (R Z6937 u16 16) u80 80),(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u124 Z2671 124)⟩,⟨⟨(R Z374 u16 16),Z4082,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1216,Z5142,Z1216,Z1216⟩,⟨(R u103 Z2022 103),(R (R Z7401 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2880⟩,⟨⟨Z537,Z4426,Z537,Z537⟩,⟨Z1364,(R (R Z5452 u62 62) u126 126),Z1364,Z1364⟩,⟨Z2234,(R (R Z7474 u16 16) u80 80),Z2234,Z2234⟩,(R u63 Z3219 63)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3566,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z920 84),Z4816,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1554 29),(R (R Z5748 u62 62) u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2527 49),Z7807,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u102 Z283 102),Z3800,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1114,(R (R Z5010 u62 62) u126 126),Z1114,Z1114⟩,⟨(R u103 Z1808 103),(R (R Z7074 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u102 Z2770 102)⟩,⟨⟨(R u65 Z440 65),Z4164,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1241,Z5209,Z1241,Z1241⟩,⟨(R u103 Z2061 103),(R (R Z7419 u16 16) u80 80),(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u113 Z2933 113)⟩,⟨⟨Z558,Z4535,Z558,Z558⟩,⟨Z1406,Z5516,Z1406,Z1406⟩,⟨(R u45 Z2333 45),(R (R Z7548 u44 44) u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3617,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z968 84),Z4852,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1604 u127 127),(R (R Z6757 u44 44) u108 108),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u49 Z2576 49)⟩,⟨⟨Z306,Z3861,Z306,Z306⟩,⟨Z1147,Z5067,Z1147,Z1147⟩,⟨Z1845,(R (R Z7188 u16 16) u80 80),Z1845,Z1845⟩,(R u103 Z2823 103)⟩,⟨⟨Z483,Z4236,Z483,Z483⟩,⟨(R u93 Z1286 93),(R (R Z5245 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2116 109),(R (R Z7436 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u124 Z2988 124)⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4680,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u84 Z1441 84),Z5573,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7638,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3458,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z722 u77 77),Z4751,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u29 Z1469 29),(R (R Z5641 u62 62) u126 126),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2492 49),Z7673,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3715,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1033 84),Z4931,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6841 u44 44) u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z2649 u60 60)⟩,⟨⟨Z347,(R (R Z4042 u62 62) u126 126),Z347,Z347⟩,⟨Z1197,Z5120,Z1197,Z1197⟩,⟨(R u102 Z1969 102),(R (R Z7306 u16 16) u80 80),(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z2867⟩,⟨⟨Z509,(R (R Z4363 u62 62) u126 126),Z509,Z509⟩,⟨Z1350,Z5426,Z1350,Z1350⟩,⟨(R Z2188 u108 108),(R (R (R (R Z7461 u16 16) u44 44) u80 80) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u124 Z3087 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3506,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4777,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1503 29),(R (R Z5700 u62 62) u126 126),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2514 113),(R (R Z7748 u44 44) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z249,Z3762,Z249,Z249⟩,⟨(R u93 Z1076 93),Z4975,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u102 Z1756 102),(R (R Z6941 u16 16) u80 80),(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R u49 Z2682 49)⟩,⟨⟨Z380,Z4106,Z380,Z380⟩,⟨Z1229,Z5150,Z1229,Z1229⟩,⟨(R u103 (R Z2027 u101 101) 103),(R (R Z7405 u16 16) u80 80),(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,Z2884⟩,⟨⟨Z543,Z4454,Z543,Z543⟩,⟨Z1374,(R (R Z5462 u62 62) u126 126),Z1374,Z1374⟩,⟨(R Z2238 u108 108),(R (R Z7479 u16 16) u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u63 (R Z3235 u61 61) 63)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3581,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z924 84),(R (R Z4824 u62 62) u126 126),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u29 Z1564 29),(R (R Z5781 u62 62) u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2532 49),(R (R Z7826 u44 44) u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z287,Z3820,Z287,Z287⟩,⟨Z1119,(R (R Z5040 u62 62) u126 126),Z1119,Z1119⟩,⟨Z1818,(R (R Z7078 u16 16) u80 80),Z1818,Z1818⟩,(R u102 Z2779 102)⟩,⟨⟨(R Z455 u77 77),Z4176,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u84 Z1245 84),Z5218,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u103 Z2065 103),(R (R Z7424 u16 16) u80 80),(R u103 Z2065 103),(R u103 Z2065 103)⟩,Z2946⟩,⟨⟨Z562,(R (R Z4546 u62 62) u126 126),Z562,Z562⟩,⟨Z1410,(R (R Z5530 u62 62) u126 126),Z1410,Z1410⟩,⟨(R u109 (R u102 Z2360 102) 109),Z7567,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3632,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z979,Z4861,Z979,Z979⟩,⟨Z1628,(R (R Z6782 u16 16) u80 80),Z1628,Z1628⟩,(R u49 Z2586 49)⟩,⟨⟨Z328,Z3880,Z328,Z328⟩,⟨Z1158,Z5088,Z1158,Z1158⟩,⟨Z1860,(R (R Z7192 u16 16) u80 80),Z1860,Z1860⟩,Z2840⟩,⟨⟨Z491,(R (R Z4247 u62 62) u126 126),Z491,Z491⟩,⟨Z1304,Z5263,Z1304,Z1304⟩,⟨Z2133,(R (R Z7440 u16 16) u80 80),Z2133,Z2133⟩,(R u63 Z3012 63)⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4688 u62 62) u126 126),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1445,(R (R Z5582 u62 62) u126 126),Z1445,Z1445⟩,⟨Z2443,Z7642,Z2443,Z2443⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3464,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z747 u13 13) u16 16),Z4756,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1477 29),Z5656,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2497 49),(R (R Z7690 u44 44) u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u84 Z184 84),Z3722,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1037 84),Z4953,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6864 u44 44) u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R Z2653 u20 20) u60 60)⟩,⟨⟨Z357,Z4052,Z357,Z357⟩,⟨Z1201,(R (R Z5125 u62 62) u126 126),Z1201,Z1201⟩,⟨(R u102 (R Z1973 u101 101) 102),Z7341,(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,Z2872⟩,⟨⟨Z517,Z4378,Z517,Z517⟩,⟨Z1355,Z5432,Z1355,Z1355⟩,⟨(R Z2210 u44 44),(R (R Z7465 u16 16) u80 80),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u124 Z3096 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3531,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4801,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1527 93),(R (R Z5715 u62 62) u126 126),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2518 113),(R (R Z7753 u44 44) u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z264,Z3767,Z264,Z264⟩,⟨Z1091,Z4986,Z1091,Z1091⟩,⟨Z1773,(R (R Z7017 u44 44) u108 108),Z1773,Z1773⟩,(R u113 Z2720 113)⟩,⟨⟨(R Z400 u80 80),(R (R Z4116 u62 62) u126 126),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u84 Z1233 84),Z5174,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2048,(R (R Z7410 u16 16) u80 80),Z2048,Z2048⟩,Z2888⟩,⟨⟨Z547,Z4470,Z547,Z547⟩,⟨Z1381,Z5489,Z1381,Z1381⟩,⟨(R u45 Z2298 45),(R (R Z7485 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u63 Z3273 63)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3591,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z929,Z4831,Z929,Z929⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5843,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u113 Z2553 113)⟩,⟨⟨(R u102 Z291 102),Z3826,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1137,(R (R Z5049 u62 62) u126 126),Z1137,Z1137⟩,⟨Z1824,(R (R Z7088 u44 44) u108 108),Z1824,Z1824⟩,(R u63 Z2796 63)⟩,⟨⟨Z471,Z4194,Z471,Z471⟩,⟨Z1254,Z5230,Z1254,Z1254⟩,⟨(R u102 Z2070 102),(R (R Z7428 u16 16) u80 80),(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R (R Z2968 u60 60) u62 62)⟩,⟨⟨Z567,(R (R Z4582 u62 62) u126 126),Z567,Z567⟩,⟨Z1414,Z5537,Z1414,Z1414⟩,⟨(R u45 Z2383 45),Z7587,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3327⟩⟩,⟨⟨⟨Z146,Z3647,Z146,Z146⟩,⟨(R u84 Z1018 84),(R (R Z4892 u62 62) u126 126),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1632 u16 16),(R (R (R (R Z6786 u16 16) u44 44) u80 80) u108 108),(R Z1632 u16 16),(R Z1632 u16 16)⟩,(R u49 Z2591 49)⟩,⟨⟨Z332,Z3884,Z332,Z332⟩,⟨Z1170,Z5095,Z1170,Z1170⟩,⟨Z1867,(R (R Z7199 u16 16) u80 80),Z1867,Z1867⟩,Z2846⟩,⟨⟨Z497,Z4317,Z497,Z497⟩,⟨Z1311,(R (R Z5275 u62 62) u126 126),Z1311,Z1311⟩,⟨(R Z2158 u44 44),(R (R Z7445 u16 16) u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R Z3023 u60 60)⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4704 u62 62) u126 126),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u124 Z1449 124),Z5603,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R Z2459 u16 16),(R (R Z7653 u44 44) u108 108),(R Z2459 u16 16),(R Z2459 u16 16)⟩,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3437,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z695 u13 13) u16 16),Z4736,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5613,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R (R Z2483 u80 80) u108 108),Z7662,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R Z165 u20 20),Z3668,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1024 84),Z4907,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1654,(R (R Z6792 u16 16) u80 80),Z1654,Z1654⟩,(R u113 Z2612 113)⟩,⟨⟨Z340,Z3978,Z340,Z340⟩,⟨Z1180,Z5108,Z1180,Z1180⟩,⟨(R u102 Z1961 102),(R (R Z7294 u16 16) u80 80),(R u102 Z1961 102),(R u102 Z1961 102)⟩,Z2855⟩,⟨⟨Z502,Z4326,Z502,Z502⟩,⟨Z1327,(R (R Z5301 u62 62) u126 126),Z1327,Z1327⟩,⟨Z2180,(R (R Z7453 u16 16) u80 80),Z2180,Z2180⟩,(R u124 Z3035 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3491,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z773 u77 77) u80 80),(R (R Z4766 u62 62) u126 126),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u93 Z1489 93),Z5668,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2506 113),(R (R Z7714 u44 44) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3739,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1042,Z4962,Z1042,Z1042⟩,⟨Z1736,(R (R Z6933 u16 16) u80 80),Z1736,Z1736⟩,(R u124 Z2665 124)⟩,⟨⟨Z366,Z4074,Z366,Z366⟩,⟨Z1210,(R (R Z5136 u62 62) u126 126),Z1210,Z1210⟩,⟨(R u103 Z2010 103),(R (R Z7398 u16 16) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z2877⟩,⟨⟨Z524,(R (R Z4415 u62 62) u126 126),Z524,Z524⟩,⟨Z1360,Z5447,Z1360,Z1360⟩,⟨Z2230,(R (R (R (R Z7471 u16 16) u44 44) u80 80) u108 108),Z2230,Z2230⟩,(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3542,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z905 u20 20),(R (R Z4811 u62 62) u126 126),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1534 93),(R (R Z5741 u62 62) u126 126),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2524 49),(R (R Z7802 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u102 Z277 102),Z3795,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1107,(R (R Z5000 u62 62) u126 126),Z1107,Z1107⟩,⟨(R u103 Z1796 103),(R (R Z7071 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R Z2757 u38 38)⟩,⟨⟨(R Z405 u80 80),Z4138,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u84 Z1238 84),(R (R Z5185 u62 62) u126 126),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u103 (R u102 Z2058 102) 103),(R (R Z7415 u16 16) u80 80),(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,(R u49 Z2895 49)⟩,⟨⟨Z555,(R (R Z4506 u62 62) u126 126),Z555,Z555⟩,⟨Z1402,Z5499,Z1402,Z1402⟩,⟨(R (R u109 (R (R Z2328 u77 77) u101 101) 109) u125 125),Z7521,(R (R u109 (R (R Z2328 u77 77) u101 101) 109) u125 125),(R (R u109 (R (R Z2328 u77 77) u101 101) 109) u125 125)⟩,(R u124 Z3309 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3614,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z959 u20 20),Z4844,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1590 93),(R (R Z5864 u62 62) u126 126),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2558 113)⟩,⟨⟨Z302,Z3847,Z302,Z302⟩,⟨Z1144,Z5061,Z1144,Z1144⟩,⟨Z1834,(R (R Z7153 u44 44) u108 108),Z1834,Z1834⟩,Z2817⟩,⟨⟨Z478,Z4211,Z478,Z478⟩,⟨(R u29 Z1267 29),Z5240,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u45 Z2084 45),(R (R Z7433 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2982⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z4666 u62 62) u126 126),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R (R Z1438 u20 20) u60 60),Z5568,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z7617 u44 44) u108 108),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3454,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z719 u77 77) u80 80),Z4744,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u124 Z1458 124),Z5634,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z7670 u44 44) u108 108),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z176,Z3707,Z176,Z176⟩,⟨(R u84 Z1028 84),Z4916,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1658 u80 80),Z6823,(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u113 Z2616 113)⟩,⟨⟨(R u103 Z344 103),Z4006,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1193,(R (R Z5113 u62 62) u126 126),Z1193,Z1193⟩,⟨(R u102 Z1965 102),(R (R Z7299 u16 16) u80 80),(R u102 Z1965 102),(R u102 Z1965 102)⟩,Z2861⟩,⟨⟨Z506,Z4356,Z506,Z506⟩,⟨Z1341,Z5420,Z1341,Z1341⟩,⟨(R Z2185 u108 108),(R (R Z7457 u16 16) u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u124 Z3082 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3500,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4772,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1500,Z5693,Z1500,Z1500⟩,⟨(R u113 Z2511 113),(R (R Z7734 u44 44) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3759,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1057 29),Z4972,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u102 Z1751 102),(R (R Z6938 u16 16) u80 80),(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R u124 (R u84 Z2672 84) 124)⟩,⟨⟨(R Z377 u16 16),Z4094,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1217,Z5143,Z1217,Z1217⟩,⟨(R u103 (R Z2024 u101 101) 103),(R (R Z7402 u16 16) u80 80),(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,Z2881⟩,⟨⟨Z539,Z4430,Z539,Z539⟩,⟨Z1368,Z5457,Z1368,Z1368⟩,⟨Z2235,(R (R Z7475 u16 16) u80 80),Z2235,Z2235⟩,(R u63 (R Z3232 u61 61) 63)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3572,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z921 84),Z4819,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1555 29),Z5770,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2528 49),Z7808,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z284,Z3811,Z284,Z284⟩,⟨Z1116,Z5014,Z1116,Z1116⟩,⟨(R u103 Z1809 103),(R (R (R (R Z7075 u16 16) u44 44) u80 80) u108 108),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u102 Z2772 102)⟩,⟨⟨(R u65 Z441 65),Z4168,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1242,Z5211,Z1242,Z1242⟩,⟨(R u103 Z2062 103),(R (R Z7420 u16 16) u80 80),(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R u113 Z2934 113)⟩,⟨⟨Z559,Z4538,Z559,Z559⟩,⟨Z1407,(R (R Z5519 u62 62) u126 126),Z1407,Z1407⟩,⟨(R u45 Z2336 45),(R (R Z7549 u44 44) u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3618,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z969 84),Z4854,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1606,(R (R Z6772 u44 44) u108 108),Z1606,Z1606⟩,(R u49 Z2577 49)⟩,⟨⟨Z308,Z3866,Z308,Z308⟩,⟨Z1148,Z5068,Z1148,Z1148⟩,⟨Z1847,(R (R Z7189 u16 16) u80 80),Z1847,Z1847⟩,(R u103 Z2829 103)⟩,⟨⟨Z486,Z4238,Z486,Z486⟩,⟨(R u93 Z1287 93),Z5253,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2121 109),(R (R (R (R Z7437 u16 16) u44 44) u80 80) u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z2997 u126 126)⟩,⟨⟨Z593,(R (R Z4685 u62 62) u126 126),Z593,Z593⟩,⟨Z1442,(R (R Z5575 u62 62) u126 126),Z1442,Z1442⟩,⟨(R u109 Z2421 109),Z7639,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3460,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z724,Z4753,Z724,Z724⟩,⟨(R u29 Z1470 29),Z5643,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2493 49),Z7674,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3716,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1034 84),Z4932,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6849 u44 44) u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R (R Z2650 u20 20) u60 60)⟩,⟨⟨Z353,(R (R Z4043 u62 62) u126 126),Z353,Z353⟩,⟨Z1198,Z5121,Z1198,Z1198⟩,⟨(R u102 Z1970 102),Z7320,(R u102 Z1970 102),(R u102 Z1970 102)⟩,Z2868⟩,⟨⟨Z510,(R (R Z4364 u62 62) u126 126),Z510,Z510⟩,⟨Z1351,Z5427,Z1351,Z1351⟩,⟨Z2189,(R (R Z7462 u16 16) u80 80),Z2189,Z2189⟩,(R u124 Z3089 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3524,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4782 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1505 29),(R (R Z5703 u62 62) u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2515 113),(R (R Z7749 u44 44) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z255,Z3763,Z255,Z255⟩,⟨(R u93 Z1077 93),(R (R Z4977 u62 62) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u102 Z1757 102),(R (R Z6943 u16 16) u80 80),(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u49 Z2693 49)⟩,⟨⟨Z386,Z4108,Z386,Z386⟩,⟨Z1230,Z5151,Z1230,Z1230⟩,⟨(R u103 (R Z2029 u101 101) 103),(R (R Z7406 u16 16) u80 80),(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,Z2885⟩,⟨⟨Z544,(R (R Z4462 u62 62) u126 126),Z544,Z544⟩,⟨Z1375,Z5466,Z1375,Z1375⟩,⟨(R Z2239 u108 108),(R (R Z7480 u16 16) u80 80),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3582,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z926,Z4826,Z926,Z926⟩,⟨(R u29 Z1565 29),(R (R Z5784 u62 62) u126 126),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2549 113),(R (R Z7828 u44 44) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3823,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1121,Z5042,Z1121,Z1121⟩,⟨Z1819,(R (R Z7079 u16 16) u80 80),Z1819,Z1819⟩,(R Z2782 u126 126)⟩,⟨⟨Z459,(R (R Z4182 u62 62) u126 126),Z459,Z459⟩,⟨(R u84 Z1246 84),(R (R Z5220 u62 62) u126 126),(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨(R u103 Z2066 103),(R (R Z7425 u16 16) u80 80),(R u103 Z2066 103),(R u103 Z2066 103)⟩,Z2956⟩,⟨⟨Z563,(R (R Z4547 u62 62) u126 126),Z563,Z563⟩,⟨Z1411,Z5532,Z1411,Z1411⟩,⟨(R u109 Z2362 109),(R (R Z7571 u44 44) u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3633,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z980,(R (R Z4866 u62 62) u126 126),Z980,Z980⟩,⟨(R Z1629 u16 16),(R (R Z6783 u16 16) u80 80),(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u49 Z2588 49)⟩,⟨⟨Z329,Z3881,Z329,Z329⟩,⟨Z1161,Z5089,Z1161,Z1161⟩,⟨Z1863,(R (R Z7193 u16 16) u80 80),Z1863,Z1863⟩,Z2841⟩,⟨⟨Z492,(R (R Z4248 u62 62) u126 126),Z492,Z492⟩,⟨Z1307,Z5264,Z1307,Z1307⟩,⟨Z2136,(R (R Z7441 u16 16) u80 80),Z2136,Z2136⟩,(R u63 Z3016 63)⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4701 u62 62) u126 126),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u124 Z1446 124),Z5593,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R Z2456 u44 44),Z7643,(R Z2456 u44 44),(R Z2456 u44 44)⟩,Z3393⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3465,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z748 u13 13) u16 16),Z4757,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5658,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u49 Z2499 49),(R (R Z7698 u44 44) u108 108),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z185,Z3724,Z185,Z185⟩,⟨(R u84 Z1038 84),Z4954,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6865 u44 44) u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R Z2654 u20 20) u60 60)⟩,⟨⟨Z359,Z4056,Z359,Z359⟩,⟨Z1203,Z5128,Z1203,Z1203⟩,⟨(R u102 (R Z1974 u101 101) 102),Z7342,(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,Z2873⟩,⟨⟨Z518,Z4400,Z518,Z518⟩,⟨Z1356,Z5436,Z1356,Z1356⟩,⟨(R Z2211 u44 44),(R (R Z7467 u16 16) u80 80),(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3533,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z883,Z4802,Z883,Z883⟩,⟨(R u93 Z1528 93),Z5733,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2519 113),Z7775,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3773,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1095,Z4987,Z1095,Z1095⟩,⟨(R Z1786 u39 39),(R (R Z7053 u16 16) u80 80),(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R (R Z2731 u101 101) u125 125)⟩,⟨⟨(R Z401 u80 80),Z4123,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u84 Z1234 84),(R (R Z5176 u62 62) u126 126),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2049,(R (R Z7411 u16 16) u80 80),Z2049,Z2049⟩,Z2889⟩,⟨⟨Z548,Z4471,Z548,Z548⟩,⟨Z1382,Z5490,Z1382,Z1382⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z7494 u44 44) u108 108),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,(R u63 Z3274 63)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3594,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z934,Z4834,Z934,Z934⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5845 u62 62) u126 126),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u113 Z2554 113)⟩,⟨⟨(R u102 Z292 102),Z3829,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1139,(R (R Z5052 u62 62) u126 126),Z1139,Z1139⟩,⟨Z1825,Z7109,Z1825,Z1825⟩,(R u63 Z2802 63)⟩,⟨⟨Z472,Z4200,Z472,Z472⟩,⟨(R u29 Z1255 29),Z5231,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u102 Z2071 102),(R (R Z7429 u16 16) u80 80),(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R (R Z2969 u60 60) u62 62)⟩,⟨⟨Z568,(R (R Z4583 u62 62) u126 126),Z568,Z568⟩,⟨Z1416,Z5538,Z1416,Z1416⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z7590 u44 44) u108 108),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3333⟩⟩,⟨⟨⟨Z148,Z3649,Z148,Z148⟩,⟨(R u84 Z1019 84),Z4894,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1639,(R (R Z6787 u16 16) u80 80),Z1639,Z1639⟩,(R u113 Z2602 113)⟩,⟨⟨(R u103 Z333 103),Z3885,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1171,Z5097,Z1171,Z1171⟩,⟨(R Z1868 u108 108),(R (R Z7200 u16 16) u80 80),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2847⟩,⟨⟨Z498,Z4318,Z498,Z498⟩,⟨Z1315,Z5294,Z1315,Z1315⟩,⟨(R Z2159 u44 44),(R (R (R (R Z7446 u16 16) u44 44) u80 80) u108 108),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u124 Z3028 124)⟩,⟨⟨Z671,(R (R Z4714 u62 62) u126 126),Z671,Z671⟩,⟨(R u84 Z1450 84),Z5604,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R (R Z2460 u16 16) u44 44),Z7654,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3439,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z696 u13 13),Z4737,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u124 Z1455 124),(R (R Z5615 u62 62) u126 126),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R (R Z2484 u80 80) u108 108),Z7663,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z172,Z3670,Z172,Z172⟩,⟨(R u84 Z1025 84),Z4909,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1655 u80 80),Z6819,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u113 Z2613 113)⟩,⟨⟨(R u103 Z341 103),Z3990,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1181,Z5109,Z1181,Z1181⟩,⟨(R u102 Z1962 102),(R (R Z7295 u16 16) u80 80),(R u102 Z1962 102),(R u102 Z1962 102)⟩,Z2856⟩,⟨⟨Z503,Z4330,Z503,Z503⟩,⟨Z1328,Z5303,Z1328,Z1328⟩,⟨Z2182,(R (R (R (R Z7454 u16 16) u44 44) u80 80) u108 108),Z2182,Z2182⟩,(R Z3051 u127 127)⟩⟩,⟨⟨⟨Z35,Z3493,Z35,Z35⟩,⟨(R (R Z774 u77 77) u80 80),Z4769,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u93 Z1490 93),(R (R Z5670 u62 62) u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2507 113),(R (R Z7715 u44 44) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3741,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u29 Z1044 29),(R (R Z4964 u62 62) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1737 u38 38),(R (R Z6934 u16 16) u80 80),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u84 Z2667 84)⟩,⟨⟨Z369,Z4078,Z369,Z369⟩,⟨Z1211,Z5138,Z1211,Z1211⟩,⟨(R u103 Z2013 103),(R (R Z7399 u16 16) u80 80),(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z2878⟩,⟨⟨Z525,(R (R Z4416 u62 62) u126 126),Z525,Z525⟩,⟨Z1362,Z5448,Z1362,Z1362⟩,⟨Z2231,(R (R (R (R Z7472 u16 16) u44 44) u80 80) u108 108),Z2231,Z2231⟩,(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3559,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z906 u20 20),Z4814,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1552 u126 126),Z5743,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2525 49),Z7803,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z281,Z3797,Z281,Z281⟩,⟨Z1108,Z5005,Z1108,Z1108⟩,⟨(R u103 Z1797 103),(R (R Z7072 u16 16) u80 80),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u102 Z2763 102)⟩,⟨⟨(R u1 Z408 1),Z4143,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u84 Z1239 84),(R (R Z5188 u62 62) u126 126),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u103 (R u102 Z2059 102) 103),(R (R (R (R Z7416 u16 16) u44 44) u80 80) u108 108),(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,(R u113 Z2921 113)⟩,⟨⟨Z556,(R (R Z4507 u62 62) u126 126),Z556,Z556⟩,⟨Z1403,(R (R Z5501 u62 62) u126 126),Z1403,Z1403⟩,⟨Z2329,(R (R Z7524 u44 44) u108 108),Z2329,Z2329⟩,Z3310⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3615,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z960 u20 20),Z4845,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1591 93),(R (R Z6716 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2574⟩,⟨⟨Z303,Z3850,Z303,Z303⟩,⟨Z1145,Z5062,Z1145,Z1145⟩,⟨Z1837,(R (R Z7156 u44 44) u108 108),Z1837,Z1837⟩,(R u103 Z2819 103)⟩,⟨⟨Z479,Z4227,Z479,Z479⟩,⟨Z1278,Z5241,Z1278,Z1278⟩,⟨(R u109 Z2110 109),(R (R Z7434 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u124 Z2986 124)⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z4667 u62 62) u126 126),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z5570 u62 62) u126 126),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7636 u44 44) u108 108),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3455,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z720 u77 77) u80 80),Z4747,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u124 (R u84 Z1459 84) 124),(R (R Z5636 u62 62) u126 126),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u49 Z2490 49),(R (R Z7671 u44 44) u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3708,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1031 84),(R (R Z4919 u62 62) u126 126),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1659,(R (R Z6832 u44 44) u108 108),Z1659,Z1659⟩,(R u113 Z2617 113)⟩,⟨⟨(R u103 Z345 103),Z4034,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1195,Z5116,Z1195,Z1195⟩,⟨(R u102 Z1966 102),(R (R (R (R Z7300 u16 16) u44 44) u80 80) u108 108),(R u102 Z1966 102),(R u102 Z1966 102)⟩,Z2864⟩,⟨⟨Z507,(R (R Z4361 u62 62) u126 126),Z507,Z507⟩,⟨Z1342,Z5424,Z1342,Z1342⟩,⟨(R Z2186 u108 108),(R (R Z7459 u16 16) u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u124 Z3083 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3503,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4773,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1501 29),(R (R Z5696 u62 62) u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2512 113),(R (R Z7741 u44 44) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R Z244 u77 77) u101 101),Z3760,(R (R Z244 u77 77) u101 101),(R (R Z244 u77 77) u101 101)⟩,⟨Z1065,Z4973,Z1065,Z1065⟩,⟨Z1754,(R (R (R (R Z6939 u16 16) u44 44) u80 80) u108 108),Z1754,Z1754⟩,(R u84 Z2673 84)⟩,⟨⟨(R Z378 u16 16),Z4102,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1221,Z5144,Z1221,Z1221⟩,⟨(R u103 (R Z2025 u101 101) 103),(R (R Z7403 u16 16) u80 80),(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,Z2882⟩,⟨⟨Z541,Z4442,Z541,Z541⟩,⟨Z1369,Z5459,Z1369,Z1369⟩,⟨(R Z2236 u108 108),(R (R Z7476 u16 16) u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u63 (R Z3233 u61 61) 63)⟩⟩,⟨⟨⟨Z88,Z3575,Z88,Z88⟩,⟨(R u84 Z922 84),Z4821,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 Z1556 29),(R (R Z5772 u62 62) u126 126),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2529 49),(R (R Z7823 u44 44) u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z285,Z3813,Z285,Z285⟩,⟨Z1117,(R (R Z5019 u62 62) u126 126),Z1117,Z1117⟩,⟨(R u103 Z1810 103),(R (R Z7076 u16 16) u80 80),(R u103 Z1810 103),(R u103 Z1810 103)⟩,Z2773⟩,⟨⟨(R u65 Z446 65),Z4173,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1243,Z5212,Z1243,Z1243⟩,⟨(R u103 Z2063 103),(R (R Z7422 u16 16) u80 80),(R u103 Z2063 103),(R u103 Z2063 103)⟩,(R u113 Z2939 113)⟩,⟨⟨Z560,Z4540,Z560,Z560⟩,⟨Z1408,Z5521,Z1408,Z1408⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z7550 u44 44) u108 108),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3619,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z970 84),Z4855,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1624,(R (R Z6779 u16 16) u80 80),Z1624,Z1624⟩,(R u49 Z2578 49)⟩,⟨⟨Z314,Z3868,Z314,Z314⟩,⟨Z1154,Z5069,Z1154,Z1154⟩,⟨Z1848,(R (R Z7190 u16 16) u80 80),Z1848,Z1848⟩,(R u103 Z2832 103)⟩,⟨⟨Z488,Z4240,Z488,Z488⟩,⟨(R u93 Z1292 93),Z5254,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2122 109),(R (R Z7438 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2999⟩,⟨⟨Z605,(R (R Z4686 u62 62) u126 126),Z605,Z605⟩,⟨(R u124 Z1443 124),Z5577,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7640,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3462,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z745 u13 13) u16 16),Z4754,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1473 29),(R (R Z5645 u62 62) u126 126),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2495 49),Z7678,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z182,Z3718,Z182,Z182⟩,⟨(R u84 Z1035 84),(R (R Z4935 u62 62) u126 126),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6856 u44 44) u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2651 u20 20)⟩,⟨⟨Z354,(R (R Z4044 u62 62) u126 126),Z354,Z354⟩,⟨Z1199,Z5122,Z1199,Z1199⟩,⟨(R u102 (R Z1971 u101 101) 102),Z7332,(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,Z2870⟩,⟨⟨Z511,Z4370,Z511,Z511⟩,⟨Z1353,(R (R Z5429 u62 62) u126 126),Z1353,Z1353⟩,⟨Z2205,(R (R Z7463 u16 16) u80 80),Z2205,Z2205⟩,(R u124 Z3091 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3527,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4799,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1506 29),Z5710,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2516 113),(R (R Z7750 u44 44) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z259,Z3764,Z259,Z259⟩,⟨(R u93 Z1082 93),Z4981,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1762,(R (R Z6945 u16 16) u80 80),Z1762,Z1762⟩,(R u113 Z2708 113)⟩,⟨⟨Z392,(R (R Z4114 u62 62) u126 126),Z392,Z392⟩,⟨Z1231,(R (R Z5155 u62 62) u126 126),Z1231,Z1231⟩,⟨Z2030,(R (R Z7407 u16 16) u80 80),Z2030,Z2030⟩,Z2886⟩,⟨⟨Z545,(R (R Z4463 u62 62) u126 126),Z545,Z545⟩,⟨Z1376,Z5467,Z1376,Z1376⟩,⟨(R Z2240 u108 108),(R (R Z7481 u16 16) u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3264⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3585,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z927,Z4827,Z927,Z927⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5839,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2550 113),(R (R Z7829 u44 44) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u102 Z289 102),Z3824,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1125,(R (R Z5045 u62 62) u126 126),Z1125,Z1125⟩,⟨Z1821,(R (R Z7080 u16 16) u80 80),Z1821,Z1821⟩,Z2787⟩,⟨⟨Z465,(R (R Z4183 u62 62) u126 126),Z465,Z465⟩,⟨Z1247,Z5224,Z1247,Z1247⟩,⟨(R u102 Z2068 102),(R (R Z7426 u16 16) u80 80),(R u102 Z2068 102),(R u102 Z2068 102)⟩,Z2966⟩,⟨⟨Z564,(R (R Z4548 u62 62) u126 126),Z564,Z564⟩,⟨Z1412,Z5535,Z1412,Z1412⟩,⟨(R u109 (R u102 Z2364 102) 109),Z7576,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,Z3324⟩⟩,⟨⟨⟨Z139,Z3639,Z139,Z139⟩,⟨Z988,Z4885,Z988,Z988⟩,⟨(R Z1630 u16 16),(R (R Z6784 u16 16) u80 80),(R Z1630 u16 16),(R Z1630 u16 16)⟩,(R u49 Z2589 49)⟩,⟨⟨(R u103 Z330 103),Z3882,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1167,Z5090,Z1167,Z1167⟩,⟨(R Z1865 u108 108),(R (R (R (R Z7195 u16 16) u44 44) u80 80) u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2843⟩,⟨⟨Z495,Z4313,Z495,Z495⟩,⟨Z1309,(R (R Z5266 u62 62) u126 126),Z1309,Z1309⟩,⟨Z2156,(R (R Z7443 u16 16) u80 80),Z2156,Z2156⟩,(R u63 Z3017 63)⟩,⟨⟨(R Z615 u108 108),(R (R Z4702 u62 62) u126 126),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u84 Z1447 84),(R (R Z5596 u62 62) u126 126),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z7645 u44 44) u108 108),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3467,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z750 u13 13),Z4761,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u93 Z1484 93),Z5659,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2500 49),Z7704,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u84 Z186 84),Z3733,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1039 84),Z4955,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1712,(R (R Z6886 u16 16) u80 80),Z1712,Z1712⟩,(R u124 Z2659 124)⟩,⟨⟨Z360,Z4062,Z360,Z360⟩,⟨Z1204,Z5131,Z1204,Z1204⟩,⟨(R u102 (R Z1975 u101 101) 102),(R (R Z7363 u44 44) u108 108),(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,Z2874⟩,⟨⟨Z519,Z4406,Z519,Z519⟩,⟨Z1357,Z5438,Z1357,Z1357⟩,⟨(R Z2212 u44 44),(R (R (R (R Z7468 u16 16) u44 44) u80 80) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u124 Z3100 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3536,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z900,Z4806,Z900,Z900⟩,⟨(R u93 Z1529 93),Z5734,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2521 113),(R (R Z7776 u44 44) u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3774,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1096,(R (R Z4989 u62 62) u126 126),Z1096,Z1096⟩,⟨(R Z1787 u39 39),(R (R Z7068 u16 16) u80 80),(R Z1787 u39 39),(R Z1787 u39 39)⟩,Z2734⟩,⟨⟨Z402,Z4124,Z402,Z402⟩,⟨Z1235,Z5179,Z1235,Z1235⟩,⟨Z2050,(R (R Z7412 u16 16) u80 80),Z2050,Z2050⟩,Z2890⟩,⟨⟨Z550,Z4474,Z550,Z550⟩,⟨Z1383,(R (R Z5492 u62 62) u126 126),Z1383,Z1383⟩,⟨(R u109 Z2313 109),Z7501,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3284⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3595,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z936,(R (R Z4836 u62 62) u126 126),Z936,Z936⟩,⟨(R u93 Z1580 93),(R (R Z5848 u62 62) u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2555 113)⟩,⟨⟨(R u102 Z293 102),Z3830,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1140,Z5058,Z1140,Z1140⟩,⟨Z1828,Z7112,Z1828,Z1828⟩,(R u63 Z2805 63)⟩,⟨⟨Z475,Z4202,Z475,Z475⟩,⟨(R u29 Z1260 29),(R (R Z5233 u62 62) u126 126),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u102 Z2072 102),(R (R Z7430 u16 16) u80 80),(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R (R Z2972 u60 60) u62 62)⟩,⟨⟨Z573,(R (R Z4584 u62 62) u126 126),Z573,Z573⟩,⟨Z1419,(R (R Z5540 u62 62) u126 126),Z1419,Z1419⟩,⟨(R u45 Z2386 45),(R (R Z7613 u44 44) u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3335⟩⟩,⟨⟨⟨Z159,Z3651,Z159,Z159⟩,⟨(R u84 Z1020 84),(R (R Z4896 u62 62) u126 126),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1641,(R (R Z6788 u16 16) u80 80),Z1641,Z1641⟩,(R u113 Z2603 113)⟩,⟨⟨Z334,Z3886,Z334,Z334⟩,⟨Z1172,Z5098,Z1172,Z1172⟩,⟨(R Z1869 u108 108),(R (R Z7201 u16 16) u80 80),(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2850⟩,⟨⟨Z499,Z4321,Z499,Z499⟩,⟨Z1321,(R (R Z5296 u62 62) u126 126),Z1321,Z1321⟩,⟨(R Z2160 u44 44),(R (R Z7447 u16 16) u80 80),(R Z2160 u44 44),(R Z2160 u44 44)⟩,(R u124 Z3029 124)⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R (R Z4715 u62 62) u126 126),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨Z1451,(R (R Z5606 u62 62) u126 126),Z1451,Z1451⟩,⟨(R (R Z2461 u16 16) u44 44),Z7659,(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,Z3427⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36348 ok36348)
