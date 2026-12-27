import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s32418 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408159) (lf 135251742343216) (lf 57349)) (node (lf 100617059377319) (lf 139646432993344) (lf 100617059377319) (lf 100617059377319)) (node (lf 12819226783) (lf 9371729710346070769708) (lf 12819226783) (lf 12819226783)) (node (lf 7315693605) (lf 10403102742) (lf 7315693605) (lf 7315693605))) (node (node (lf 1188989885118226438) (lf 3424597) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 130304007577765) (lf 17047249022) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947140) (lf 11677581358) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127590605) (lf 16846274670) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 44533509398543) (lf 117653516083216) (lf 44533509398543) (lf 44533509398543)) (node (lf 16308936883) (lf 7527046286976412385308) (lf 16308936883) (lf 16308936883)) (node (lf 1098999269653364932) (lf 13690830912) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 113039213253971786519593046) (lf 7674638245168773726220) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 101165137297544) (lf 1376419) (lf 101165137297544) (lf 101165137297544)) (node (lf 12416639157) (lf 1116979577060065310) (lf 12416639157) (lf 12416639157)) (node (lf 6241755165) (lf 9372062999808240975958) (lf 6241755165) (lf 6241755165)) (node (lf 1139548160517701820) (lf 6493992586751244533782) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1204363) (lf 3375405) (lf 134153572876356) (lf 1204363)) (node (lf 128104447402149) (lf 13691543628) (lf 128104447402149) (lf 128104447402149)) (node (lf 97926090784102505085681668) (lf 1116987273641459756) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7449944167) (lf 16845684774) (lf 7449944167) (lf 7449944167))) (node (node (lf 7453250302387237781643) (lf 3309923) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026184060967) (lf 109962437656592) (lf 61026184060967) (lf 61026184060967)) (node (lf 130305886822541) (lf 954862082686713908) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203773452463) (lf 8559919828922833928200) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14161436819) (lf 819744752848519196) (lf 14161436819) (lf 14161436819)) (node (lf 99517816152213) (lf 963856087936139292) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108007568553951382) (lf 1117015860944044096) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204310192311) (lf 81373390077966) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14832345229) (lf 11543273516) (lf 14832345229) (lf 14832345229)) (node (lf 94905178124558540946620442) (lf 9372062969021915398174) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510338079) (lf 1130511267736879112) (lf 6510338079) (lf 6510338079)) (node (lf 8523817025) (lf 114359276273686) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 4630814725) (lf 3408183) (lf 4630814725) (lf 4630814725)) (node (lf 6789194545579406164104) (lf 139646433083459) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5436416069) (lf 136350985551916) (lf 5436416069) (lf 5436416069)) (node (lf 1621353597059760200) (lf 1130531061630828592) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 112711552966797) (lf 3187075) (lf 112711552966797) (lf 112711552966797)) (node (lf 96218744414351) (lf 1135002771930857488) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535523155985) (lf 123157382692916) (lf 44535523155985) (lf 44535523155985)) (node (lf 68727597867093) (lf 8560081958509419560968) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12147925125) (lf 774708756708950046) (lf 12147925125) (lf 12147925125)) (node (lf 65424767508519) (lf 9371900838335818137628) (lf 65424767508519) (lf 65424767508519)) (node (lf 778333) (lf 138551887888456) (lf 778333) (lf 778333)) (node (lf 8121131065) (lf 7674638246268285353998) (lf 8121131065) (lf 8121131065))) (node (node (lf 15033680028) (lf 12080930868) (lf 15033680028) (lf 15033680028)) (node (lf 1548349) (lf 100066833055798) (lf 1548349) (lf 1548349)) (node (lf 15101321425) (lf 936833944040112140) (lf 15101321425) (lf 15101321425)) (node (lf 3350935) (lf 114360215797796) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617368583) (lf 3178821) (lf 2617368583) (lf 2617368583)) (node (lf 1417261) (lf 1117010368419266646) (lf 1417261) (lf 1417261)) (node (lf 1044949476249731208) (lf 900815587818078254) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7449976939) (lf 936856485035114564) (lf 7449976939) (lf 7449976939))) (node (node (lf 25840603750407) (lf 107213926793232) (lf 25840603750407) (lf 25840603750407)) (node (lf 35737416605713) (lf 15033171984) (lf 35737416605713) (lf 35737416605713)) (node (lf 14295916691) (lf 1008906378532208694) (lf 14295916691) (lf 14295916691)) (node (lf 136905641205941) (lf 135249057988616) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14429642899) (lf 1116979577060089886) (lf 14429642899) (lf 14429642899)) (node (lf 135801968320663) (lf 6715398556030482104350) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826971) (lf 14362001486) (lf 1826971) (lf 1826971)) (node (lf 136905708339384) (lf 135249460641806) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 95119098552453) (lf 112155286855744) (lf 95119098552453) (lf 95119098552453)) (node (lf 16980091037) (lf 1376334) (lf 16980091037) (lf 16980091037)) (node (lf 1990887) (lf 1062934733740933134) (lf 1990887) (lf 1990887)) (node (lf 3408145) (lf 134151559610406) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 286727) (lf 3522847) (lf 8707746009480191049784) (lf 286727)) (node (lf 127005875314855) (lf 963880284506996808) (lf 127005875314855) (lf 127005875314855)) (node (lf 4362575929) (lf 7822230229749414133804) (lf 4362575929) (lf 4362575929)) (node (lf 15906709733) (lf 747687708499165220) (lf 15906709733) (lf 15906709733))) (node (node (lf 11342520453) (lf 3227993) (lf 11342520453) (lf 11342520453)) (node (lf 103915460010125) (lf 1144052854756982908) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323595) (lf 8265105211006091182126) (lf 130306155323595) (lf 130306155323595)) (node (lf 1135037413930598604) (lf 16846340214) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 44533509398537) (lf 286736) (lf 44533509398537) (lf 44533509398537)) (node (lf 1482805) (lf 9150359765465805717532) (lf 1482805) (lf 1482805)) (node (lf 9003002017000365523092) (lf 123151745400896) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905775538359) (lf 9002839847275296391180) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1286299) (lf 783720904101576748) (lf 1286299) (lf 1286299)) (node (lf 16711622839) (lf 112160789856286) (lf 16711622839) (lf 16711622839)) (node (lf 16980386013) (lf 9372063005305799114848) (lf 16980386013) (lf 16980386013)) (node (lf 115457101795695841518534718) (lf 6494001593950499291158) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1597587) (lf 3359023) (lf 130855843250256) (lf 1597587)) (node (lf 101716168335497) (lf 1135019264605519939) (lf 101716168335497) (lf 101716168335497)) (node (lf 117111747322053) (lf 7822338316140471222316) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449927719) (lf 1130533259983028262) (lf 7449927719) (lf 7449927719))) (node (node (lf 24740957921293) (lf 3309929) (lf 24740957921293) (lf 24740957921293)) (node (lf 91276186993368266130636814) (lf 1376272) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8707854109071898132620) (lf 1135006070465888308) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139654017663150) (lf 7674485120582419595272) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 46731190509587) (lf 918820090991370268) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702591025317) (lf 1134992876326354972) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510272585) (lf 17046683712) (lf 6510272585) (lf 6510272585)) (node (lf 9372063017957968232630) (lf 7674521152677973508110) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 10551816850382935736334) (lf 918841538044854318) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1548443) (lf 918828893258481708) (lf 1548443) (lf 1548443)) (node (lf 8523604047) (lf 1071941932593037320) (lf 8523604047) (lf 8523604047)) (node (lf 8389402689) (lf 134150485868566) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 13221568645) (lf 3277113) (lf 13221568645) (lf 13221568645)) (node (lf 8560118009301034123400) (lf 14227767363) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 4899512329) (lf 9372062976718496792620) (lf 4899512329) (lf 4899512329)) (node (lf 136904835915977) (lf 882806692436803640) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 918828892453707914) (lf 3539325) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 131403384938639) (lf 954863182198259728) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388905489) (lf 139650057355316) (lf 44535388905489) (lf 44535388905489)) (node (lf 112434676557187077582258228) (lf 8707691939896383438856) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 7822230220957683957892) (lf 89620801388574) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93694038668630720082395158) (lf 9371954881531346681884) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778315) (lf 8265096220299510841420) (lf 778315) (lf 778315)) (node (lf 991337) (lf 9076590795872761413646) (lf 991337) (lf 991337))) (node (node (lf 417827) (lf 100066497511478) (lf 417827) (lf 417827)) (node (lf 8389140541) (lf 112161460944960) (lf 8389140541) (lf 8389140541)) (node (lf 942181) (lf 1071941932861472780) (lf 942181) (lf 942181)) (node (lf 3547567) (lf 135250937036836) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208302727) (lf 3293509) (lf 11208302727) (lf 11208302727)) (node (lf 59926672416805) (lf 1135030262339436640) (lf 59926672416805) (lf 59926672416805)) (node (lf 1663051) (lf 11677466670) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 1071964473856475204) (lf 16040943819) (lf 16040943819))) (node (node (lf 96217938911367) (lf 100066497314832) (lf 96217938911367) (lf 96217938911367)) (node (lf 1369129474381414416) (lf 86871887822876) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1744981) (lf 117659958689846) (lf 1744981) (lf 1744981)) (node (lf 139104664330421) (lf 78074720927756) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12282159239) (lf 107213927809068) (lf 12282159239) (lf 12282159239)) (node (lf 9076626847213796245654) (lf 95668115193886) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056395) (lf 16912449614) (lf 2056395) (lf 2056395)) (node (lf 1007731) (lf 90169885884436) (lf 1007731) (lf 1007731))) (node (node (lf 99517413499013) (lf 116553870237760) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592303) (lf 1117015864165466208) (lf 4362592303) (lf 4362592303)) (node (lf 1925315) (lf 738675560972320788) (lf 1925315) (lf 1925315)) (node (lf 3277077) (lf 8781478938181588418608) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138821) (lf 3260709) (lf 129754720993336) (lf 1138821)) (node (lf 6715398561535624495238) (lf 1135017065582231619) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 614467) (lf 7527091331768779194412) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 16845668388) (lf 16443613413) (lf 16443613413))) (node (node (lf 900812293645844612) (lf 3359067) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 8707709976289488486564) (lf 1116978477548142608) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886871693) (lf 9298167915131978907694) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298226494919463764140) (lf 1130534363923857512) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10035389090457605750792) (lf 138546787147792) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 31339638464533) (lf 8264952078723155656732) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104422856248672278) (lf 963886874261880896) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905775440087) (lf 8560172032700990390284) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1286173) (lf 900827139401121836) (lf 1286173) (lf 1286173)) (node (lf 16711622825) (lf 10603839518) (lf 16711622825) (lf 16711622825)) (node (lf 14832803997) (lf 139654889193596) (lf 14832803997) (lf 14832803997)) (node (lf 1148555360443678910) (lf 6789194535126662774806) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1409359877) (lf 3522863) (lf 135255500439656) (lf 1409359877)) (node (lf 97318121808009) (lf 117658683621454) (lf 97318121808009) (lf 97318121808009)) (node (lf 125908377247941) (lf 9298077842039919706156) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257831) (lf 828759096714264624) (lf 15638257831) (lf 15638257831))) (node (node (lf 81000834017446539126980612) (lf 3162479) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318524510375) (lf 11543085072) (lf 97318524510375) (lf 97318524510375)) (node (lf 12322920488879407095882) (lf 112162266251316) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 16577896691) (lf 6051207670890045292552) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182981059645083369476) (lf 954852741669879836) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9002857885867424759972) (lf 9298059818845317169180) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8120967253) (lf 112163608428616) (lf 8120967253) (lf 8120967253)) (node (lf 2039929) (lf 8560027918612425900046) (lf 2039929) (lf 2039929))) (node (node (lf 86441664369572064459407374) (lf 11678277678) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564827) (lf 954858789789138990) (lf 1564827) (lf 1564827)) (node (lf 17114603743) (lf 698140415009931276) (lf 17114603743) (lf 17114603743)) (node (lf 3187075) (lf 91270471270436) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074183301) (lf 3506491) (lf 11074183301) (lf 11074183301)) (node (lf 3020251147) (lf 1135023667417153620) (lf 3020251147) (lf 3020251147)) (node (lf 57729796874249) (lf 7379517380278345973806) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108474212521) (lf 1130531062167699512) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 17043571204107) (lf 3211649) (lf 17043571204107) (lf 17043571204107)) (node (lf 8781442908838841073806) (lf 1008916274136809488) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 123159329734856) (lf 1008906378532094006) (lf 123159329734856) (lf 123159329734856)) (node (lf 136905641320629) (lf 8560172030501967134728) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 30238650327047) (lf 89620801503262) (lf 30238650327047) (lf 30238650327047)) (node (lf 101717107859607) (lf 9298275991627431346204) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827037) (lf 123158993305676) (lf 1827037) (lf 1827037)) (node (lf 136905775554793) (lf 8560117990604973473806) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1466531) (lf 12215148598) (lf 1466531) (lf 1466531)) (node (lf 4094009373) (lf 138549740404800) (lf 4094009373) (lf 4094009373)) (node (lf 942147) (lf 792718756098211854) (lf 942147) (lf 942147)) (node (lf 3227913) (lf 9076590809066900946982) (lf 3227913) (lf 3227913)))) (node (node (node (lf 747680011046158471) (lf 3457357) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 90673421184014633310388236) (lf 16644333688) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 13758980235) (lf 7822320302841473335342) (lf 13758980235) (lf 13758980235)) (node (lf 59930162339885) (lf 1130538759554515012) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 95668115988618) (lf 109962102112272) (lf 95668115988618) (lf 95668115988618)) (node (lf 11879678120) (lf 783718704608559132) (lf 11879678120) (lf 11879678120)) (node (lf 5704818709) (lf 136351656640566) (lf 5704818709) (lf 5704818709)) (node (lf 9150688575524852891828) (lf 7674512144379207122956) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 7896026205551422750854) (lf 100066833752118) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737953558581) (lf 7896026205547059920926) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321749) (lf 123159530176596) (lf 6510321749) (lf 6510321749)) (node (lf 2056435) (lf 96766955749396) (lf 2056435) (lf 2056435))) (node (node (lf 8412490009117514285188) (lf 1335360) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228309023) (lf 16912810108) (lf 4228309023) (lf 4228309023)) (node (lf 1597603) (lf 882790749048438804) (lf 1597603) (lf 1597603)) (node (lf 3326231) (lf 7674728336952530599984) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1138823) (lf 3211559) (lf 114362363281476) (lf 1138823)) (node (lf 8486322024707295297670) (lf 112161125417036) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1728707) (lf 954857684640202796) (lf 1728707) (lf 1728707)) (node (lf 16443547813) (lf 792724804284579878) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476770955) (lf 3318163) (lf 11476770955) (lf 11476770955)) (node (lf 8707709976289488437388) (lf 1144001175226662928) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121510062301325) (lf 139649654702126) (lf 121510062301325) (lf 121510062301325)) (node (lf 69826438291503) (lf 5239505895649074839560) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12013707411) (lf 92369916755996) (lf 12013707411) (lf 12013707411)) (node (lf 93089501971846011145191444) (lf 819740899323330588) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 122060220809366) (lf 1008923970718318656) (lf 122060220809366) (lf 122060220809366)) (node (lf 140204310421687) (lf 135249326424076) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 85837127663780156267462668) (lf 94563235029036) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 499755) (lf 123155906297886) (lf 499755) (lf 499755)) (node (lf 1826911) (lf 1130485978969063432) (lf 1826911) (lf 1826911)) (node (lf 8523849849) (lf 9076590800270807924758) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 2483134469) (lf 3309873) (lf 2483134469) (lf 2483134469)) (node (lf 128104447385737) (lf 1597518) (lf 128104447385737) (lf 128104447385737)) (node (lf 8412634141899923931268) (lf 117659287601196) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108016365787996326) (lf 11812429872) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 112711552835723) (lf 3162487) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318524477583) (lf 900815587817930768) (lf 97318524477583) (lf 97318524477583)) (node (lf 12322920488879407095822) (lf 1116991671688085556) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 16577880243) (lf 91268592222216) (lf 16577880243) (lf 16577880243))) (node (node (lf 99516339626131) (lf 1134992876326379548) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424645268) (lf 10469621788) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1549304248956272724) (lf 116561655005256) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8121147497) (lf 8560036925811680657422) (lf 8121147497) (lf 8121147497))) (node (node (lf 1302685) (lf 900827139937992756) (lf 1302685) (lf 1302685)) (node (lf 2056371) (lf 12080971828) (lf 2056371) (lf 2056371)) (node (lf 17114587295) (lf 792710508485935116) (lf 17114587295) (lf 17114587295)) (node (lf 3260675) (lf 9002803831672416895012) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1006706695) (lf 3440961) (lf 1006706695) (lf 1006706695)) (node (lf 15772000427) (lf 14362632278) (lf 15772000427) (lf 15772000427)) (node (lf 128106595131529) (lf 100067235512366) (lf 128106595131529) (lf 128106595131529)) (node (lf 1049465172316979368) (lf 1130538758749208632) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 25840603766799) (lf 11275624464) (lf 25840603766799) (lf 25840603766799)) (node (lf 1450033) (lf 638992) (lf 1450033) (lf 1450033)) (node (lf 123159329734856) (lf 109963377180726) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104933028069) (lf 127552476479496) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10256777044238822162438) (lf 963857187447791646) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 135801968418983) (lf 11275583518) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810587) (lf 139651667968076) (lf 1810587) (lf 1810587)) (node (lf 136905708437736) (lf 127552879132686) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10773348923200854310916) (lf 1144021519950659638) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12685058205) (lf 13423149128) (lf 12685058205) (lf 12685058205)) (node (lf 1990885) (lf 10403037198) (lf 1990885) (lf 1990885)) (node (lf 3195149) (lf 114360350015526) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1188959098322862084) (lf 3457359) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 130304007577771) (lf 16912449603) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928820162629) (lf 8265060175009817395246) (lf 59928820162629) (lf 59928820162629)) (node (lf 13429720636300764741676) (lf 16846225512) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 26939175854093) (lf 10939383824) (lf 26939175854093) (lf 26939175854093)) (node (lf 7717953587) (lf 11275567132) (lf 7717953587) (lf 7717953587)) (node (lf 134704470319301) (lf 9372062982216054931510) (lf 134704470319301) (lf 134704470319301)) (node (lf 69827109511255) (lf 90169349013516) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1220745) (lf 11275624526) (lf 1220745) (lf 1220745)) (node (lf 1405189058262908980) (lf 954849988058808350) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 6241820749) (lf 123159664394326) (lf 6241820749) (lf 6241820749)) (node (lf 114852565098911132447113276) (lf 107762072190996) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 56628540203047) (lf 136347495456832) (lf 56628540203047) (lf 56628540203047)) (node (lf 8523341855) (lf 1144052855092527228) (lf 8523341855) (lf 8523341855)) (node (lf 7852597349) (lf 1071941933398343700) (lf 7852597349) (lf 7852597349)) (node (lf 3473693) (lf 127555160834096) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 155653) (lf 3440927) (lf 9076734929752535203888) (lf 155653)) (node (lf 96218610196615) (lf 918844288233209928) (lf 96218610196615) (lf 96218610196615)) (node (lf 17114325167) (lf 810742495222071340) (lf 17114325167) (lf 17114325167)) (node (lf 7852564549) (lf 16845553686) (lf 7852564549) (lf 7852564549))) (node (node (lf 1188989885118226436) (lf 3424599) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 103915728511117) (lf 1135043456478969976) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344237589254090412032012) (lf 1144009971320078382) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127590573) (lf 16375832692) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 26939175837705) (lf 123156241842192) (lf 26939175837705) (lf 26939175837705)) (node (lf 12282388627) (lf 774704903049543708) (lf 12282388627) (lf 12282388627)) (node (lf 990909030104334484) (lf 1144026463994478656) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 113038991888536552793096246) (lf 9002803818478277361676) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 237595) (lf 1376323) (lf 237595) (lf 237595)) (node (lf 136901614297269) (lf 1144001175226941470) (lf 136901614297269) (lf 136901614297269)) (node (lf 8389369885) (lf 136354475212896) (lf 8389369885) (lf 8389369885)) (node (lf 9335178535360133824700) (lf 7231862349700968775702) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1335435) (lf 3391789) (lf 135253084520516) (lf 1335435)) (node (lf 101716705222823) (lf 13690830915) (lf 101716705222823) (lf 101716705222823)) (node (lf 97926681079912863791333380) (lf 7527172396562072010796) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986815079) (lf 936839992360697894) (lf 7986815079) (lf 7986815079))) (node (node (lf 1155085) (lf 3178857) (lf 1155085) (lf 1155085)) (node (lf 61026184060943) (lf 112161460944912) (lf 61026184060943) (lf 61026184060943)) (node (lf 8707854109071898132676) (lf 963869282075672628) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139654017663206) (lf 6493893499862860808200) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 7748434236364146507923) (lf 89620667170844) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322573477) (lf 1008892084880932892) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510272597) (lf 1144037459110920256) (lf 6510272597) (lf 6510272597)) (node (lf 135805189939383) (lf 7674512145478718750734) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 103914386137229) (lf 13087637548) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564861) (lf 783720904437121068) (lf 1564861) (lf 1564861)) (node (lf 6376054863) (lf 10402988040) (lf 6376054863) (lf 6376054863)) (node (lf 8523620417) (lf 127553416003606) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 9463472261) (lf 3424567) (lf 9463472261) (lf 9463472261)) (node (lf 8560118009301034123428) (lf 963886874261880899) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 57729796874309) (lf 138550008840236) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282196222757368004680) (lf 1062946279485440048) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 774704907278172292) (lf 3219847) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 131403384971431) (lf 1144009971319816208) (lf 131403384971431) (lf 131403384971431)) (node (lf 53331750412361) (lf 9150593965840568942644) (lf 53331750412361) (lf 53331750412361)) (node (lf 68727597867061) (lf 9002803816279254106120) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14295408773) (lf 878296495940796446) (lf 14295408773) (lf 14295408773)) (node (lf 65424767508503) (lf 117658213859356) (lf 65424767508503) (lf 65424767508503)) (node (lf 761931) (lf 139651399532616) (lf 761931) (lf 761931)) (node (lf 8121131113) (lf 8560081961807954444302) (lf 8121131113) (lf 8121131113))) (node (node (lf 303139) (lf 100066497396790) (lf 303139) (lf 303139)) (node (lf 4362575925) (lf 954863187835650102) (lf 4362575925) (lf 4362575925)) (node (lf 15101305041) (lf 1044920335097200652) (lf 15101305041) (lf 15101305041)) (node (lf 3449251) (lf 127554355527716) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617434119) (lf 3195205) (lf 2617434119) (lf 2617434119)) (node (lf 26941055131685) (lf 15033720928) (lf 26941055131685) (lf 26941055131685)) (node (lf 127556839309448) (lf 954858784151830574) (lf 127556839309448) (lf 127556839309448)) (node (lf 16040960235) (lf 1044942876092203076) (lf 16040960235) (lf 16040960235))) (node (node (lf 43433863667727) (lf 95668450738192) (lf 43433863667727) (lf 43433863667727)) (node (lf 11215908654132681342992) (lf 16643981328) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16309215443) (lf 12214452278) (lf 16309215443) (lf 16309215443)) (node (lf 136905641074869) (lf 9003056017858387312648) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10671546503) (lf 1134993975838007326) (lf 10671546503) (lf 10671546503)) (node (lf 7010591510958326464662) (lf 7379481342685233922078) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728715) (lf 15033172046) (lf 1728715) (lf 1728715)) (node (lf 136905574121656) (lf 9076734911060837531662) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 125905692598437) (lf 10939383872) (lf 125905692598437) (lf 125905692598437)) (node (lf 1135011022027194524) (lf 14228455508) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 1892547) (lf 1071941932995690510) (lf 1892547) (lf 1892547)) (node (lf 3457297) (lf 135251071254566) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 548871) (lf 3178789) (lf 9002893914660080746552) (lf 548871)) (node (lf 127004935774343) (lf 13422362659) (lf 127004935774343) (lf 127004935774343)) (node (lf 4362543153) (lf 98967589650476) (lf 4362543153) (lf 4362543153)) (node (lf 16443580645) (lf 792723704772952100) (lf 16443580645) (lf 16443580645))) (node (node (lf 13490004101) (lf 3277145) (lf 13490004101) (lf 13490004101)) (node (lf 130304812884133) (lf 1144052852273938499) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724082829) (lf 117659421818926) (lf 114912724082829) (lf 114912724082829)) (node (lf 1135037413930598572) (lf 1044949473161969744) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10035244958226898321416) (lf 1335312) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 31339638579237) (lf 9297933718055750565916) (lf 31339638579237) (lf 31339638579237)) (node (lf 1098999269653250196) (lf 639040) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140204444672231) (lf 9076626823570268815372) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1302683) (lf 878297596391964716) (lf 1302683) (lf 1302683)) (node (lf 12416622761) (lf 9371864810638310735902) (lf 12416622761) (lf 12416622761)) (node (lf 15101304989) (lf 9372081019704308629600) (lf 15101304989) (lf 15101304989)) (node (lf 140204310388959) (lf 91269531746326) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 7158066364012550996100) (lf 3408175) (lf 134154378182736) (lf 7158066364012550996100)) (node (lf 128105521160359) (lf 1144026466477916236) (lf 128105521160359) (lf 128105521160359)) (node (lf 125907840344261) (lf 8265060173910305767468) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986798631) (lf 1071947981182058534) (lf 7986798631) (lf 7986798631))) (node (node (lf 42333143965709) (lf 3342697) (lf 42333143965709) (lf 42333143965709)) (node (lf 91277957943850287122169894) (lf 783720896249823248) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854107422429315212) (lf 109963242962996) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139654017630382) (lf 8559928836122088685576) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 46732801187861) (lf 918841536836894748) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702859460773) (lf 1144000075715313692) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120967255) (lf 1135043453861691456) (lf 8120967255) (lf 8120967255)) (node (lf 9150697582724241866934) (lf 8559964868217642598414) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10551960965571011592206) (lf 95668451000366) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 2056381) (lf 954857690277511212) (lf 2056381) (lf 2056381)) (node (lf 6375989279) (lf 1130538755527983112) (lf 6375989279) (lf 6375989279)) (node (lf 8120967233) (lf 135249997512726) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 10000375941) (lf 3359035) (lf 10000375941) (lf 10000375941)) (node (lf 8560118009301034107016) (lf 1117009263874179139) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 57729259970569) (lf 7379508373079091216430) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835915945) (lf 1130511270958104632) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7527046286980775231620) (lf 3359103) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 131404458745999) (lf 12214255632) (lf 131404458745999) (lf 131404458745999)) (node (lf 53331750395921) (lf 9298276004821570879540) (lf 53331750395921) (lf 53331750395921)) (node (lf 112434676557187076642734132) (lf 9002839845076273135624) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1237015) (lf 900809546275553310) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 136349911810076) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 680011) (lf 116561923440716) (lf 680011) (lf 680011)) (node (lf 8121032761) (lf 7231952417295469838350) (lf 8121032761) (lf 8121032761))) (node (node (lf 1351843) (lf 954863187500105782) (lf 1351843) (lf 1351843)) (node (lf 4094074925) (lf 11274928192) (lf 4094074925) (lf 4094074925)) (node (lf 827427) (lf 698139315632504846) (lf 827427) (lf 827427)) (node (lf 3383707) (lf 6789194543922755797030) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10134610055) (lf 3342661) (lf 10134610055) (lf 10134610055)) (node (lf 59926672416781) (lf 1135030264486920288) (lf 59926672416781) (lf 59926672416781)) (node (lf 5302231115) (lf 1116988373153087534) (lf 5302231115) (lf 5302231115)) (node (lf 16040943787) (lf 1098986071620747332) (lf 16040943787) (lf 16040943787))) (node (node (lf 783713206178758790) (lf 10939269136) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 97318524526761) (lf 9150296715071022415900) (lf 97318524526761) (lf 97318524526761)) (node (lf 5704933445) (lf 9150548930943806783542) (lf 5704933445) (lf 5704933445)) (node (lf 9298276040563618513108) (lf 7674485122781442850828) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14429642887) (lf 95668787241006) (lf 14429642887) (lf 14429642887)) (node (lf 9076653869361651826838) (lf 9371729702649489375262) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1663131) (lf 17046683726) (lf 1663131) (lf 1663131)) (node (lf 1007723) (lf 91269397528596) (lf 1007723) (lf 1007723))) (node (node (lf 125906229502117) (lf 117658683621440) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592287) (lf 1135030262674980960) (lf 4362592287) (lf 4362592287)) (node (lf 1925283) (lf 747682760227078164) (lf 1925283) (lf 1925283)) (node (lf 3162391) (lf 9002839867066505691184) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 134152767569976) (lf 1204357)) (node (lf 8486322024707362447522) (lf 1135017070347386952) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 680003) (lf 819749695416352812) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 1044925283906158628) (lf 15906676933) (lf 15906676933))) (node (node (lf 1138699) (lf 3391835) (lf 1138699) (lf 1138699)) (node (lf 8707655931444491223180) (lf 900806791724777488) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121510062301381) (lf 9371954891426951331886) (lf 121510062301381) (lf 121510062301381)) (node (lf 1135037413527748780) (lf 1071986464089030764) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10035389090457605734408) (lf 139648916504592) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 64325255864357) (lf 98966515908636) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116164759) (lf 1008922871206674496) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775440055) (lf 114358605185036) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 10478020865789331144716) (lf 918828892922937388) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1116994424628740264) (lf 1144001175227056158) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 16980353229) (lf 698134917183275016) (lf 16980353229) (lf 16980353229)) (node (lf 1148555360443547838) (lf 7231916392896497319958) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 2483101701) (lf 3178801) (lf 134156257230956) (lf 2483101701)) (node (lf 128104984289445) (lf 117653516173379) (lf 128104984289445) (lf 128104984289445)) (node (lf 117111747289221) (lf 9371864818334892130348) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577847527) (lf 1130504673351368752) (lf 16577847527) (lf 16577847527))) (node (node (lf 81000834017453136196747268) (lf 3285391) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 97318524510351) (lf 1116987273641295888) (lf 97318524510351) (lf 97318524510351)) (node (lf 12322848423588720623630) (lf 9150503893848021368884) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 16443662547) (lf 82472499068936) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537312403) (lf 10940022812) (lf 10537312403) (lf 10537312403)) (node (lf 9002857885867424759956) (lf 918820091125661724) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8120868937) (lf 13422411848) (lf 8120868937) (lf 8120868937)) (node (lf 8121147509) (lf 6494001589552452780046) (lf 8121147509) (lf 8121147509))) (node (node (lf 10671546511) (lf 11677491246) (lf 10671546511) (lf 10671546511)) (node (lf 2056383) (lf 11678318638) (lf 2056383) (lf 2056383)) (node (lf 15101321375) (lf 738675560435449868) (lf 15101321375) (lf 15101321375)) (node (lf 3195139) (lf 6789194542823244169252) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221666949) (lf 3350935) (lf 13221666949) (lf 13221666949)) (node (lf 3154468875) (lf 1144030864524427348) (lf 3154468875) (lf 3154468875)) (node (lf 7047028745) (lf 819750794927980590) (lf 7047028745) (lf 7047028745)) (node (lf 136904835670185) (lf 1130533261190987832) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 25839664226315) (lf 3244417) (lf 25839664226315) (lf 25839664226315)) (node (lf 8781505959783715651726) (lf 13422362640) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027423944) (lf 12214337590) (lf 14027423944) (lf 14027423944)) (node (lf 139104664576213) (lf 8781532959386884407304) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 47830836371463) (lf 954852741804097566) (lf 47830836371463) (lf 47830836371463)) (node (lf 135802102669479) (lf 9372080982320913285148) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810643) (lf 9150593979034708475980) (lf 1810643) (lf 1810643)) (node (lf 136905775554745) (lf 9002839848374808018958) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1351717) (lf 12214362166) (lf 1351717) (lf 1351717)) (node (lf 8389107757) (lf 139649252048960) (lf 8389107757) (lf 8389107757)) (node (lf 106994141370981130044981282) (lf 792711607997562894) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260681) (lf 101166210285606) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1122313) (lf 3539277) (lf 1122313) (lf 1122313)) (node (lf 90673421238059478307651596) (lf 16643981379) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1053954476615417994) (lf 109962840309806) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68726792233005) (lf 13959913552) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 95668115988614) (lf 109964249595920) (lf 95668115988614) (lf 95668115988614)) (node (lf 1466419) (lf 92369446240284) (lf 1466419) (lf 1466419)) (node (lf 7852433429) (lf 138550679928886) (lf 7852433429) (lf 7852433429)) (node (lf 9298262528114529304756) (lf 6051207673089068548108) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1237141) (lf 11275624512) (lf 1237141) (lf 1237141)) (node (lf 66524279136309) (lf 8264961087021922041886) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510321741) (lf 136353669906516) (lf 6510321741) (lf 6510321741)) (node (lf 2056427) (lf 7674638249566820237332) (lf 2056427) (lf 2056427))) (node (node (lf 8412526037914533249156) (lf 548928) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8523341879) (lf 17047027838) (lf 8523341879) (lf 8523341879)) (node (lf 8929278100447367282850) (lf 10403086356) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375389) (lf 8560172052492199690288) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204359) (lf 3260711) (lf 127556503011396) (lf 1204359)) (node (lf 97318121824421) (lf 112155421147203) (lf 97318121824421) (lf 97318121824421)) (node (lf 1613893) (lf 963864884029161516) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 1130500274633703462) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624254603) (lf 3514795) (lf 13624254603) (lf 13624254603)) (node (lf 1433647) (lf 94569274638352) (lf 1433647) (lf 1433647)) (node (lf 130306155323533) (lf 819754093462863924) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826438094895) (lf 6493884492663606050824) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14161191059) (lf 774708756574732316) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337380) (lf 8264961085922410414108) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108007568553951382) (lf 14362001472) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 135805995245751) (lf 8560226075896518934540) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10537312397) (lf 107213927071788) (lf 10537312397) (lf 10537312397)) (node (lf 516147) (lf 136350046027806) (lf 516147) (lf 516147)) (node (lf 6510338135) (lf 738675560167014408) (lf 6510338135) (lf 6510338135)) (node (lf 8523849825) (lf 101165136543766) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 4630618117) (lf 3391797) (lf 4630618117) (lf 4630618117)) (node (lf 128105521225897) (lf 136347495546947) (lf 128105521225897) (lf 128105521225897)) (node (lf 8412670170696942895236) (lf 123156845821996) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1908841) (lf 16845766704) (lf 1908841) (lf 1908841))) (node (node (lf 95118293049477) (lf 3252619) (lf 95118293049477) (lf 95118293049477)) (node (lf 131403519221927) (lf 918829986595848208) (lf 131403519221927) (lf 131403519221927)) (node (lf 1712209) (lf 116560312827956) (lf 1712209) (lf 1712209)) (node (lf 16309182643) (lf 7231916385199915925512) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537312389) (lf 1144000075715338268) (lf 10537312389) (lf 10537312389)) (node (lf 1499191) (lf 1116978477548552220) (lf 1499191) (lf 1499191)) (node (lf 1549304248285167688) (lf 117661166649416) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 66528440295481) (lf 6789194530728616263694) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 15100797085) (lf 918841538447507508) (lf 15100797085) (lf 15100797085)) (node (lf 1400987) (lf 1116991674909655092) (lf 1400987) (lf 1400987)) (node (lf 1843297) (lf 882790748511567884) (lf 1843297) (lf 1843297)) (node (lf 3285391) (lf 7231952429390097743908) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1543577607) (lf 3473729) (lf 1543577607) (lf 1543577607)) (node (lf 11745452171) (lf 14362001475) (lf 11745452171) (lf 11745452171)) (node (lf 128107132035209) (lf 9150404811357684154414) (lf 128107132035209) (lf 128107132035209)) (node (lf 9150634525732254580904) (lf 13154607172) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 43432789811215) (lf 13087604752) (lf 43432789811215) (lf 43432789811215)) (node (lf 35737416622125) (lf 139646433083408) (lf 35737416622125) (lf 35737416622125)) (node (lf 5839167571) (lf 8265060179407863906358) (lf 5839167571) (lf 5839167571)) (node (lf 139104933028053) (lf 129751499767816) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10256777044239291965446) (lf 10940039198) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 135801968418967) (lf 7379472335485979164702) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827027) (lf 9372081008709192351820) (lf 1827027) (lf 1827027)) (node (lf 1121531563521933496) (lf 129751902421006) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10773348927598900822020) (lf 109962102112320) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 16980091061) (lf 1144024267790205000) (lf 16980091061) (lf 16980091061)) (node (lf 1876163) (lf 16845488142) (lf 1876163) (lf 1876163)) (node (lf 3244301) (lf 127554489745446) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9740205138888510980100) (lf 3539279) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130303739125925) (lf 16913031292) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388872717) (lf 112161863598126) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127639757) (lf 15838961772) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 44531361898509) (lf 5235040272) (lf 44531361898509) (lf 44531361898509)) (node (lf 3691405331) (lf 1116985077034582044) (lf 3691405331) (lf 3691405331)) (node (lf 134704470319253) (lf 13422362688) (lf 134704470319253) (lf 134704470319253)) (node (lf 66528440148023) (lf 9002749775282748817420) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1515669) (lf 13087604814) (lf 1515669) (lf 1515669)) (node (lf 1405189058732695606) (lf 963857187447767070) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 8389369941) (lf 136353804124246) (lf 8389369941) (lf 8389369941)) (node (lf 1139548161054703836) (lf 114359142055956) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10846928735012479320070) (lf 138549404860480) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12819292335) (lf 7527055302971760164908) (lf 12819292335) (lf 12819292335)) (node (lf 7047258181) (lf 1098963531162615828) (lf 7047258181) (lf 7047258181)) (node (lf 3490077) (lf 129754184122416) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 90119) (lf 3473695) (lf 107764488110136) (lf 90119)) (node (lf 127005338443943) (lf 954873085252239432) (lf 127005338443943) (lf 127005338443943)) (node (lf 17114325151) (lf 7379508371979579588652) (lf 17114325151) (lf 17114325151)) (node (lf 7852564517) (lf 1130531059885998102) (lf 7852564517) (lf 7852564517))) (node (node (lf 11342520455) (lf 3178841) (lf 11342520455) (lf 11342520455)) (node (lf 130304812916909) (lf 1135043453861691459) (lf 130304812916909) (lf 130304812916909)) (node (lf 100344827939109294114947084) (lf 8265096203806836424750) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307497500845) (lf 16846323828) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 44531361882121) (lf 123151745310736) (lf 44531361882121) (lf 44531361882121)) (node (lf 16308953267) (lf 8264916049926136627228) (lf 16308953267) (lf 16308953267)) (node (lf 1098999269653364884) (lf 116553870327872) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140204444672243) (lf 7231952416195958210572) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 253979) (lf 1597608) (lf 253979) (lf 253979)) (node (lf 12416639145) (lf 7822320294045380313118) (lf 12416639145) (lf 12416639145)) (node (lf 15101305045) (lf 138553498501216) (lf 15101305045) (lf 15101305045)) (node (lf 2089087) (lf 90170020102166) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597579) (lf 3457325) (lf 127557308317776) (lf 1597579)) (node (lf 97318121824393) (lf 13691805772) (lf 97318121824393) (lf 97318121824393)) (node (lf 97926681115941660810297348) (lf 109962706092076) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274535) (lf 1044926383417786406) (lf 7047274535) (lf 7047274535))) (node (node (lf 15944059559947) (lf 3211625) (lf 15944059559947) (lf 15944059559947)) (node (lf 25841409253391) (lf 116559507521552) (lf 25841409253391) (lf 25841409253391)) (node (lf 8117504253868195217548) (lf 1008905279020466228) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1144045712696983726) (lf 7231763262812585050120) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1220629) (lf 85766403784732) (lf 1220629) (lf 1220629)) (node (lf 134702322573461) (lf 10469507100) (lf 134702322573461) (lf 134702322573461)) (node (lf 5839167561) (lf 16643981376) (lf 5839167561) (lf 5839167561)) (node (lf 9372063017957968363734) (lf 6493929531958414721038) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 8117414155484147122316) (lf 95668450885678) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548467) (lf 810742502201393196) (lf 1548467) (lf 1548467)) (node (lf 8523604055) (lf 16845438984) (lf 8523604055) (lf 8523604055)) (node (lf 8389599329) (lf 129752439291926) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 10000343173) (lf 3178809) (lf 10000343173) (lf 10000343173)) (node (lf 8560081976655523119240) (lf 1008922877850550356) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 44535120437257) (lf 139649520484396) (lf 44535120437257) (lf 44535120437257)) (node (lf 1621361843598311496) (lf 1071953478740197424) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 918820095354028164) (lf 3391869) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 131403384971407) (lf 12080021520) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535523123217) (lf 136351522422836) (lf 44535523123217) (lf 44535523123217)) (node (lf 66528305913909) (lf 7231952413996934955016) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14295670933) (lf 783715955963707422) (lf 14295670933) (lf 14295670933)) (node (lf 30239992635415) (lf 123155772080156) (lf 30239992635415) (lf 30239992635415)) (node (lf 1007709) (lf 13690847308) (lf 1007709) (lf 1007709)) (node (lf 66528306077753) (lf 8781442890692871716878) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 319523) (lf 900827140072210486) (lf 319523) (lf 319523)) (node (lf 4362575917) (lf 12215189558) (lf 4362575917) (lf 4362575917)) (node (lf 123709958095056) (lf 1062934733606715404) (lf 123709958095056) (lf 123709958095056)) (node (lf 3482023) (lf 129753378816036) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9597689991) (lf 3227973) (lf 9597689991) (lf 9597689991)) (node (lf 24741897609229) (lf 15033983072) (lf 24741897609229) (lf 24741897609229)) (node (lf 127557309112456) (lf 963865983540789294) (lf 127557309112456) (lf 127557309112456)) (node (lf 15906726091) (lf 1130531062973005892) (lf 15906726091) (lf 15906726091))) (node (node (lf 81605370723237347941498886) (lf 95662008287248) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1369129474381430828) (lf 16912449552) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14430134419) (lf 1116992771199713334) (lf 14430134419) (lf 14430134419)) (node (lf 139104664461525) (lf 6493893502061884063756) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12282224791) (lf 1144001175226966046) (lf 12282224791) (lf 12282224791)) (node (lf 9076653869361651925158) (lf 7822203200455068467230) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056403) (lf 1117015860944044110) (lf 2056403) (lf 2056403)) (node (lf 1024123) (lf 82473304375316) (lf 1024123) (lf 1024123))) (node (node (lf 99517145063557) (lf 5235040320) (lf 99517145063557) (lf 99517145063557)) (node (lf 1564735) (lf 14362673238) (lf 1564735) (lf 1564735)) (node (lf 1892515) (lf 1130534357884059662) (lf 1892515) (lf 1892515)) (node (lf 3358995) (lf 101166881374256) (lf 3358995) (lf 3358995))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 114361557975096) (lf 77978150488493595035746308)) (node (lf 100617059360903) (lf 13422362691) (lf 100617059360903) (lf 100617059360903)) (node (lf 11806208975238779568176) (lf 9150395803058917769260) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638241477) (lf 882795697320525860) (lf 15638241477) (lf 15638241477))) (node (node (lf 110512261111941) (lf 3293529) (lf 110512261111941) (lf 110512261111941)) (node (lf 130303739076749) (lf 92369445945360) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871749) (lf 123156980039726) (lf 130305886871749) (lf 130305886871749)) (node (lf 1067481769849749676) (lf 1071971070926241872) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10035389073414974177288) (lf 548880) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 31339638579221) (lf 8264925057125391384604) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761367) (lf 136347495546944) (lf 1761367) (lf 1761367)) (node (lf 140204444672215) (lf 107761535320076) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1269907) (lf 819749701120606252) (lf 1269907) (lf 1269907)) (node (lf 136901614280873) (lf 954849988058923038) (lf 136901614280873) (lf 136901614280873)) (node (lf 14832804045) (lf 138555109113976) (lf 14832804045) (lf 14832804045)) (node (lf 140204310388927) (lf 7674593214670058078230) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1089541) (lf 3457327) (lf 129757942218856) (lf 1089541)) (node (lf 128104447402121) (lf 1144026463994478659) (lf 128104447402121) (lf 128104447402121)) (node (lf 112713432342661) (lf 112161729380396) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040927463) (lf 1130538757541249062) (lf 16040927463) (lf 16040927463))) (node (node (lf 42334217707533) (lf 3244397) (lf 42334217707533) (lf 42334217707533)) (node (lf 91277957943850287122169870) (lf 900814488306286608) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898083468) (lf 7822338320538517733428) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1144045712696983726) (lf 81372987424776) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10182836931262867980292) (lf 89620667285532) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 134702322458773) (lf 7822320292945868685340) (lf 134702322458773) (lf 134702322458773)) (node (lf 8120885321) (lf 1144050653250650176) (lf 8120885321) (lf 8120885321)) (node (lf 9372063017957162926262) (lf 6493992582353198022670) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10551960982613777399830) (lf 95662746656814) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564851) (lf 11544100908) (lf 1564851) (lf 1564851)) (node (lf 8523603999) (lf 698136016963354636) (lf 8523603999) (lf 8523603999)) (node (lf 1729451534465302624) (lf 6494001601647080685604) (lf 1729451534465302624) (lf 1729451534465302624)))) (node (node (node (lf 11074117765) (lf 3391803) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 1117009268907638868) (lf 1400875) (lf 1400875)) (node (lf 7047094345) (lf 8264952088618760306734) (lf 7047094345) (lf 7047094345)) (node (lf 136904835899593) (lf 12349300792) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 918828892453707908) (lf 3383707) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 7010555477762724118670) (lf 524304) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12396644407632368042000) (lf 9372062981116543303732) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 139104933028083) (lf 9076626821371245559816) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 30238650327059) (lf 900827138461597726) (lf 30238650327059) (lf 30238650327059)) (node (lf 93696104730989123407855638) (lf 138548935098396) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1007699) (lf 9371900864724097204300) (lf 1007699) (lf 1007699)) (node (lf 991289) (lf 101164599672846) (lf 991289) (lf 991289))) (node (node (lf 1368227) (lf 963877534855512118) (lf 1368227) (lf 1368227)) (node (lf 4094074909) (lf 123156577386560) (lf 4094074909) (lf 4094074909)) (node (lf 876647) (lf 738675560569667598) (lf 876647) (lf 876647)) (node (lf 3178761) (lf 96768163708966) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208351879) (lf 3375437) (lf 11208351879) (lf 11208351879)) (node (lf 59926403915789) (lf 1144037461594194016) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302214667) (lf 1135002771931004974) (lf 5302214667) (lf 5302214667)) (node (lf 9224444023324234301610) (lf 1130537660042870852) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 86871016292486) (lf 4496818192) (lf 86871016292486) (lf 86871016292486)) (node (lf 11879694508) (lf 9371657643955939688476) (lf 11879694508) (lf 11879694508)) (node (lf 5704933397) (lf 123157516910646) (lf 5704933397) (lf 5704933397)) (node (lf 9298276040563618513076) (lf 6493920523659648335884) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14429905047) (lf 107214062026798) (lf 14429905047) (lf 14429905047)) (node (lf 9076653868811560468630) (lf 8264952079822667284510) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956932425629850) (lf 1144052852273938510) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2072827) (lf 8560036929110215540756) (lf 2072827) (lf 2072827))) (node (node (lf 6641602578041397330052) (lf 117653516083264) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8523358271) (lf 1144037461929738336) (lf 8523358271) (lf 8523358271)) (node (lf 1990851) (lf 792714906532446228) (lf 1990851) (lf 1990851)) (node (lf 3211543) (lf 9076626843361478115376) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1335429) (lf 3326245) (lf 135252279214136) (lf 1335429)) (node (lf 8486285992611741450374) (lf 1144024264971190339) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1614019) (lf 7822239236948668891180) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 1062939682415673380) (lf 15906676901) (lf 15906676901))) (node (node (lf 1006739467) (lf 3473755) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488486540) (lf 954849988058529808) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306155323589) (lf 136351119769646) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 1130537662727225452) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 139646432993296) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864341) (lf 9150395794262824747036) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804653068439) (lf 14227767360) (lf 135804653068439) (lf 135804653068439)) (node (lf 136905775308983) (lf 127552744914956) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10478164998020038606868) (lf 918841537910636588) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 516157) (lf 116558836432926) (lf 516157) (lf 516157)) (node (lf 14832738461) (lf 698136016694919176) (lf 14832738461) (lf 14832738461)) (node (lf 1148555359906676926) (lf 96767089967126) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 4630585349) (lf 3211569) (lf 4630585349) (lf 4630585349)) (node (lf 101716168319113) (lf 1335374) (lf 101716168319113) (lf 101716168319113)) (node (lf 8412670172896167502018) (lf 11543363628) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911015) (lf 882802294390292528) (lf 16040911015) (lf 16040911015))) (node (node (lf 95118293049483) (lf 3482023) (lf 95118293049483) (lf 95118293049483)) (node (lf 131403519221931) (lf 1144008871808172048) (lf 131403519221931) (lf 131403519221931)) (node (lf 12322920481182758551566) (lf 1008905279020580916) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16443662515) (lf 8707538817509052563464) (lf 16443662515) (lf 16443662515))) (node (node (lf 12147925139) (lf 10469531676) (lf 12147925139) (lf 12147925139)) (node (lf 9002839869819446395028) (lf 112160655638556) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8120967241) (lf 1135017065582280776) (lf 8120967241) (lf 8120967241)) (node (lf 8121147497) (lf 91268994875406) (lf 8121147497) (lf 8121147497))) (node (node (lf 12819095695) (lf 1135014320159031342) (lf 12819095695) (lf 12819095695)) (node (lf 1466539) (lf 900818892795478068) (lf 1466539) (lf 1466539)) (node (lf 17114587351) (lf 747682759690207244) (lf 17114587351) (lf 17114587351)) (node (lf 3219847) (lf 96768029491236) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221798021) (lf 3375425) (lf 13221798021) (lf 13221798021)) (node (lf 11745468587) (lf 1008923977362178134) (lf 11745468587) (lf 11745468587)) (node (lf 128107132035269) (lf 7896026214343152943150) (lf 128107132035269) (lf 128107132035269)) (node (lf 1117020816129425608) (lf 1130534360702631992) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 17043571204103) (lf 3277185) (lf 17043571204103) (lf 17043571204103)) (node (lf 8781505959783715618958) (lf 13690830864) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15034097868) (lf 1116992771199598646) (lf 15034097868) (lf 15034097868)) (node (lf 139104664576181) (lf 9076680864566774104072) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 47832447049751) (lf 954849988058832926) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802102669463) (lf 819747501761806366) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810635) (lf 136353133035596) (lf 1810635) (lf 1810635)) (node (lf 136905775456441) (lf 107761669537806) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 29140078338053) (lf 1116999922186387510) (lf 29140078338053) (lf 29140078338053)) (node (lf 8389107741) (lf 918844286421270600) (lf 8389107741) (lf 8389107741)) (node (lf 1892581) (lf 828740405016592398) (lf 1892581) (lf 1892581)) (node (lf 3293449) (lf 107763280150566) (lf 3293449) (lf 3293449)))) (node (node (node (lf 40133315338247) (lf 3359055) (lf 40133315338247) (lf 40133315338247)) (node (lf 90673421238059478307602444) (lf 16644595832) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1679437) (lf 9298059828740921819182) (lf 1679437) (lf 1679437)) (node (lf 13429788191944845590604) (lf 16846028880) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 783713206178758790) (lf 112155286855696) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3691421747) (lf 918826693429919772) (lf 3691421747) (lf 3691421747)) (node (lf 64327135043605) (lf 139650191573046) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298276040562678857908) (lf 82472767504396) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1237129) (lf 109964250382408) (lf 1237129) (lf 1237129)) (node (lf 66524816023607) (lf 100066161770526) (lf 66524816023607) (lf 66524816023607)) (node (lf 8389402717) (lf 138552693194836) (lf 8389402717) (lf 8389402717)) (node (lf 2072701) (lf 9002803822876323872788) (lf 2072701) (lf 2072701))) (node (node (lf 8412526040113556504708) (lf 1597504) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228243487) (lf 1135043456814514296) (lf 4228243487) (lf 4228243487)) (node (lf 1876069) (lf 16845537300) (lf 1876069) (lf 1876069)) (node (lf 3391773) (lf 9002893910262034235440) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335431) (lf 3309863) (lf 129755526299716) (lf 1335431)) (node (lf 101716168335525) (lf 112163272900684) (lf 101716168335525) (lf 101716168335525)) (node (lf 46734412161093) (lf 1008900880973955116) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003074085041038983332) (lf 882796796832153638) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11476787339) (lf 3162467) (lf 11476787339) (lf 11476787339)) (node (lf 26941189349415) (lf 95668786282512) (lf 26941189349415) (lf 26941189349415)) (node (lf 130306960629957) (lf 8264961099116549947444) (lf 130306960629957) (lf 130306960629957)) (node (lf 13503584176538450182190) (lf 76974940848136) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 12013723795) (lf 878296495806578716) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337364) (lf 100066027552796) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135254360342678) (lf 1117010363385823296) (lf 135254360342678) (lf 135254360342678)) (node (lf 140204310323415) (lf 6493920524759159963662) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 14832345237) (lf 954857689941966892) (lf 14832345237) (lf 14832345237)) (node (lf 1007679) (lf 138549069316126) (lf 1007679) (lf 1007679)) (node (lf 6510338127) (lf 1130494775062216712) (lf 6510338127) (lf 6510338127)) (node (lf 8523849793) (lf 107762206408726) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 2483200005) (lf 3424565) (lf 2483200005) (lf 2483200005)) (node (lf 128104984289417) (lf 138546787237955) (lf 128104984289417) (lf 128104984289417)) (node (lf 8412670172895966150788) (lf 9150593961442522431532) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13282196222757368004680) (lf 936845489918836784) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 112710479093893) (lf 3277175) (lf 112710479093893) (lf 112710479093893)) (node (lf 105015240155279) (lf 95662746484752) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535523156041) (lf 9150539922645040398388) (lf 44535523156041) (lf 44535523156041)) (node (lf 9224480056519836713138) (lf 96766150443016) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12147990677) (lf 92369916772382) (lf 12147990677) (lf 12147990677)) (node (lf 31339772796967) (lf 8265096193911231774748) (lf 31339772796967) (lf 31339772796967)) (node (lf 1549304248956272712) (lf 123158724870216) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 8121147449) (lf 7231916388498450808846) (lf 8121147449) (lf 8121147449))) (node (node (lf 1843359) (lf 98966985883700) (lf 1843359) (lf 1843359)) (node (lf 2056363) (lf 100066832941110) (lf 2056363) (lf 2056363)) (node (lf 794717) (lf 10403020812) (lf 794717) (lf 794717)) (node (lf 3293443) (lf 101166076067876) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617319431) (lf 3506497) (lf 2617319431) (lf 2617319431)) (node (lf 15772016811) (lf 14362894422) (lf 15772016811) (lf 15772016811)) (node (lf 127557309112516) (lf 9297978763947629002798) (lf 127557309112516) (lf 127557309112516)) (node (lf 1117020816129196200) (lf 13154345028) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 43433863553039) (lf 94568939094032) (lf 43433863553039) (lf 43433863553039)) (node (lf 26941189365777) (lf 14227767312) (lf 26941189365777) (lf 26941189365777)) (node (lf 14430150867) (lf 112162400469046) (lf 14430150867) (lf 14430150867)) (node (lf 139104933028021) (lf 130851011411976) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10671546515) (lf 10603749406) (lf 10671546515) (lf 10671546515)) (node (lf 105015642742935) (lf 8264916051025648255006) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827019) (lf 14227767374) (lf 1827019) (lf 1827019)) (node (lf 136905708437688) (lf 130851414065166) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 88255274414894044026257412) (lf 109964249595968) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12684992669) (lf 13691584588) (lf 12684992669) (lf 12684992669)) (node (lf 1876131) (lf 936833944174329870) (lf 1876131) (lf 1876131)) (node (lf 3162383) (lf 129753513033766) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9740205138888510980100) (lf 3244369) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 103915728511141) (lf 17046986878) (lf 103915728511141) (lf 103915728511141)) (node (lf 59928820162573) (lf 954858784151945262) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127639725) (lf 16846258284) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 26939175854089) (lf 116559171977232) (lf 26939175854089) (lf 26939175854089)) (node (lf 12282405043) (lf 1144006674798854172) (lf 12282405043) (lf 12282405043)) (node (lf 134705007206597) (lf 954875276826345536) (lf 134705007206597) (lf 134705007206597)) (node (lf 69826975260727) (lf 6789194529629104635916) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 12416360585) (lf 116559508168788) (lf 12416360585) (lf 12416360585)) (node (lf 1405189058732695604) (lf 1008893184392560670) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 6241820701) (lf 138552827412566) (lf 6241820701) (lf 6241820701)) (node (lf 1139548161054703804) (lf 127553281785876) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10847144907794593103878) (lf 138546787147840) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12819292319) (lf 8264925065921484406828) (lf 12819292319) (lf 12819292319)) (node (lf 7047258149) (lf 1130494776001740822) (lf 7047258149) (lf 7047258149)) (node (lf 3522845) (lf 130853695766576) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 155655) (lf 3490079) (lf 7674728341350577111096) (lf 155655)) (node (lf 100616656707719) (lf 963880282359513160) (lf 100616656707719) (lf 100616656707719)) (node (lf 1144019320927797406) (lf 7527082324569524437036) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 6778560549) (lf 1130538756467507222) (lf 6778560549) (lf 6778560549))) (node (node (lf 13490004103) (lf 3211609) (lf 13490004103) (lf 13490004103)) (node (lf 130304007577741) (lf 1144050653250650179) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082885) (lf 116559910174766) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127393965) (lf 16510050422) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 44533509398541) (lf 123158389325840) (lf 44533509398541) (lf 44533509398541)) (node (lf 8929043885775664726162) (lf 94568469331996) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098995421161226388) (lf 117653516173376) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905775538391) (lf 8560117989505461846028) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 221203) (lf 139649252352126) (lf 221203) (lf 221203)) (node (lf 136901614297257) (lf 109961766567966) (lf 136901614297257) (lf 136901614297257)) (node (lf 15101305037) (lf 139653010145376) (lf 15101305037) (lf 15101305037)) (node (lf 8523800687) (lf 7674584207470803320854) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 1335443) (lf 3506477) (lf 129756331606096) (lf 1335443)) (node (lf 128104984289447) (lf 1117004870861127756) (lf 128104984289447) (lf 128104984289447)) (node (lf 97926681115943859833552900) (lf 918828887218683948) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986864231) (lf 1130531060959739942) (lf 7986864231) (lf 7986864231))) (node (node (lf 24740957888523) (lf 3260777) (lf 24740957888523) (lf 24740957888523)) (node (lf 61026049777679) (lf 123156577386512) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707800064226900869260) (lf 12080119860) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131407344877742) (lf 78074452492296) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 29139004465171) (lf 900827138327379996) (lf 29139004465171) (lf 29139004465171)) (node (lf 101716973625493) (lf 1116978477548437532) (lf 101716973625493) (lf 101716973625493)) (node (lf 8120885333) (lf 16912449600) (lf 8120885333) (lf 8120885333)) (node (lf 9372063017957968363702) (lf 82472901722126) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1302559) (lf 95662008434734) (lf 1302559) (lf 1302559)) (node (lf 1548459) (lf 900814494748966956) (lf 1548459) (lf 1548459)) (node (lf 6376054815) (lf 1130531058946473992) (lf 6376054815) (lf 6376054815)) (node (lf 8389599297) (lf 130851950936086) (lf 8389599297) (lf 8389599297)))) (node (node (node (lf 11074084997) (lf 3211577) (lf 11074084997) (lf 11074084997)) (node (lf 8560118005452542083208) (lf 14228414548) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7047028805) (lf 9298276000423524368428) (lf 7047028805) (lf 7047028805)) (node (lf 1621361843598295112) (lf 1130538758212337712) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 918828891447050372) (lf 3416479) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015105872015) (lf 1116991671687872528) (lf 105015105872015) (lf 105015105872015)) (node (lf 53331750412305) (lf 138550545711156) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727329169461) (lf 101164197019656) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117110136348821) (lf 819744752982736926) (lf 117110136348821) (lf 117110136348821)) (node (lf 65424633159703) (lf 9150593952646429409308) (lf 65424633159703) (lf 65424633159703)) (node (lf 778323) (lf 1117004865827618892) (lf 778323) (lf 778323)) (node (lf 8121131065) (lf 9002803819577788989454) (lf 8121131065) (lf 8121131065))) (node (node (lf 352291) (lf 918834390481076278) (lf 352291) (lf 352291)) (node (lf 4362575901) (lf 1116992774421282870) (lf 4362575901) (lf 4362575901)) (node (lf 843877) (lf 1130533258238197772) (lf 843877) (lf 843877)) (node (lf 3514795) (lf 134151425392676) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134560903) (lf 3260741) (lf 10134560903) (lf 10134560903)) (node (lf 26941055082509) (lf 1117015865977405536) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044949476249731208) (lf 1008901980485582894) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906726059) (lf 1130533261996294212) (lf 15906726059) (lf 15906726059))) (node (node (lf 96217938911371) (lf 107214061027344) (lf 96217938911371) (lf 96217938911371)) (node (lf 1369121227842879504) (lf 17046683664) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 8929188018558074372242) (lf 116560447045686) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664461493) (lf 6789041407241773760524) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14429708439) (lf 94569275613228) (lf 14429708439) (lf 14429708439)) (node (lf 9076653869361651925142) (lf 8264925058224903012382) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728667) (lf 16643981390) (lf 1728667) (lf 1728667)) (node (lf 1040507) (lf 6493992585651732906004) (lf 1040507) (lf 1040507))) (node (node (lf 125906229469349) (lf 116559171977280) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362592311) (lf 15033761888) (lf 4362592311) (lf 4362592311)) (node (lf 1990891) (lf 698140415546802196) (lf 1990891) (lf 1990891)) (node (lf 3195157) (lf 7674674293757002055728) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1106053) (lf 3227941) (lf 127555697705016) (lf 1106053)) (node (lf 127005875364007) (lf 13423370312) (lf 127005875364007) (lf 127005875364007)) (node (lf 565315) (lf 9297969755648862617644) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 11007123492) (lf 15638241445) (lf 15638241445))) (node (node (lf 13490266249) (lf 3342681) (lf 13490266249) (lf 13490266249)) (node (lf 6936768500368374268044) (lf 10469212176) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 112713566560397) (lf 9150593962542034059310) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135037413930401964) (lf 1071984265065775208) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10035389090457605750796) (lf 1597456) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 29140480991253) (lf 95667980976156) (lf 29140480991253) (lf 29140480991253)) (node (lf 7986667543) (lf 139646433083456) (lf 7986667543) (lf 7986667543)) (node (lf 140204444672183) (lf 7674728317161321299980) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1269899) (lf 94568939257900) (lf 1269899) (lf 1269899)) (node (lf 16711622837) (lf 1008893184392675358) (lf 16711622837) (lf 16711622837)) (node (lf 16980353237) (lf 139654620758136) (lf 16980353237) (lf 16980353237)) (node (lf 1148555360443678942) (lf 8560036930209727168534) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 872488965) (lf 3506479) (lf 134155988795496) (lf 872488965)) (node (lf 101716705222821) (lf 116559171977294) (lf 101716705222821) (lf 101716705222821)) (node (lf 117111478853765) (lf 9150503889449974857772) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577798375) (lf 828759092217905179) (lf 16577798375) (lf 16577798375))) (node (node (lf 42334217805837) (lf 3309933) (lf 42334217805837) (lf 42334217805837)) (node (lf 91277957943850287122137102) (lf 918828887084204048) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 61028331806735) (lf 8265060178308352278580) (lf 61028331806735) (lf 61028331806735)) (node (lf 7986913395) (lf 8559955857719852957704) (lf 7986913395) (lf 7986913395))) (node (node (lf 10182981046450943836164) (lf 85767142006812) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 6936804533563976614036) (lf 109961632350236) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510256201) (lf 1144052852273938496) (lf 6510256201) (lf 6510256201)) (node (lf 9372058511608756486326) (lf 90169483231246) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10551960982613777399822) (lf 954858789453594670) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564843) (lf 810743601713020974) (lf 1564843) (lf 1564843)) (node (lf 15101321431) (lf 698139315498287116) (lf 15101321431) (lf 15101321431)) (node (lf 1729451534196670528) (lf 7231871364596804927524) (lf 1729451534196670528) (lf 1729451534196670528)))) (node (node (node (lf 13221601413) (lf 3473723) (lf 13221601413) (lf 13221601413)) (node (lf 3154485291) (lf 1135023662652096579) (lf 3154485291) (lf 3154485291)) (node (lf 5436416009) (lf 98967723868206) (lf 5436416009) (lf 5436416009)) (node (lf 136904835899561) (lf 16845832248) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1171471) (lf 3506559) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715651750) (lf 954873077803057168) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709085556937) (lf 100060793143350) (lf 123709085556937) (lf 123709085556937)) (node (lf 136905641320661) (lf 107761266884616) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 47830836371475) (lf 918841536971112478) (lf 47830836371475) (lf 47830836371475)) (node (lf 93696104730988573316399126) (lf 139648446742556) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584825608356753915930) (lf 117661435084876) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8121032761) (lf 7674674275065304383502) (lf 8121032761) (lf 8121032761))) (node (node (lf 1400995) (lf 1008906383028650038) (lf 1400995) (lf 1400995)) (node (lf 8389107765) (lf 1376320) (lf 8389107765) (lf 8389107765)) (node (lf 843843) (lf 747682759824424974) (lf 843843) (lf 843843)) (node (lf 3211529) (lf 7674638259462424887334) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208417415) (lf 3391821) (lf 11208417415) (lf 11208417415)) (node (lf 90671650296583557193433100) (lf 1144037463741677664) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15772262603) (lf 1144009971319963694) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 1107993270875504708) (lf 1941613) (lf 1941613))) (node (node (lf 95667109314694) (lf 13086752784) (lf 95667109314694) (lf 95667109314694)) (node (lf 11879694504) (lf 774711505353801756) (lf 11879694504) (lf 11879694504)) (node (lf 7852433477) (lf 9150593966940080570422) (lf 7852433477) (lf 7852433477)) (node (lf 9298276040563618382004) (lf 6789068428839538032652) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 118209782210711) (lf 98967322124340) (lf 118209782210711) (lf 118209782210711)) (node (lf 1515577) (lf 98966650126366) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 117661971955796) (lf 1810525) (lf 1810525)) (node (lf 2089211) (lf 6789194534027151147028) (lf 2089211) (lf 2089211))) (node (node (lf 8412526040113757855906) (lf 123156241842240) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4228309039) (lf 16644374648) (lf 4228309039) (lf 4228309039)) (node (lf 1990819) (lf 828747553519894548) (lf 1990819) (lf 1990819)) (node (lf 3277079) (lf 107763951239216) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1597573) (lf 3162407) (lf 9076734934150581715000) (lf 1597573)) (node (lf 8486322021408760414342) (lf 1144024269602144328) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1663171) (lf 100067101294636) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 1098968479434702884) (lf 16443547845) (lf 16443547845))) (node (node (lf 9597722763) (lf 3539291) (lf 9597722763) (lf 9597722763)) (node (lf 8707709974640019669132) (lf 10603446288) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724033677) (lf 138550143057966) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438324271) (lf 1130538762373087342) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 82814444134824463330082835) (lf 734173611149213724) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 64324987297813) (lf 7527091322972686172188) (lf 64324987297813) (lf 64324987297813)) (node (lf 135254830145746) (lf 1117009263874179136) (lf 135254830145746) (lf 135254830145746)) (node (lf 140204310421719) (lf 129751768203276) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10478164998020038606860) (lf 94568939372588) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 499763) (lf 117658348077086) (lf 499763) (lf 499763)) (node (lf 16980353181) (lf 698139315229851656) (lf 16980353181) (lf 16980353181)) (node (lf 9408965512754617893054) (lf 7674638250666331865110) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1409392645) (lf 3244337) (lf 1409392645) (lf 1409392645)) (node (lf 128105521160357) (lf 639043) (lf 128105521160357) (lf 128105521160357)) (node (lf 7822338331541218279556) (lf 116559775957036) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577781927) (lf 1130511270421233712) (lf 16577781927) (lf 16577781927))) (node (node (lf 112710479093899) (lf 3277173) (lf 112710479093899) (lf 112710479093899)) (node (lf 105015240155303) (lf 819750793317302288) (lf 105015240155303) (lf 105015240155303)) (node (lf 100949364644900102929465358) (lf 12080234548) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880275) (lf 90169080578056) (lf 16577880275) (lf 16577880275))) (node (node (lf 14295408787) (lf 13087506460) (lf 14295408787) (lf 14295408787)) (node (lf 9002857884217955877012) (lf 9150503880653881835548) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1549291054145634376) (lf 1144024264971239496) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 991351) (lf 7674593210272011567118) (lf 991351) (lf 991351))) (node (node (lf 8191210140077751713934) (lf 98966985769012) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1466523) (lf 954862088324022324) (lf 1466523) (lf 1466523)) (node (lf 14967038111) (lf 792718755963994124) (lf 14967038111) (lf 14967038111)) (node (lf 3252619) (lf 8781442902787499622436) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1105927) (lf 3408193) (lf 1105927) (lf 1105927)) (node (lf 11611234443) (lf 14362001443) (lf 11611234443) (lf 11611234443)) (node (lf 114912455598217) (lf 8264961095818015064110) (lf 114912455598217) (lf 114912455598217)) (node (lf 1117020816129425576) (lf 1130537659237564472) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 25839664226311) (lf 85766403489808) (lf 25839664226311) (lf 25839664226311)) (node (lf 8781505959233624260750) (lf 1117004865827602448) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15034097864) (lf 1144014369366474806) (lf 15034097864) (lf 15034097864)) (node (lf 134706483601589) (lf 114358336749576) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10256777044239291965458) (lf 963859941058854942) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 100617327796375) (lf 92369580458014) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056413) (lf 138552156323916) (lf 2056413) (lf 2056413)) (node (lf 136905641238713) (lf 114358739402766) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 55528894341157) (lf 1144014371850010678) (lf 55528894341157) (lf 55528894341157)) (node (lf 12685058221) (lf 954873083440300104) (lf 12685058221) (lf 12685058221)) (node (lf 1925349) (lf 882790748645785614) (lf 1925349) (lf 1925349)) (node (lf 3326217) (lf 9002893904764476096550) (lf 3326217) (lf 3326217)))) (node (node (node (lf 40133315338245) (lf 3408207) (lf 40133315338245) (lf 40133315338245)) (node (lf 97318390292645) (lf 16912769148) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928551710733) (lf 9371846805035894243374) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429788191944845590572) (lf 15570526312) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9346855575561) (lf 112163272884240) (lf 9346855575561) (lf 9346855575561)) (node (lf 3557187603) (lf 954855490448949276) (lf 3557187603) (lf 3557187603)) (node (lf 102762974726246480931749908) (lf 9298276005921082507318) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023543) (lf 9002686724887965515788) (lf 2023543) (lf 2023543))) (node (node (lf 1515671) (lf 112163273637964) (lf 1515671) (lf 1515671)) (node (lf 66524816023605) (lf 9371765731446508404766) (lf 66524816023605) (lf 66524816023605)) (node (lf 6510321693) (lf 139652204838996) (lf 6510321693) (lf 6510321693)) (node (lf 8389566573) (lf 101165002326036) (lf 8389566573) (lf 8389566573))) (node (node (lf 1368103) (lf 136350381572160) (lf 1368103) (lf 1368103)) (node (lf 8523341871) (lf 1144050656069271672) (lf 8523341871) (lf 8523341871)) (node (lf 7315726437) (lf 1044920335634071572) (lf 7315726437) (lf 7315726437)) (node (lf 3440925) (lf 114361021104176) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1597575) (lf 3326247) (lf 130855037943876) (lf 1597575)) (node (lf 92919941079177) (lf 954875276826345539) (lf 92919941079177) (lf 92919941079177)) (node (lf 46734412128261) (lf 11543248940) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892455) (lf 11141341222) (lf 1892455) (lf 1892455))) (node (node (lf 13624270987) (lf 3195235) (lf 13624270987) (lf 13624270987)) (node (lf 26941189316623) (lf 100066832859152) (lf 26941189316623) (lf 26941189316623)) (node (lf 121509793800333) (lf 100067638165556) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203773485231) (lf 7674476113383164837896) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14161207443) (lf 878297595318222876) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025196665124454420) (lf 954848888547180572) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135254830145686) (lf 15033172032) (lf 135254830145686) (lf 135254830145686)) (node (lf 140204310323383) (lf 6789068429939049660430) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 12684861581) (lf 11544059948) (lf 12684861581) (lf 12684861581)) (node (lf 417835) (lf 139648580960286) (lf 417835) (lf 417835)) (node (lf 8523620447) (lf 882790748243132424) (lf 8523620447) (lf 8523620447)) (node (lf 8523817057) (lf 9002893895968383074326) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 4630683653) (lf 3359031) (lf 4630683653) (lf 4630683653)) (node (lf 128105521160329) (lf 139648916504654) (lf 128105521160329) (lf 128105521160329)) (node (lf 1646665) (lf 9371954890327439704108) (lf 1646665) (lf 1646665)) (node (lf 1621361843598311524) (lf 1044931880975925296) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 112711552835717) (lf 3449251) (lf 112711552835717) (lf 112711552835717)) (node (lf 131403519221903) (lf 11677319184) (lf 131403519221903) (lf 131403519221903)) (node (lf 53331750412365) (lf 117659824472116) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007157) (lf 7674638242969750470664) (lf 2007157) (lf 2007157))) (node (node (lf 14295474325) (lf 107213659291678) (lf 14295474325) (lf 14295474325)) (node (lf 31339772698647) (lf 116558702215196) (lf 31339772698647) (lf 31339772698647)) (node (lf 1549304248956256328) (lf 136352864600136) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 991349) (lf 96766553096206) (lf 991349) (lf 991349))) (node (node (lf 1843357) (lf 1008905283517022260) (lf 1843357) (lf 1843357)) (node (lf 9224227824150015983770) (lf 900819992307105846) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 794705) (lf 16845471756) (lf 794705) (lf 794705)) (node (lf 3326211) (lf 107763145932836) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1543626759) (lf 3547567) (lf 1543626759) (lf 1543626759)) (node (lf 8633859947400709554314) (lf 1117010363385823299) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114362699776136) (lf 9371765740242601426990) (lf 114362699776136) (lf 114362699776136)) (node (lf 1117020815994978472) (lf 16845930564) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 25840603750411) (lf 94562496643088) (lf 25840603750411) (lf 25840603750411)) (node (lf 35737416622097) (lf 14362001424) (lf 35737416622097) (lf 35737416622097)) (node (lf 16309199059) (lf 954863182198456374) (lf 16309199059) (lf 16309199059)) (node (lf 136905641205973) (lf 134149546344456) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12282159251) (lf 13087522846) (lf 12282159251) (lf 12282159251)) (node (lf 135802505322663) (lf 94568603549726) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056415) (lf 1008923970718318670) (lf 2056415) (lf 2056415)) (node (lf 1121531563521933496) (lf 134149948997646) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 99517413531813) (lf 112161125400640) (lf 99517413531813) (lf 99517413531813)) (node (lf 16980091053) (lf 1144026466813460556) (lf 16980091053) (lf 16980091053)) (node (lf 1925351) (lf 1044920335231418382) (lf 1925351) (lf 1925351)) (node (lf 3375377) (lf 130853024677926) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1188989884648439812) (lf 3375445) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 97318390243469) (lf 17046683715) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551661581) (lf 1008901980485697582) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307900154029) (lf 15973179502) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 44531361898505) (lf 116553870237712) (lf 44531361898505) (lf 44531361898505)) (node (lf 12148170899) (lf 6715389547731715719196) (lf 12148170899) (lf 12148170899)) (node (lf 134704470204565) (lf 963882476215304256) (lf 134704470204565) (lf 134704470204565)) (node (lf 69826975031351) (lf 96766418878476) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1515657) (lf 123156577935456) (lf 1515657) (lf 1515657)) (node (lf 101717107974313) (lf 10603724830) (lf 101717107974313) (lf 101717107974313)) (node (lf 8389369933) (lf 139652339056726) (lf 8389369933) (lf 8389369933)) (node (lf 1139548161054572732) (lf 134150351650836) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10847144912192639614982) (lf 139648916504640) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 17114325175) (lf 95669054717996) (lf 17114325175) (lf 17114325175)) (node (lf 7315693637) (lf 1130500273559961622) (lf 7315693637) (lf 7315693637)) (node (lf 3359007) (lf 134152230699056) (lf 3359007) (lf 3359007)))))))
set_option maxRecDepth 524288 in
private def p32418 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5dc7f28e3b1c723fe43a78de30926170428a90010d3a3fec6f2c49509a9124e249856c9bc7105428984dd20021a747fd88b18c26125421e44938b86124c26a44d18b86124c268453b800e000429d47e791861f9a44ecde51bc615b2434c64303b6205679888a48dfb186c02a84388d3b189c00580090bee198432188a30f62227445885d30dfa1a723dbc89910d102ce059833b020601d402d805d00ae1edc7ca8f8b039a086410886370c6a18c410d82231f563e9c7d18f85102a3e6a3dbc17302ee3ca43db412f89e2001c000812e8a7704c483e853a9edb221c798c8c31019205639d88148f6f01d402e805900ae3cd47908f4d039a086427886350c623d743db8f589e5306cc0784b418d621caa40ac6210bf6002400090770c8602b445581d90f831f0440a488380ea016402b81cd05760ae47ae8f211e9a13c43db8f590c62089c10b40a1831e02823f4c4f10f6d0ac615b82b1077d1ede00580010bf618843a787e8816702cc44187b7037a1352441c103020a017402c8ff71eae0ae47ec47e98c8641d4212412f8a76420444388c301561f9c09747b78f6e1fa402c805d00b6220a596c0ab015a2c1a441cf2705723e2a3f4c7b7016605cc0bb84d50b7606fc2e185c109a6106c19d805d00b201cc02b84630fd23cc479a47e980ea017402b82bd20e60afc15c80ed013e3f7c7b58e211fa60084278856d0f2a1d340b888830a2613740558fe30f0e2d023dbc0b30676040c03a805b00b2015c85f87e909a23e542dd81bf0b8617040b981771e7e38ec7b887b701da027c2b684f10156008459684dd02e11fa6081805b0fd23e52445c8a71166222a3f4c33b020601d40b981771e5216ec3db80ab015a1fa204fc09f01d93ca605984d48fb70c5465e40b38676040c082805b00ba016405987db1eda3ca40d98f569e533ca415c8f8c9edb429c7cb47db837a135c20d805b00ba01cc02b87db1ee63db47c54f738836017402c807300ae06cc79a8f6d9ee642ea3edc10300b6016485440b388ea106c081810500ea028c02d805900ae02cc13080a90fb616ec0df85871eda12942b1847101da3ca40b981771e46140c7a784f1163e0dd44414f6d899e2cba3edc41b067601d402c8057038216543ed8f6d09ae016c02e82f11f0e3e2c23a841b00ea0174039817302ee3dac2318fd32112430a7c3c41b00e63dce11384628fb711d402d8f7309ae016c7ca841b00ba01cc02b817302ee1f6c85d8fcc8fb711d420d805d00e643047e640b38206041405187db01653cc611390ba8fb7161c20d807500b2015c3ed8f6d099e30941758bd88fb7016c7ca85bb08ea05cc0bb87b79fca3dc43a684f1110502ce23a841b0676040c08280750146016c02e807300ae002c0028001038206240c88595016642843ed87b710ca108c2fd86071e620f740d281731f1e0bac86284ad05023e1a862c4d71f1642ee0e690ba9f1f016c7ca4f318382064423a805b00ba01647988f730fd2135a7b6c4a508e203b47ab4f319eda0bc40b98f3121863e3a7b6c2f11e623db4861c2331f613db62788f6c9e630ae410d82271e6143067f284631ee208847da90898622422285fd0731ba142f60f0802aa177085c3188462a17300840b850b7896642563e288048fd3106c02d805d00e6015c004800700023e547e68173039a3dc4231863109e2085c09782210fd23ed43dd8607102207627b9c00b000e00047cb81731ee613c40979095084142d63b78794a167198c35150b183120f7414781a503c601542ca8591087942be3b782190c6a18dc3cb50ad8c6e085a855c1cd043142a67ca90a783663cfa852c137028600aa851c25505a542860058005000202cc84c8420a13f1634281509d90c6230c423509b8b0e133c252509990ca425e45d87daa0ef188483b4875919a21d284ac867212722cc3f448ad917622b2848c6b10dd5423e2c384a4a0fb41f43f348d39176234a846c58907b6422e3b687809107002c000853f20fe108243cc8c310c51f163e288789047231c41147cb8f9621d425c47c38f86220a844c00b00120004303842303b6421e4348899102542162c984aaa107194c233508180160004210853b20ff218c83ec8c3110d41ee41e88bf0fed41e632987608f231dbc3c85077801600042fd84230c8641d643188c3114941ce0c5818f01d941c612a82cea0df18bc32a465f84aa1a140f182908cbb19742ea865ea0db17842f386a2a0d717542eb86a2a0d30ed416b5067839e07441df506584aa0a52831cad305c23092830c4710ad9417e3b683df0d0e1e0a82ec06501220044076505b80d603b282cc3e72089415e3e287e3021d415642b87f5918e1fd2829c3d704aa0bac0ef905109360a42828c1df209f0f5c147504d90ae20ee463883a91e7105c20c856c91e323cc478802aa0970bf48244b3187920f1c598504984aa0f5c1df50478306160c0ca4c5187d20f9c628504585ea0d32821c617087520c640586ab9182205a354c6a90bbe1aaa078c0f1003203ca3e4c7c9106141063d8889d0ba520b645a882c90532334414503f89ba1412462c8c7118940f642a87ff919a1ffa403c89b100d232e46688caa0770f5c14847c78f8e1fea81cc1830152065c81bc10f206b1fd446387e095af17a42f385d709f2139c009843c95672b5c61780ab15652b5e05480af15ad) (ReplayFast.packedGroup 6 0x86c7c285fd0002002435386631f4a09b40ec880d0f6a229403a8646813b002c02d805700ba3e2c0818f9500b23c9c15c84931f46027410882230e963e6a108c4931f46073410a86370e6a3eaa04ec00b00b6015c02e8f8b02063e5402c8f270572124c7d186210d2a073404e8215042218dc7d5878701e62fdc097c3890ec103ce1ff8790813b002c02d805700ba3e2c0818f9500b23c9c15c84931f4601d4004800104360ac47c2400b8206041402e805900ae002c7ab8ff71fb206cc28a400b8206017402c809d1f9a3cd40058fdf057e3ca2005c05d013a04bc005874d1fa60d5439b8fe28017017402c809d1e6a06cc02b800b01e502ce27c84fd0ad9002e02e809d001605dc7e9400b8206017404e8fcd025e02cc03a800a84fb16ec0e0400b80ba016479a81b300ae03b4011801107f601747108e1f02e63dac13e8fdb00163ec4119860f0f61002e012801100ba002c18882c71fa909f6011801100ba1fa44348fd51f62186c6f1805d00b23cd415983fb1c42387c18482fd11620efc279832b1fc104be02e809d02ee3f4c13e874d025d09f602b805900ba027479a81b301e504be1b7805d00b2027479a81b302063f34059807500ae03b404f80110042008c0b981711ed614340978fd5178a143402e8e211c3e134415e409d8206016402b81cd013a3cfc13e8f5d057618d42498219042a3d641a883611e9a3d84311873b056d09f613e8059013a0d5c1a8836106bb3d3439e8f6086af09f40818059013a3cfc0e6805900ae05cc0bb8f211e9a1cf47c390ad1ec109f60818059013a3cfc0e6805704fa124c7ac8621056e085410885d506a20d741ab8f4d00b2376c6ec807502e63c843f48afd10d23d541df8f2f1f1a09dc0f842b780b2015c0818f3f09263d6403a80090002086c79782b18bfa190c45287b5101a076413082ec84fb016404e8ddb1bb2040c79f81cd01660adc441835106ae08047a682b100b2376c6ec807502e63c8457e8f5905e2412c13e8f2f00160c444248f5495fb01d402c87e910d23d547978f8d0c362cda441c10300b2027479f80b3039a01d402c805702e605dc79088831e9a3e1c7aa8bbf178e085c22a87bb8c6e1d8204ec0570366145404e4493839a18c41138214813b124c08181771fca0274398874f0e7a1d1c7fc90011ffe18c41b08b40813b040c24980b300ea0272163c8b108aa1834274843a83db1884322409d82ee3f940b98f711c7638e402b81b3013a073479480ed05920b1c00880211ffa05c41b08357040240041df87bb1ff207b43c881c10f0e2f6c57e84cf01562f7a0f6c3d907ba07b47da800b06223fbc424c45517691eee71d8e390fd221a47f78fb50c361ec60f8904b03e5124e02b81b30a2a124c08181770e9a3f92249c0570366124c28ac2b901e5027604e82c101d5124e28680b3020601d4051817302ee05b47b8812f1fde3ca416382c1059238ec71c81b300ae03b404f80110926134622a84d10b82135a249cffd1fca3dc471d8e39039a015c7fc88691f6a186c2498bc7042e07c40f9863720920c8c3af44938c363ff47fc8621082a3f9471d8e390a1a07341028c050926170428a90010f620de418481c1216207d23d8c84510921ec43dd88b9114e1c0c2e48642980b105427184dd0be6301421e4f73804203b26f2c305077d378e0f982eb03e90cae30b805504fa0cac0fa4b3784fa07c2423cf31108d22c600380011bc60de2005c607001600042788311084a42741bc479795662cdc0568b088daf1dbc3cb453b91662122059c33b0206041403a805b00ba016402b8009000202cc29d8fa11e4e3e747ca8f8b0572073410c82110baa177c30f86370c62086c1118fab1f463e147cd85fd0e76190c45287b5101a0764130826d1ee63e9229dc33b0206041403a805d00b2015c29d8f571fee3f6415c81cd0432084431a86310436088c0b99029204a3f0480688691ef514ee02e80590dae3cd4794810300ba1b5c7e680b30a763f5234ec41503960154015453b80ba016479a82bf1fbe0a6c0d9833b00ea015c076817700423f4c0b8853b0b8214547f1873d1bca3f7434e8fdb08aa135a29dc33b00ae017402c8f35036603b4010817102ee3f4c008809f057e3f7c14d84151c42387c03a84d11fb61d3c249851309ba3f8c34e88b11fb90af602e80591e6a0acc15e82eb0a75134620a84550c1a134421d8f8f89ba15b229dc05d1fa6388470f807500e63f6c123874f0c3607d4184853b09e63f84191832b077d1b5e059833b020601d402c8057001200040e686d7043208442ea85df0c3e18dc3188f291eaa3cfc7b08f590436088c7978f4d0bfa1cec32188a50f6a20340ec826104da3d6c7b9c4950d191b5e059810300b21b5c7aa8f3f0536016415d8f731eb93e3603a805900aa014c79788691e413dce0e6833b00ea016402b817302ee3c847a68f87042e17542ef86370c623d847ac873d0d3a3d6c24a868d05023dca7c3c07500b2089c10d8f591ee73cbc434c31110d11b5e15c82c905820a6c36b4de382621f9c4234c05892a19b2434c009000218843a785fd10d11b5e08181771fca05cc7b880b31fde10547fe8e3b0366073419d80750146015c076809f002200840b88de308aa183431884d1087210ec10b849509ba14141108ffb0cda3ed414985f3062209b436b8c049bc7)) (q (ReplayFast.packedGroup 6 0x20fe466883e912722cc46a4891916622f243ec8bb10f91f6646187d88ba722842e9454f912e153a428c8950a9d213e448854e909b224c2a743a190a20e823f2c84f07411ee642683a0822f1f9408b400d8f7200323dec7bd00191efe3df800ca17f072c85f4fe38ee23f8a0ecc60103b11e562d887948f67062c3d942b1882e0ac21a8c76d06a114562d58514857b105415e4075882a01d2091c18d02451af63b886bc84bf073c12f478f8ede1e3a3c9c76f0f2508560e68214842707341094473882e11ca0d2c189034907d60e581f483e7072c0f941ef839607ba0f8c1cb03e110de20a8436887b105421e466d8ee619b23bfc76d0efd1df63b6877c8ef71db43bd430783a20c1a273c41909cd06de0c581b68f071db43c14439882a10e221ac41508691fc603787f08e6b0ffc39a40cd8ede033237ec4150df9417e2c9905ea297125c21c5149876a0ebc1b2514789ba145a856c15d00550a66112809083ff18940e290ad03fd0a4e14983a70531431e28f907f0a7d1fbe03181c5220a1fbc86350d1888e43428a2c03f21a143f601080c2a097198c344489b8c2643f23fdc3fb20950d4e3fd83a111362142114c06904520d4a40fc853103d450e23884a89bc707141508de2a283105435890d30d3e1cba89fc73b010642b660286428fe307341b090ac82b31fc40ac4353839a0d4a868c40f0bf6434289ec03500fd44ee0d381c0a0ab4154206411f910615b408f84e6a273046c2b64425881e109289bc1c503fd441e0e28625220d44d61ed83bea26718cc877513181ee01f210cc06f039a0d8410c512f806201fa86bc1c521ad44b631290e4a25717ec310864086a718dc1a951298eee3632853d0a70fad449e2fb8640a24b03f403c4ca980c632a2891c62d0cb1230611e8658908b0d0442280828fbb23043ee512184d617fc23f8678a23f205c173484b919a212c1d0511d822a446e278803f026144663bb8c30a22f0ad41df50e5838a439288ac6b10e49444e3048080a223179c353450b8e2a0da2283c5070aa6142a3f8c7f110a6223a887c7150a3910ee20a843aa21b175c35348338086024240bc833102d442e1d382cc8fd723043f550b9a17203aa381c50f0e0544262e585c7220f0cfc0ff50fd882a013c87e4083838a020a431c86309e2230c443853e8cf3198433c4d818e6e3602882c11502b1440e2f185e50055440602e807ea1ff1f3c03f50fd894210e2247c49f091e15b287dc19b0096031287cc66321ef1a8c87ac7050be543ce35a83be9f4f0d641af83be913f230c44f85d2842f073410b48b9918222e203dcf2f00f518ae0e2805d010718ac7d340818cc61a32000c0810002020a1a9c353042d43c62078035084943be33186a6a1db18b435350eb8fea2002874c25d077d3cbe7978862a1cf068c0a450e5853e07f2871c29b01e943860298180a1bf194c55450dd8e92190a3eac7d5103d22ae3eb88531156190286dc55d0945436625080c6a1af0a840fe451f881e180c27784248a3b14742ad851ea1ab137428d50d38d62185c2f950d189e21092821c4152085000e02d8159000601fa867c04b033641f2865c34721951f5642988ab0c7d0dae44c87d486d30da41d6836aa19b182c3ab865a90d3070c43450cb838a431a864c7930d59431e312806303fd431635887530e5532a60e28115067e07fc0ac87ef90360ce645987ee866b0ce41d28334981f04fc2c8850498071154306865497f32fe465483d318052fe61e483c3078a303a5f5cbeb0f521e8c5fc4beb97d61e745f646f58aae15441ff87928ddf1c3c07946938dea1764377468f8d26175c347479587560e8c3ca50c3899e161c2564825916a2092860c24f055942fe30d81f4a177025c0614139882a186c0fa8139028e00ac05b843ca1630fec1b150a98bde00aa853c853115507660e1803904da0762850c09701d5427604b80c68e5b1ac437847298e5217843965089839a086631b8218a10303bc12b8097052d210e45f8842a0fb025c0625077831e06240624fe389be1af27efc09701d93eae0e7825700553e9e1a081fe9f4300742f948b7902222cc45b4f9787520eec1474f8d839a18d42f94f878d561f327bdc3a90ad93dce03e880d901a3cbe46187ce906f22ec41b4de38c8207f4602c6ab114520ce460883297bf006c7b94881917e22025edc62d0cad2efe56f84c71ac107760e1908703b9108e2078422976b0d045df4b418386076259bc2cd0d4d220e3b8888295fb103c2fd8443084522c63538255077d220e359856c90d30c442fe803d03b521262fd84470c8521161bc8817118221123f4c6e90efd1ed6235857309051ece0b385b7036d03362dc84050f290326064801101991ec6265810e8f03163421484a48e6b1dbc2da87210f2514560c283f501c606ba27ec76f0e0a1e4a268c6e50da617ca1abc76d0b1e1b6c3c143559a3e361c3ce8d8486a3164c3c0432b8eda1dfc3c086b10c2217ca163c1cb008e1864194823503e50af60298436856f1f3c159c00d0f6a1eca158c66908e5088e289856c84231dbc38287930ab61af204ec4030dad01d63068434801717f40ec40098206016c02e805900ae002c7938f951f160ae40e684931f4602747d38635042a088c7cd874b0016016c02b805d1f16040c7ca80591e4e0ae42498fa3039a02747d38635042a) (ReplayFast.packedGroup 6 0x62c4cd8995128649e60718dd708fe36b293bc18f031a105401585eb0bca0ec483992590d4d49d61dd83b10d4e41cc1665273831a063c0e6802b1cf615642b58415095649c60c48dbd04d6265448e926f815623824c5c18d031e262c4c4802aa4db09a46d9526b831e063434e8dbb005a011c6c9844b0c8249a6454836b24cf063c0c5912501da36b23f4c58f07b61fa2932c0af032d498e1c58180a4c3106428c5255897e15cc057819723d6495292fc6130c22140242cc84310b149763b9925b8cd215b292cc1cf039a0b3292bc4dd0a050cb61969244a4ab15cc24252538daa1b9c2f952518bc21754378524f8aee49321ccc617229610ec05e81a484eb158c2ae851a84e309d41cc8270a49b0f440548196a497164436d924987c21dfa158c2b10ad948762cb921ca48f04f419a523f878a0b6c91f52458c3207d2921c385040e0902920c40305ab1c342da879285a30b541d782d0a47f093c139523d84020da2917c721245d48ee09f85029f4f3e9c12352398b6248de20190b4a46b1a6c156523390e22012918c6c7063948be0b68366a45b028c137522b8c2a07c23e4c2ad0f9212da131c263063148a635c91d4a44f038c0d85225a4420ab2911c70f0f254886403882ea43f0804167521d87c2422a242c46b0909486e36e877ea433184404052098b120f7c2d883ff21161e4c85a867d2411485e36d9210a42b184c21d52138ac612a2908c3df0b121dfa907c1450a0906c61f885a702aa1bec0d8920d869a482e4218802a41318cc195520789c2048a902c13d0665480e0ef8330a403137428c51ff80da00aa8fed095096d41b6319906ca3f716ac0aa90b7036147e61da8290a3ef137428051f581460a4a8f9c2f5109547c68f58482a3df0f2c2bc80af033304ac0cc51eda0d6448a3e4c7c910f547ae43887f8a3d3080416651e78f8a12ca8f2c60f03dd1ec605680d905ba06bc3d88eb98fc62012759d1e51d72018c75951e580b601747c551e38c0e466a8f0c60f23bf011c0f851dda34e0c4c423512580b24492406d199101a00028edc109000144d637886eb05fa44d28ecd19b02063dca8ebd1b30c89475608c8306a2fb01b48be50b9836601ac85c51bba37601fa8e9c4050b721e4a8e8c5b10f25473e316860f0cb14346018912f1e5e4342466c06d11992126312874f109144462f09110a373186c8dc44cd8b7e13328d6c0512359473611081f2a3971ad418350e78096439a8e4c0510c320cb40f951c7809e10da8e2c7490c8917f62fe919aa387186c02a843c8563026c15851c186d622a432251bf906e0b9a455c5fd1155046e08d84e6a37b179c2eb86f0a1bb17f431090dd233544c60178059226146ee0048000a373015421d48ab915601f283ad075084546de243856ca34346840ed51b5854e416209cc139018546ce454836b000146c630684551165452e029914a9167013c45951af90e2214286bc62921ad46b611b860f23570c9c0f948998c5222628d3c313234d46a63038422a33b18a401780f72339469e30281daa213181c88451a5828a0cca8d1c46f0cd9211e4238378a34345fc098519f836601ac7ef519d854e01f47c381fca33700e41338b40a33300fc18881daa32f018c19f9136a32b18640f951938aa2146a8c8c3d720c9463e0b08122a31b183c0f8437d862221a4423837ca317085c10a81f30ff607c28c4c61b03e5461e1d78294a30b186c0f8518384fe07c286ecf31114a43728c0c47509a545fe8498810980b189460244ad80ba44ba253c4a70aaa12b28bec2c922f718d485548cd85922332869d0d31bc545e636685f28133199c04c47e5904a1f928bbc637042945d612e85f2a2e71b8c370843ca2e313fc21e516f85462af28b6c5df0d11097e33580998132097a323c6471f0942662ff8095007609ac0589099084545ae31686090cad45a630591678c5e1d4432b51658b0e17128b1c3ff077d41b6836872ea2c316243bd510780c6441a8afc84f0fe5218e4318852a2bb16142814c05980a42ba8adc587094545662fc87450c85378e01d8de28cb718bc3aa865a8a3f00fc28f51578e9e19128aac22d00d202428a9c55b0b89454631787512229453e1818122a29b171c2114fc989e22b3a323c50f1f9113b627688090a9d191632385c70c89452e27f9042a28b16e40db51418b62171289fc471014144b67078e110ad9442623d8422a1cb182432c50d3a0ea40e2602cc05207142be030912ca0b318940fe50398bf619026f1c47b15f923563b186b10ec1233631a8214801b424c006411f91e6047a463c633228104e60e5813891870f4481c48bf8c4a378a45ec6250c8922ee312913e908b017442248b5839a42ba459c4152295228631688c091330174872489780c6442244ac41521a5002e0e1800a8fd31db43f447b5897e1ed20cac183032906a60c281a8835f06140d747798eca1de20edc1c303b5065e0c181968333060c0cc41938306064a210c40f0841109e207842690bf0dc482c41b1830a06c20d6c185035906ae0c281aa83f707140fd41fd838a07f23c4c7670f11197e175865e90a7111c8a2480990be20223fec85f0ff91efe42987be8faf214c3eb47bd91321ef2446c899111921c645a88708fc722d43f1483d917e20f2426c8c710991ee646387b890df231c437484f919a213a08bc8cd022d))) (q (q (ReplayFast.packedGroup 6 0x38e40c6818f184630cc6c98d9f0d3a366c2fe8f31114a4712619c7491b5230cc6dd49b5805e26d26d4ce39031a063c34e8c331b6600cc9348644986747046174c31892a0202617c02f237530a600091bb02123702611ce390e921914454836b1b4600d48dd92669813198c7c64a07831a063c5038a090055301e30988d8960306340c785ed2151236624a843890fb1b6c3bf483581522362266c18d031e440a23ec6db0a0900160028e3885d3041c23d8aae800b001473d4245887e0002002c24507520eec14a856b0ab2159c6de80050092011c02284ab0a06396c135847f18522abc17480f920e6372a174c18916020ea41db812b180e07960bf832e8163025407c80b0800b00146d140f590d61f5c0004005800a36f203dc87d099900161228005005a040c1358e7700f61f3c41a82e7053626548928dd880f717dc2b5818d0ac215642b3818f10f23cc40ec912d0d3a396c23f844b0845001603d86012336204c1b582e9048a00b40c7818b000a4764898805d00f3376407a8e1e800b00141d4826b07760a5474181d3075215641db85670892396c02983371be6141418b84f318110016300919b10260dac4079097020609ac01681e50162001403c4357889e39ca0f2c3a907760a5423e81e506ae1154739435788fa09ac739847500ea18b41d485610762300c3a883570f26310c60f8ab58f3a31120f2c47f1cb501ee174810304d6091401683a907760a542b5818d0ab2159c0c78c331b5201ec34e80510c1e079411b84ab156a308c23f8e491c3a017403c87cd0d56020c73786b10ea2140c3784c238752156484581891602301c2ac8567184604ac2818c289847301c1d883b71be237bc6118c2f0dda0dcc35883651821308e329844918452ad62ac856b09560ea40c485670f06142455a8c07160230c46148dc58d8e04ac6fd4ab588fe39247358df1062a302a03dc26b00e600b41d483bb052a15642b38e090482017403d87831c2e2ad423a847f1b8a383432980530a0a01d255ac62d0ad6156455a911909560e446014ab58ad61564254911880f7040c135860b0eae371455a862d18061954706843f0bfe01ec2114dc58c5a11fc23e8e0d18063f026d4c26b07520eec14a8bac9867040c13583a907760a5454d82e9044230cc6cbc18f031603d616480f49867040c1358245005a373455a809518661f3c3ec80b108fe383422a9180986700b48924bfb88fe426255ac3a907760a542b5855909523f0423e8aae915f22bc3db8422928303b4169492b925601540248d9a9257367c0238e0c85d30eec1d882e920e60b4a174c92b05d219de2b585610ab2159c89642e99b7a25044958e7f1b8a063c0c581d9101e20dc4a182e901d63652174cdbd125639fc3308dc50c02076440788ad106e19dc08182e9020637141d483bb052a15841d890b50f3a2ad25d1c05d21ad25061d483bb052a09144958e7f1b8a25044ca8dad054602245d149418ab215ac122804909560ea41dd8295125639fc6e2818f031625040ec880f115a20dc890894301d6375a4a1c2a301f20b9a4a0c049031e062c706847f17f60a8c0758dcc913b03d444e492b848a0ea41dd82950ad606342ac818f0d3a011c255892b1cd237246d4847f04d6040c557492b8ab215ac0c7818d0d3a12ac1228047005a0ea41dd82951282250c6dd8d930bfe24ac6da82150c3e18c49358dc29287063c0c5826b128611fc5fd8c3301ea36da619cbfb0ac20ec410a86370dae30cc34d8c26928709ac6cf8103153525060288047031e063434e802d03ca250413589431b3e040c6cb8e1d054218a402e82e7102e07f26cbc18f031a1a741108e630c42114c89389b5a14e46ea4a1c26b031211fc2ff912117f62c0460388af05421edc2118427025637ac6cb8221089637da4a0c047031e063434e802d1b76364c2ff892b1b6a08846e1862124d524ae0c7818b054218a402e81fd103a0dac07a91251b5909161d483bb052a15ac0c68559031e09140e5869d125600ac25592711cf509164a083a907760a540c683b1031e09144da8dc512860b3c0e689a30055250e6e2818f0316262c4a18e93054603ac6f049439316063c0c580f5031a063c6db81cd005610544a14dc59c2a49b46e249b5848a25041d483bb052a15ac0c683b10ab2063c25584150056073416789951b6e262c70a89b51b893856133826b1c2936de6db82a3053e38aa6dbc56b0ac215642b38dcf054222724cac18f031603d2122c94107520eec14a856b031a0ec42ac818f0316390c6db8e451c16091413684ab082a00ac0e682cf1c32262c15380f51ba125064a08e38848b382c136818d031e264c23e847f1c7a38d420a802b039a177421c845708aa09144b3492b9b6e390c1d483bb052a15ac0c681890ab2063c0e5869d005612ac71a847f132a24ac05488f6a4e7387414f8dd6936b36d46d68db3053e09a44c5499b831a063c4cd49419cf60ea41dd829524e606340c7894104d209ac6d981cb005609ac0c7818d04d236cc34e85590ad612ac6da83bb076241cc1668dad136a0a7c33989a8936b36d41dd83a9076215641668dad053e422c4da499b83e2072c2ed802a92830ea41dd829524e639ec93b85590ad612ac8398940932706340c78993132a00aa4a0c3bb031a0ec40c7818b059a262c4a1802b132e250493c89929287) (ReplayFast.packedGroup 6 0x370c71c83bb0752072c00a828f1c26099c2e547d985d2398c6e18e39007241cc6ef80f90ab2159c0bc85031bee13c456e42e9811a00e471c800507760ec4304845b0cb218b431882cf132a36dc5d9408d807202340e687d91b820ba471c818d031e266c4668ddd01f2227402388db005522763ec8dc11c720234174899b119a377407c8039039a12f473080050cc615ac2ac84a507760ea40c48567051e22742e58ba9008a25a45d3841d0d1a2eac3088508933700e404681cd097a001417486630ad6156425283bb031a0ea40c7821f051e022401585db0d191f6601c808d039a12f471c8dbd0fb208b410f899a944f0224015499b9cee15ac2b085590ace396c6f1886b0f8217f489647d9807202340e684bd13361f642218e5a8fb3023401c81cd097a396c0c7818d011a0734513802b1c7236f4083856b0ab200e425e84a50fb1289e71c899b011a15ac2ac8039039a12f42528dbd020e0eec1d48047051e289c6f1886b0f8217f47074a27808e062444c8969174d266e002808d05d218d410b8e770c6a198c2b083b11c2a45aa174ce39007202344cd821f014e15ac71c8039011a15640e684bd094a2a344cd83a90776087c14782e91b8239847468e8b1f82111c86e499b9ce600e404683bb0762063c0c5899b008e1334513499b9c7200e4046899b039a12f41dd83a9051e15ac2ac84a505d336f41748e5a93370984053804713352a3601c808d07760ec40c7818b045a18c4513c941042922766e082671f81226644e8dba811b41cc04640a78ad615842ac85671b7a099c896408d87520eec44c828f014e00e471c800507620b346de808d1b6e20e44c48267137617f440987b7144e378c9394a27820e237425e49bb9bbe0a7c71249899c120a7c6e648398cc643b2046ce391b7a0ec41dd82cd07522264147808d1312099c707408d814e38e46de810707620eec16680390ad606342ac818f097a129441c808d005512f60c6818f082a0124015408d8ad6156402484a515762af454e84bd011a2ae24b4c08d11ef2a3455180af153522761338e0c9133029c01c856b031a15640c781cb0d3a011c252802b107338e46de8e5b020e1f6623d88f6814f370471c80a701f241cc6ee45cb831a063c4b3896900550b8e147868c814f41cc7118dc1007238e41dd818d07520ec40c782cd1bba0a7c47388e30056011c1478fc104ce2aaa01cc0391ce6029c1718e5b08f636f2171c0a71b461f642e584bd1c7200e46f08475184639dc002856b077606341d485610ab2159c0c7869d051e444c6de912d1cfe099c171883906d630a23ecc18d031e385c34e8c328b9738e401c8da31bc22b62053cda300720d5c05342e3831e062c4a182e721c63762053cdbd1c7200bc17188991cb600e40538e3905c60ea41dd81d3051e3784557841507520eec0e9828f031a063c2e5899f0055172e1d483bb03a60a3c71c80391bc210b455642e38ad615842ac8567225a029c0178e39007237840028c231cee15ac0c68559031e1a7425285cb044208dc70f8e4d00ba01f43e787cd0fa21f6435588370162435c17145cb831e063434e8d9285c708840e5818d031e172c331862d22261a9c0f081df053600ac4dd82e314060ddc3298a268b9715ac1dd8561076215642b3818f03160b3c44e40a798621f3435587cf1c72099c0178039000a308c73b8d9710f2099c130856b031a06242ac818f1c1e1a742528e5b2226103c2118e7f0b96180c86b8e831c3e0cb41108df315ea029c5d84d978072308c73b856b031a15640c7805d1c3e383c34e8221094a364e22f8bd4986338e401c8de100012ec643c82b30252108244cc44511312ebe2e281c095e301f47c390d692db1b343bf4899a3c6421c8844039984639dc6d18e3920e60eec01c83b105a622643188db71b2e2eca44ccd931c7241cc6d483bb00720ec4169818f031a0ea4618828f0d3a30cc0e581890ab2159c6cb82151b6e25b401581e900a2140c70f805d15e22ebc03e8bb10f9a04ac3558df91132372a4b6cdb712d9365e01c90731c7236a41dd83b105a6063c0c683a918620a3c0e581e1044200ac6db88e69b27063c0c683a9077630c4147869d1bdd30ce01780351b7530c601c8da31c720eec1d8907305a636a4509cabf159a07be16d8ab0807338e40028663142630c4619860901021a2c23a8dc503de37ac6c98d9b1b3e099c8f18039101e425c0588d971b2937ae00286630c121a2c6e281ef1862385c6f78dea9c2f00cc0178db29c2b488c35141ef8c5a08840f74deb800a182404084750cc61a2c3168c311c72396c6de8deb10d6108c3038e0f03de088493a4deb82061f5c6f59131132a3762619cc231ced0cb6028832c83df072c1d48559133607bc00b92530efd284e6118e77142630cc0024dfb8c5a1a8a619c5610c5a198c1d88c32942718b400283a907760a3c30a8a130cae08843318dc58c5a49d2509c62d000a198c1d483bb051e18546fd818f031a1a740e5856b031215642b3818b0ea214043bf86891c2a00ac50990510cb2426c0e04a13831a06240f981490ca6281450989b91b8a249a70ac62d0396005c87b4dfb831e063434e8da31bdf112472d4c239846114c6d14deb805e44c403e8dd900ba0b2470f4c318c2630c26f0c109020637026e4c2db155936a607e81031b5930ce3c986a29847)) (q (ReplayFast.packedGroup 6 0x39400248bf81022ab4318800f000a39ec3048663117d2ab670f800f000a013c0408e7b00ba37bc5568abd0f9a1aac86b8e7e957b00b403f4aad801e001430486630c5a22fe45f8663002a005c173c3a90ab20b9c3514991801e0014027843f1322396c2228e729323126c26948bf8d1202fc345408d8c0e4662040c08d08a602340408e7b087e226c2248e62915711d48a6408d811a39da40ac4a120ed18865028e7a81cb062c7ef408d810201cc73d808d1c72188401680350066205425d80e50312063c065828d1322383240acaad1cf5188673d8189031e205445580c5140a030c45f8261051a21ac3108fc0917f11d455c88be9157205408488ab0f9e01f403cc05700f122ae73d856b031215842ac8567031e21e47988abd1cb62bf423a80cb04c20a344554abd897601cc73d899188ca226a44cc28d01852056007804f1322205423a889910f22ae472d4991809a003c2b585610ab2159c13088991e6222ae005912c913343fc03cc18f0316017402c8078902b062406446218f82002a046c081011a38e40848e7b031239fc739849b140a2644064802d009a396c1308e0f22562054005408d810202340e688991cfe18844558abba36644aa455ce7b031a063c72d8415009e00ac3ee805711552abe13080ca955b41dc45fc49b0942398244cce7b005a00d401987dd8ad606242b085590ace063c89687dd1cb502360468e388fbb1284101c28d0195023670f80811cfe017473d8189031e435c45f808d103a17ec130836b00fa00b406580e58942396a040c005010201b470f8005010201b40728aad04061f740178dbc8fbb001402b803900fa1f3435590591cfe0a8471c4203800a015c01c8e3f1b863894747802f15e1039655680811cf6198c002806b00da015c01c8e771b7a387c700802f00fa1f34355905921960a6c4dc8e868103001402b80391cf62abc73b8e391bb236f404a889922621f3435587dd215e387c10180e505360a8c0408e7e906f0ea42ac82e7865615841d887928407376471c8dbd1cf6226489887cd0d5642bc70f87d1106e18540028057001e00e410182e69133114455d8e7285cf36f46ec8e7b1cfe22647398abb233a0b9c70f4abb887e112c5518e5a85cf0a8c73d861522621f441b5883711520b9c322826103e208743a78e4c8407198c31a86a70536080c0f8826105cd2ae62fd84229567080c3534aaf800a015c01c8e17155a01f43e78f311cee38e4053800b1c1d2ab62298e76954b18a486b81fd054e3742551c4950df92a6e711829f1bb9084e1dd83b100da0b4c1094a27809a289a548c7871b012a366858d6b0f42359a513c615051a07c2503c45d0121281624d907693bb1a8c16b49b98c661a9a4d4c2812455266e3028317234126560208993a35221ac3e08b409323013c24b907693170eec1d48189031e0314064804d052125a602180c2929b010c06249438c0e01047b98b4092570afc078492785d6260248fc05d00f92476193850491e316b40d748e180ca41ca46ec561076242d244ecdd9113312bc73f483590ae10323ecc82510b519de5598a908bfb06240f2c18b03810236150911f21ad00360068130810318d487740458e1a145a01ccdbd1c72040c6d18e39000a01946de80f91bb100160468039008a0014174808f03c901160028039011a0ba40f283a90776011414781e1099a078c0e58b01010219fc2f982350472087c0ef81890ac20ec41db8567031605d40bc909f05c60d8c28c8a05124e25344dc89c5140e04ac0aa8de6808b001401c808d05d207940c6818f008a072c023821f047208d401585fd031215841d883b70ace062c0ba82e306c614644c88927129a271450380a902aa36c22fec2e9031a063c17188f0808b001401c808d05d2079471c818d031e1f64022889911ba238451340459b7a00ec71c8039011a001417487d90102011433b847523c6099c4079097016217f2022c18d0ace063c4788aad008a2264133909f1f9237a23eccdbd1c7203e48398dd88bfb00e4046800505d241cc6eb817f02ea05e40028039011a0ba42b38081213e37cc27882e3000a00e404682e903ca38e41d883b7045a0d8c70080a71c9a387c19f8c148103001401c808d05d20794044808085c7396c2238e76810306340c780810bb617740154081800a00e404682e903ca0eec0c683a9031e17f401585e9010208e417140819b7a063c0c685fd0056001401c808d05d2079471c87d9010220d410f80a71139236620589dc913b062448e926f132520d61dd818907620b3c4ca8db7123e262c05789a88fb336f40028039011a0ba40f28e3907760ea4130828f043e39dc1dd83b10fb20b3c4ca8e1f1bb239fc857881712851f6626683bb076241cc16690ee8bfb00141dd83a9039617ac17142e98c26012422b88d883cb38e41dd83a903ca072c147896705d2099c83981cd1b6a0ec492c8dad053e25aa174c1891232072c41a8db283cb0ea41dd80390fb2011c14782e91c722274022802d031207946d78df104ce17f42238a9b15de204c05587b7235107962b38559008a140c02381e51132111c278808b17ad07961d48189076e2eac577812b03ca2e9244ec045008e01cc0c485590ace24ac6d98de90a0613c45d58af701522a923ecc18d031e261401545cb81b636b2174c03905d212f43ec42e985d2) (q (ReplayFast.packedGroup 6 0x2b4242c4c1090930563398c149bd302b40874de784b2468a6f1c7630eba193424e4de18b4e06ba6eec3dd01820a526e8c69f2345371606d81ae9b8301348c14db782aa36d62d381ac9b63158c2514da9828a141a6cfc1e70495366e2c1924c9b2f10ac30e4d938852141a6c0c3d9027a491c3b181a50ca6289a619c3b5052d30c6190829698530a4c14b825505dd308e0e982708e131c2438985f2982b02b41394c07855a20a442a4c0583be092a5fdc25505212f5e1f891fa8f630fd43d8413980aa04e25d8c45b22a92ebe312912697570f4492a4ba7888e43425d2c44321a5218e2218c048c0b111c43143998c2e0e6203ec60500f907be16f81ee966f0ffc9174b01810a490a57ec4dd24752bde07c8bfa95e30f649024aa187ae480a256c4530959061e02e91b4822f061c08b4a9d85d62a8245fc3d1153922661ed88be864b0f5444c42138c2a084a065c3250195020e30b8082957b01548c24ab38b2e4922556c23923c12aae02a90be954b1db40c483e10f061a0433d856d09c617ca550c4030d4208148384a9d8b02499254dc58120aa499244dc6fd11360a3a502c3db028a1ba419949bb840242c24d5c5b107fe1e4a4d4c3c505c210321ccc4350b2a0e624cac57d249918862c0862093231b8c282411185fa05941c088e306f20b240664037835e3ae4088400d812a00dc006498987f647a24a1c46b0af2153a47cc5510ab6239e371920e91c705941fe8362917f1b743be48ab859e0b4c04b91fe913b0f5c8fc83309133160c0cb483788d213f240ac70d0eb91f762c8923a8fa71a1c1a847d1827e0692310c0ab032d13f62d587930f1e0f9434a91fd035d13361c88760893b1c2c87a448d98e633ec1c1c2df15a50de6202914486af0e7c1f382e708190cf61f382db049e10341d082e7867a0aa214cc06905310b8e02382311351084e026828d03e9080e246849d0ad904660da840301e103962d590b70355032e08c91ca814f017482c408380a645c2040c637042d01f618b81da80f31d0c321405780ae368c1018e7b031a06240c78083087e029c0028a0520ee030c44c8475094209840728081039a00ac03c9073045a01f446d4081814e00140c58fdf014e00141018e7b1132020c21f9077094203940c781890186098423a8a05077606341d882cd00fa02044c488e311ce00aa040c083087e39ec10180a7000a41dc25082e680fb020410a807c814f021c041ce390426001401c83b100d20eec03282cd014e020c73d89bb0196021455040cb85c60ba422680ca814f021454e4083842600141d880690776019416680391cf613f471c8db7010608e454e4083800a01941d8806907760b346db80a701050b9e0c781890186098483b8475042a396a03cd0771cf6063c0c480c30cfe098423a889905c6039403c8e131cc608563038994842739ec1018a05031215842ac818b175d080e0078043000901e60c4818f018a11d40618261031a133403c802b040617ec4ca890f20e601f2101c90f20e6020203cd07300f103967058e35008222fa03cc1cd0762062c92c894300f226ac47c89511b6e03646e840cb953638f2041c03907760ea45558a9d04720a3a040ce610202375a03ecfc10202373203dc0410c0e2d0202bce7b0102039402b8def101a0d5a03cc89d1ce5015e73d808101ca01e4101880d1c72182472d8621000a00e400f801d00ae01f43e787cd10f21aac03d806d1c3e435c73f86630c5a1a8c353883705361a2445581fc80f715842ac856b0ace39ec04080e500f2203472d86211b7a38e41018039000a015c03e87cf1e62478c89687d30a761f343558609132239fc5528e1f0c6208848e682130cae0c2419d83830e620de472640799c7203940408e7b031601ec739810901062ab4707803300f239fc0658e5b042a015c02c8fdf1bb1032e0e68e7b031a06240c78415094200ac065805700da098403e8dd90fa20a8c8df40799cf6020403d8083155a383c31881cd1c720394304866300f2396c20a84a10be60b9c34440799ce6042403c8214810738e4739810900f6039473d80810c1206240c78e1f00ba20540e581d3144e0a343ee8237019600d4726847500fa1f3c3e688790d56108c86b80830c0639fc7438e830cc618b4358840b13ea17ca40ace1f00ba38e4739810900f6039473d8e0f042a205472d494387760ec459b4215806601f43e788790312063c4a18215235101ee0728e39000a00e4739807b00ae007400f8e7b010218246de802f00fa1f343558abd00da387c86b8e7f0cc618b45594abd80720eec1d88dd9132239fc44e82d322dd01ee23a800500ae00e46de802f00fa01ec3e84ab38d4620dc34448998312063c44c4203806600d40c4818f101a30cc706849b04052abe0368fde955b08845134993803e3e82173c62d0cc617b42f782e6906f198c41b49918c5a198c1dd83b1166e001400e86090c5a007c33185f3076e159c4c8916b13261af436886cd239a3e5c3454993803a1824316801f21f1264631686631566001227ec01d003e1824331862d0be619543518561076213f245fce7b0312063c06280c308ea09841468e0b0c0e264a406c455180d085623a8aae81cb38e40078005009a012c02780811cf60eec1d88aad0c6222fc4c880e505a608541158e5b1be6383c6ec8e4d0c0e03f440640e5801e) (ReplayFast.packedGroup 6 0xd3c1aa8df91a7a1dbc2018d63098a38ac0c4813d03721fec45a8b9919da354406d846b17ae0b546bc4e2b8eea0abc1aa8d6308061dbc532825507ae2d142c18be705d6077c8288a9d0522028c337832500ae1fe443884851aa2197c33f8f729c3f05d41bc81c0855f1dd415783549a931dcc12c83be868b06143ff8829068a212a4c5c5ad1c55058e0b190ac893f019404842af9cd60abc24f8df9191a30ec38786ef049e474c34a8b99171e3e5a24fc2af05da39ac1e48e43093e37e46468ced173230ec5c78185049e387c336813d1c8a20044158d490e1a262a722c3d90eca208c3dc8c1505e643dc6a84e1f87921d943f987f50f8e20a442b833c893f0abc24f80cc8cdb30ec6cd8b44855f19b48588b8f1cd642c470c82fd166e0ffc6fc86ef191a2e646bc870f0d2a42fc1b2880503ee20b415748b5818239ca336cc8d0cda2e3c3ba8309069e22d434a8d3d1ac62e642d584c50a2a20143e284b8916b19b40788b8f0eea0c241a784d707ae39ac0e0813d1a7a358c5cc84c50a2a3d0440282ef0fc6077c087832f01460eb40d28551216919b63368c8d01ba358a336cc8d1cd61dd4184834f079206e406686950cda22d409291d31a7a358c5a2870d098a411c6bc87f30b461f2a45ac77506120d3c06684d707ae474c69e8d63137213143318be703be3d5c70f8f29030119b620285b9116a1a540dc818b1c860f5c3b791d3137218cc2eb86630caa19b43d98e4503be387c123466d8cda1caa858c3d705fa42c287bc32f0b2a074c91681a4a0af415c40250f5a1ba152c28850e3814639ca6afd0bf0a2a357a86ec4c50965434e3d38c8e981f137460750d187ea06ba4c5c3ef01b206a41548347067e3fb20f4c18d05fe4122074c0e9131505060f481410669416617e818907b204f4578832f0c3239a40f8809d009a416285fc0d907ea3782858c3ff0ede062c4718165077e0de412b806d01dd42be91f90a9904a1fe2853c0cf06f131e6586862118f119b61e483010d620efc199824d024a0ab441587f50cd9428e0478464856310a492b41a18342030415850998dd60cca840c0ef06f141662a881a49f931fe40558871090937ae2bf86731bd5398e01280ec869f0d3c6fc4e1987d20fac5b3466da08e398a24cc66305210d3e3368e1919820d5424c834e9a9332345cc8ced1af203646a44e6b85be32321a7c6ef1c8603341e48765191a2e6467682df030a036473586f70e1a35e42d38155035e201440187ff100e20b4421885506ae0d3c5f381f70ca6023c19e824703be30ea735d07917cd36062ea910c89330d546608e190cda126245ad17d116a01bc0db44998932176c6c04499893239ac705869518762e6464680d9049e3e5e7438d629cd7474c387849f9c86382c34a8c3b191a093c6b180dd055a20ac3fa8d9b03722d1224cc4990ca62f9a24cc7630da21d843c6878b0bfa1c3431986e31d260f5c3b7866304b219a41df8e6b05fe0c8c27382970ada127c24c845c8cdb37e47cb8355198238643364de3876a0e9c1dd8e609b8b0ed41d383309317039c015466d931629943368d818bba175c6f1466d88061e4438586ef019a48dc7478e5b0b3215742a883c918763a4c6e2825d0cda200433787f5118a366c5a288f91b0235c435f857b0ef13e5e7cb8df89f430c0435e4f9786aa330470c84031d1e1a7c3508e930c9a3e1e37087629d27299453185f29d1f0c0436882109317262c7478f869b8b358c6e28b989d1f0f5c201876f246e1e442b0906714ca3a3c33f86851d253a3e06684030ede3a3c0e04f8793161dbc91b80cd0ac216d43fd8d631aa233b45cc8d7908d6036c2608bd69bc71b846f14e6b89aa1174735843c9d2712746fc4e8d85fe00aa4c5c98b04aa0f5c201876f1d1a176c2ee868503d63a3c1488297057e02fc05c81c10b7206dc85685b902c606da746c69f0d42100c3b785fd1d193a3e12a83d7031216540609049052e0c840d24e8d94ca3dca4c5c69f0806262c15f8e8d0d120a043088335248e0704745c5b91d153a36532825507ae3a3c74981eb0c160a5c74683349d271a7c35084030ede17f47b94e8f93160afc26a8e8f1d2607027b9c3d72092419c18085f29d27299434f86a107ae100c3b781892092419c18085f303d6491c3708df89d1f100c2dc81b702ea11924c5c69f0d4209541eb84030ede262c344861103d60cd41478e8d9d1a491c0e04e8d8096100c2dc819b20fa3a2e0b981b6931709541eb91910522262c0e581eb20920c0453285f29c3338646604e878a2a0fd4912434585520d140d44e7f8fe61ffc0d74e738b2a0692737c1451b2537c638f8df09cd7117402484649cd3100c3b7871f0e323982731c7a7168d39868339175077d2dce67080db16e5396e1f583e716e52ff616f82e117f9390e1f48e429c9301b410b4e458f4e2fa2721c3e718ad38fe20190a29c7b05dc1bc4e3586020efa715c0d9035d35260aa81a8967b2cf43108d489c4b17642ea872a98ff30cc19b4b8f971e31fc06d8b66971f036406e8b8e9c4740f42064e1f80ca420270ec04f087938667078d1e9c2f1adc2f94e1589361352709d1d322660332707c38f1bf1383606d85ab035d382e1708c3a9c13474c4dc80cc97f70f5c16c82df17ce32340ef8bfa9bf31e9c6c14df7828e06926f9c6a10be537c638c85f29bd7))))) (q (q (q (ReplayFast.packedGroup 6 0x48ee6fb8354a22f062c3b79117019948d61f3840ca467036c6b14e0b9c16347a917c5e70bbe1caa916c429213d48ae2628d3ca44b073c0e682ce955f0b4c55782cea44703b492c468b8c2a1a2a907c6ff0f1143a63b990e8a40b358c901c3f11c1938d63b88e34a3ff0b4c16691fb8c6a085a869c3db24353e3e6198d1e992316347c74c679922434c6334e9ba0ce47e207dc0fb1d3603dc07f8f00a3f3165c0c4921d22de198c06651e98b260d4433d916ea3c7052c85351e1a46612128ecc3ff24453076197861906652ff65fe8c1d18cd37a62608de8a39b1cd462b51c5919e1e228e0c243049601a485551bf9d72042a60ec2df05ba3072854d0a904e546ee2db81b6a307460c68f51b587ee037491a51a9848e194c69e416f8b6e05bc0db42b7856e01fa8d0d0a904dd0b9e40088050f7220b417348c98ffa23228cec0a921fd466e0c18352a333154428151858aca155c281518395e2361a892c62d2249460626080dd021d45ee12a82eb052145d681e898aa2e3019403482cca2df1db48e980cd0b7218cc881516b82f209028aac43d2386013c1474fe98bc617a435142a79f960a9c7f4514d87ae1b9c341877c810314740348080a28b0f543104d0981b63422823c3d5208d44ce27187070da23e82898c5b5246d44be1eb813d116944b617e8362919323243bc406d80da347a74dcea31dca04147a040fb9d463a6c07d8ebe96cf2e3c5b351258c5e1b5a88fc45b0cb94466273856ca21b2e640aa8d78a1ff0c9481a810aa1f3194c12350b189ce4972850c1eb1139416603491769ee70b4c16686351e8701a410b4f2d887e190a734c24b0486386603490889c2701a48bd41e78806079a6fccc331bef1c3c8e94d8b819a1a541564c938b2237da5a4c125169130fe06d85ab006d30ce6fc8d8497db03347458695019e0ab2036cbed21f2165c61f806c97db2fb487c806d19262bc461f87e9113230ec5a28d510ade19bc0548c3321ed324e03690f90b2630fe1ed921b15e12fb687c83db17da1b7482f88990efe2d146a8866f0ade0f1c055862118671fe443884851ac52fb6578806c9693028c0c94b05a1fe2d12578c7a11b052a86371814506691fee1eb8c33065d0446039818080db01b408890f91b0e0f6c36e838f11321dfc2a88593246e1fec502d1130ec51fee36e83db0efe154491b84030d3e1a847478899069f1a0c74942c385d641420f3c6a10d3e3dca088c06d022243e40f2c6dd1565044603690f90dba0f6c0888b491926079461f80a911321dfc33790af069d07965378a6d0dba0e3c5f6889915421a0c33e83010be6192c3b14111a1f201b444c8e130381026637081e7066901b60888b0503ca06241ec813d00da0bf41c08af1065e18640e5809907f61fec1df825b0586165c50281a5009a07c44dd816902da057c0158a67148a149c52a42c385fa06241ec8b0507f60efc3fd813d07020cbc57886191b1629ac734836504020b0c82c409980da0bf40f28381027a0f64197818902222c146c28597034a06e40518e19243a19bc1468099077e0ffc6c48c93187e48fc41188570e9a26a2036cd8721f207940dc806d1e5a396c5cc8f43216226a461d4f439cb621543ff8e0d1ac53cb655986e70daa487433e8be7153a3a4a5aec4c11ac51f6606d905680db360c64690b11c86079409e90f903720f642cb81a5014648743378b5d0fb20bb455986e71cd6064406c8b67065201b25b3c0f11e752d7687c81e515661b9c90e813d03720f642cb81a503220a1c14690b1191a01b6735830917320364036838b02ee05fc0788b5c80db3cec850806d00ca09045f34b5d81b23a8c7928f1d1e5a1cdc3a48033022a016c7a48f43025a196c3f3843f0f9e44ba3eccb6716ba26a43ec923e85831d247a841e582222c140f2910d1b0a361c1c082fd07b607041fd818b02ca238c1df82c106f144360f28111160a43e46c382fd07b607041ff818b019a474c1df866b13714426875862083cb07941c58be6a20723cc1954f878c6e0b3a0f2d0b103c92fee8758e0c83cb04440f28d8517f62d12611c6a10d3e0caa5fdc3c71c1633b45fd83e710692fee41187f507b6382c61d8b4521ee02a41a786e9028a308a0f2cf8702222c1487c910317ce2fec6c38a65153a19f4341840303ca3dca881d0b1168a0f5c87c87d321ff0f1c6768d5120ab0f9c82a8620a1f304446c24f879f0e04447358e431b0a2d141e390f90fea215c858840ca1f31fa487bcc3b132a35c21a7c5930b1e0d3a611c783066a19bc6114f879f0e2d12871c0ab206d3e1e1eb81111b0a1f4c7c390b199da0dd46c14f87878e39ac721840d10ae1fd4715c6211aa1383e26e925c98570ebc14b4b058ede1db46c5466d881a26a41e38b04869f0f1c59e8621132a30aa157c3c70c41044670782af022206241ec813d069e0bf4578832f0c320fec17e877506aa37e47478a650ede1bbc3508e60869f044409e83d91c56382c3ba8309069e30ec6768d3d07ce358c26281b91732383406d8801100a21bc3f18deb021e438c6a841119f0e38ac157877506aa19b408887f31732358c3ff90ad87d638327cbc6530ec53e1e71582af0eea2f9c1aa8df90cda33b420187f307ce3a3c6b187ff1c1a2e648e980cd0e161a7c749864f1f0d39ce0b5851c9c8b154c2b184aa9c570abc3ba830907ae) (ReplayFast.packedGroup 6 0x2fc149430d86060d9a018c031187509ce1b88375198509461bb8cee840720640fd415d8ffe4a02018cbe7168a29b4018815d019202a4611415d85b2347c0368cc1024f33b41b88b0480630704101815d14da02a4139829b00da382c186918323a61bdc68f8ced07ce12441b78e3d1352033c42d87e3021e042c915843f198202a41e883e71352215c3fa81930062215441f82f51082217c093834b038e094402d807f0f9e1f3415986ab0b9e07f2248d1d30dee01b466083e706e226a477e8855107e217c0a58d2306f10c36705818b0b2602a43b6806d168e347c1c8830d0b7203348e988f30d421a7c38285f3004600544df89cf01860dc477e430d872233b46c383e71c161004054806d0ece3304186866d06e2093477e8d230f660b4c34a8d08840707041398401031605742c98a6d01521db46c491830b7203348e982bf0d423a2c3d983790e5605d42ec86b10d6e1dec101856d0922122422f922b0caa2e9a6c4c27302ba164c5368b471b1203348e986a10d3e1c147494d899b0e0e4416c80a907a201b46608d1f0cda215c3fa819321ee049436d830f0a0a40fc3ae864b09be1cba336c3ed0cd92d1e2c98b469a4742ec0d9804b00860602336c66d1a270dc46764d0987da215442b88cb0fea49342a0878919da1bfc6bc4c5798ae1e22611ce0b248d29b653680c901522d74586c4d51e2529b6139815d14da2c340e04aaf874e2aba586c593015201b46898cc11c16348c1c2818b04021db45868d0911c616e406691d303a20e944798c229a471e148c1439f84860e7c1244b0d961a3bf2684cd2306ee36225becd0916f9362e36d875c94db29b40e04c578d2a0b5a536c27302ba362c62b8a6d2305315e06682bf14df05941bc4a6d9bee29bc53683870402315a6c5c27302ba1e148c18d13870e29941008a6318af0594471923d074a2c6e3898b22863f074c18f4b0d84022c344c48b1b21752c3610083b504b626ec061817516192ff62c08484822f049c08b427384e60702186c0a903060c325a3c6810db21dea591c59306a21dfc33d868122f10c369428857135249fc186427384e630ea58dc089161b0134120430f8db61d8a154c6db0ef509ce5fe806d05da09cc1878b11161a2c8c12783e9163626a415488551c7a20a40678d8a96370ddc1b88b471bee2c6a154cb2307d2093c0368b11079638bc71889a910aa215c414884b05ea2c6c0b290a705510c3e0368cc1061e32325f6c40d0fcb0ddc1b88c8f1bee315a187c30f17da0fa41f787e517992fb61b7824f07a22ff4420885724d9210605487f5250a1514926430f84e60bb45fe830e904f003c077430d81520f440c1924d03261514186430f861e0fa468f430fa3a61bdc0668695049e02a41e88183061e49340c98545250a20ac4208857055a033c1bc814b02ca0c34206904519a10c3e12784050fe61fe4414882517da09bc6f68311061e38c4425427380da33045fe815d04e62d146469289049e02a41b78827249a1514942885713522f341c89182904f4a24127818306de0f2c3f987f510ae26a45e68d230ece212c17a87e5870a33420b7c3fd02dd09ce5a28c8d0152060c1768bfd049e4a247158593104e1f941398db924fe3bf23f2d289049e02a40c183cb249a064c2a2928510ae344c186c311061a1f941374d13a51226a468f42738152060c1e5806d0ff21fd4412885704e609bc337877b23061b6c87e8ded02560c444d48d129bdb3dbc6f6927ea1fb012c87e90e69c574a2412780a903060f2c0648db91dfa38ac93fc3cb24fd4a261f483f71a45209e12780a907962ff42c983510efe19bc13988270f8e43dc36d9182a50f163c378528587a2060c3fa88230f72064c941c30f04dd4a0642a89a8a48b052c922898882bb05740e05245876a26ea0aec15d1b090aa612783e905521ee40fb82f311c548ee12182490ec602249224f0f860626ea0aecbe7168a3e3c1c8815d24b1097e27084df060d057691d806d07c6062c1aa8405019a474c382815d04be33b41b88d1e84bf1dbc8338e0b04be32346768c3b05ea0f540548d9b1dfa1fdc3fa8f0f107a215c6f9864f2462466c689926f0ec5466e1f389a882bb0574176425f9c160a6c1768c3b053602a477e825f077e0bcc8cd8cec84c71fcc3fb884b107a098a93fc7f30ff2212c412830a873f011c922430b873e0c2c13752778c2a49da93ec60f03e549ee3b7870f0dde1e4c15a8561077e0c146f9875d0c161d8293cc70f0dde0b241b25233a4662e6293bc04703e549d638a816d0a3949ce3078292a4e348b42b1878090b3216442f5231825648c2937c6df0d9e37ca936c40d1a3d49ae30586f29c9318c4724485990b21032934c6df0ec548161e6857d0256065288bd205173136de1f88db682bb100488b80cd23a60afc35c837902ba0c1a933c0552311482e3fb883d06310d360aa85a7069a482c0d6504d881a413418d519b849e0f4c6cd83ef0eca466a932d07b06394206010801b210149660368cc0a4af1b7c2f948c98b060f544648324a4ab0a54148804d23291b2e011801501891b2636585c90d9137ce34f8df2a49318d43514f078e923c1a923c4d51e022d765ae8d509e37006400780c69e1f009400b80c29de316b41fc81ac974f3bac74f8ef11e1e3c6c02c8ba6a487010c14c48f187f223c2915d22b1ac5)) (q (ReplayFast.packedGroup 6 0x419c8f44c89a22e33b208ec11d18f10c6618c8d1e98f31ae41834c3385ea0d361f8834c8b5316a406e8c3283330f342be81989637057c7874a6d87ba22d2531c0d9006d262e1fb898a8217042c5f3439f85ea1242085c10b23050c7614381a4863333041bb8d82840f0f0c18e410b9b0e347c036810b104200c41aa810b040e347c1cf8ab30d9a1b641f086b7243a33b46b883191c1621f412a867d22aa3544749864b040a0e44124808f1a7a136463c431980da33041e183ed063210321cfc2eb07da33b461d89a9063321543ff81b9222d09c61ee80c1116a0a3c09281d30631042e103803106aa2acc36686d907f606243b683e120ce48741c3806d14ca2c6c0858c8f07f608041c38a6d073e378c88982ce8217354433783fb04020e1c16c82eb18761a34056866304ba0b5c06781b9173223c4400880510461f8c138810f0216074c26480732351081e68f806d040e20840188d1f1cd60fb40368c89198120866898cc0840f347c0188355040e2acc36686d9243a0e1c5328a63191a2084647c67d1d261c245a2482194c648743378ab30db20f841f6806d14da30ec5918d51015a48fc41087ff131606e45cc4c8983720f0c6468b9922ea1032103d21d15660f842cb876d070e0624176828104f20a1c0d2817902e629ac10391511f4d29ae1c3817314d61d82642c70709c6145a14ec29d069131e6264841d200d319e4008c4d849e0f2c3dc4c338d3619b25f6c5d50c2a470258dc39107c22c8c58d8b458c961d8259ec387137529b61c3864b04120924121804703e929ae113836880632f9c01881c0939f4424706496d87be25b242cce0d069f0dc471142838046007491140ef85d6100c12a8201131216943878387024e0da40e8806b1cc603ba12fce5b00da33045cc8d631af233b470682f506e2055490640ef85d6100c12a820113120e1c0938369074a0c140358df31fbe039e0f1828e806301b401880e701de0a0c12f80cd0d3e474c0c58a9d080609543b78f8f07be0efc35c834f1679097e3b784030316273c066869f23a62a7412a8df70e0a097c42c85f2939f419c1ef8a6890b329ac014877587be0efa141c0e723a6033407782830061097e175825e8507298c5328282850b08041c288e285071dd434f82eb1f1e127412fc1e30c9e0e44121824b059205d41bc40ef81de2f9a093c38706c903be0e092590062039c12f80ef1a3e0f7c7358df918660e4467683711fc903be0368cc105b2216407781271a3d03be12f8031050a0a0c16c80e707460f7c1e0806d1a3e03bc61948598062097c1ef8d0881df16e43c986f7216a37dc38283911c8626e42eb846f0fa61bcc7cb84d7094e10ec008800f01de0de40a58ced0fcb0dc442c47d38b1a12ac67784a88927185c378425f968a070468f83c701ce00c4036825f0fa631342498caf05be32923e9c3c70fa629b463c87f510ae1f941e38cd1139e163c6478c850d8a124429382f5239a3222536c2df07d21f4c1e38cd10b1e29b43fc87f50fc6215c206837117da336c055918119c12fb61e383e905be1fd442b840d06ee1fe43f18df71aa602ac66147d3878e1f4c63c87f510ae319c4e7cdf71c8639ac5f647d39bf2273a12fd259191a039c68f87d300da0b7c72183c719da348442a8857105220fc3fa920504be35c23e9cd1f01ce00c46fb87d3186538ae30a868889230f342484ded819e29ba6dcc6172269124624892049b13008c00e80ea994b32943104cd1880a1dbc0c5906719a2422a6b2c021003603ba691c70d21a9097e2c683ef0b7210140c5876f019a474c34a86f710be052c1bc80cf055a09341df825f24ba26e2690c371081934260738df71f1d33be21484d699a319f48b74cc3a302359265ac3ef23e532963fc87e3230232d264ec1e30d0a0a4a073c0e71b0d308e1e6920520f648c25d3c6bb09ca0c1a073c0e717cd09ce1ef868724aa417a073c0e7038109461288ca504e63272128cba704e609425d3cd2106e63342588c30506c90c6e17a831a8b4b0bac10083fb20e1124e58880ab195d039e01880e707be0d520f0c4010bca17ac351922481cf460c2498031168a039c200818b05d6095403683550eda1adc3e983bf20ce00a42d29065051e33046768a6d0fe6232c0f045a586aa1f4c35b80e700da330453687f910e2308a014c5ed00520c1a0f0c1e10d0619f41f9840105d609545d39071059a1a5435180e90b4a18cc08e851d1af12e9e1028221043a17cc3668ba69847062c20082550eda0efc3e980a3184619bc66183070042004c0624cc38d9a1dfc2b78d63090a3542611c7d322f61df40f091cb004203125d3c6b90eb5039e200818b05d609541008387131241c407383550eda1f4c1df906706062e9c0f08fe901d12e9e147894d04812cf68bd877d2116078c35a928694db0f349028b3c8b4b16949074493892607020adc66f0d7e1de20abc15b000e055a249d183191a347c249803106aa0f7c3e98a6c960b0bd41b8904c94db01b466089cf85be049a4dfc7f52409124e2498d8690fb0f7c3e9449380620d541ef86b70fa6347c0b2910f00da33041e18b451aa235c46bc81830c421ff443e4207870e142c4208207092521f63b385a509b6250c6b1485b8396073412148418e2a1d823e7ce6b1a3d1ade2c7887c8cdb11ac26084b6892304ac932434b83c2) (ReplayFast.packedGroup 6 0x38f672d8bc506e238f272dc70f1c871e745f94e3d8ea21d548094e3184c61dec2c48bd917c614bc5f34e2f8f46332270ec64f17e1382e76284ef1d9537e609285069ba316bc9004833980220ca6c2c58d0a0107760ee84269b0713bc86348b78082469c84384268d9322dc3644d798b0e436c2e24d718b0a40fa63fc3d703be31fa6b1d04721d606b26afc4030f21347e33d91a29a3b16ec89d4d11879a0652684c3e123f133be1c88f9695e31e8c5784ce187be33ba58dc385163532be12e8dd080fb00f403e40578776015c33783a905290cf6417833c954b165c55248aba44a22aa54dc3d11535324e30590a095430f440cb4a6b871e2a8209ac13514d52db63068b6c991f185c21e4c8d81b24342644c0fb01fa03e40808e9e98f304240838e989803006400780c29043013c21c44a1894220825ccc3db0f050cc616f82e11801031e1d683a3066100860108013018d2e3e2cb878296fb0f646494b738aee230a5b6c04f08752d9e2b9857119f929ae2728a6a96bb183421d4b1192ce0b844b94b0b87b6494c3c142ff85fe0ee418091189603072c0e6824694cb072c5324afd8c2a477a535c2ff231d29960e6824093271fd445f492b8c2610d2410c6131c391f3e1e383c507922c2a3c5c04701211ad619f91dc8c53011c24f44918ede0bf48b14319863234742988d1086930f640c490671d1a0efa18ec62919510c6629585231a2d0b0660e9098855348148758db681df0fd40c280ee854b1b3c92b4271880a323a131c58f055109460c1812b04c6481208ec18b023a06da109cab324324872106c12b24164812085c6c5092103be3ff883f109606a4152834881cf00a45f3403182d208341b4402980da042c3b780ef0f9e100c01881891c160f7412a83bf05e637e45cc821305b2330401487930f22166434a8d1f1912358c41083c31002201406d883b0f8a09c43368d5080531dbc3e784030312382c1ee8255077e00a416c82830d7231e40908bdf1c7e1e2c073421382161dbc1ff8031031203bc16c8e0b07ba1f3c12a83bf060a169434f8989153a37e410981e31d25084e5808fdf051d03be03680ef042637e4532421380da00c40778f8f15664874308810b0ede0ffc0c483e120ce165c1288df9070a0b04100821301e648f48a48b111be605a4731898884270e14308871f0e32330c37882130fa10b066fc80ef04a20e1418c8b6684f3139463c425180da00c41608ab3243a18441f080ef0312042c3b7899304a2100c3c88663056a1a841df86b51d2509460188ab3243a18441f08df90312042c3b782ed10fa0c7413c892b02f61bc435a83bf07fe0944684499381de37e44c9838514c9264e6fc92331bf203bc085803105822acc90e86110d621bc449582ed07c206242cb813f034a360c109899314cb347c72d825119820f0c206903d1911264e201876f0e3e08044c9823d0caa06041ad90e91cc21a3420c922c9327091c0428fdf024d24ae09f831c916b421c04646f58c321bb2196c59115f90b060778f8e84bf1d3439f8f52824f1d3416040ef865a097c09380ef099a0e4483c8df9116a135c9158b7316fa3f9c1b89258899b0e1c1009149131103be036810b065a100c12f8791024e37e4164839101de133432984d72456400c7f38fcf068233b2077c39108061e44164828301de49e41b4830502d232bc076864f004a37ca12fc10b0e1e1bdc196840305aa37e412f432d8dea01b40858031024e2acc90e832d099a37e407881270ca62e3c45a432d8d9a1b642cb83e10e1e1c2c3a987512382084c0d28179065a092433e899321111bd60938df9171e1bd44958ced072229ac79d8f4906820d0c7998f2500de2d14855492b824e37e41c380f120f222d626b922b1e811bd66fc810b0e1e1c34676806d0dee1bd20cecaab03ea18542514127833a042c20188b50f220afc15d81271bf233b4919839120f2135c9158226916b042c0ce840305aa049c6fc86f704bd1bd68868d84844f3d8c5328f4e823b04741df419d8dea24ac0ce839100620bb490e867d21da1d820ceca6b0dea0e4403682ed024e00c40858ced0ec208f432788b50b6a089c3ae8275030243540ce86f2916b1bd453588b4833b06240ce88830eb929ae6fc80f09257042c37a878f0f2216d408c88b59bf22e3c176812719da35e4113892b1e4d089e6fc8b8f072200c41ee8173116a1d846708b5d09aa089c7b18a6586823cda37ac2ed024e00c408587050e161bd41c883dd19de2acc90e867d063a264c3a8828102f2422412346f582161c340938df919da35e437a892b82aa2e6237ac12719da1bdc0368d70863b0f742cb831d2439049e085870f0dde0e1c37a83ff0576049c0e883a514ca49ea37ac03105da0f746fc810b171e1bbc495870f0dea0e1c39a806d14d6069445a80a304fe33845ae84d5021e3f047918c8d0fbe0c443ff8d5f16d9068679c833f1e5502661c6809881cf37cc0d080e69c2f10140c4876f07c23a6a6fcc1b9006136166768d719a3e36141e48d709b0f359463c411d86b604726b8cd1f19821f961f387e4904f00444134d5383e634f6008800f01d934866a489b89a2723cc70b856c84bf097c68f4d0981e23382677c6830db21df2670cb8f09aa2d747a74cdb81d226e2661c2430482023c32a4caf872248ea652c31306223dd2647c18b0ede))) (q (q (ReplayFast.packedGroup 6 0xa8408487730eda03d423a847b0d220a346df40f58bf600d407a8422845f000c11084bb03fa15a42ab866f045e128c2308e5f08f234c2117c2a10006086c71d8109044239e4746861f2366449a053c0a70542000c10e821b045e393c71d8e85021246cc8ac422f8006088473c40a78006088473c80030442086c10e82a10c3e3a340fe81cb014e12ec3b98771045e042411b86150be6393c23088d8846f394c09c8e94845f000c10d8e3a814f15a425d85570cde128c30f87730ee208bc23c80a71b3e17cc2308a02845f392c7328e371cda042409cc74523ad029e2b484bb0aae19bc25185c70b9a00d423c842310ca21ac43c88ad0fae229433a81390c8a029c0c3c74f1cad029e36086c3014d04e68ed8e40814f155c2b28501195901e63b8876f0c6e0d8439740039c4207f46d280a70d56228c40e836b02721894001822f0ee21db403c8187046e0c9a03cc0790bf239ac02e863903fe1d0c73646398c4a18fa2fcc7710eda061e19486f50e62061a2e4c5fb089643c20c3c453117901e63b8876d00f208dc19486f50e62114c32240798c4a1dc43b6807906521ab437a40798c4a061c5518e85087e01e20c3c187087e2ebc73e41878c360ef41d585570aca46e44598505052a061a228c7a118d10c9e73a84510c8108de2fc8e84814f000c1178e3b014e017486b8e80814f04e4053829b1d31061e1938aaa8273000c11b8e78800704e473c8e4f0466000c325862f0c5a0ee41d983650abe159474485171389000e0e5860f04660a84727800303fa1dcc3b88e8d0be6397c01a87390ee21dbc31c85c9030e38ea31cce211d1218ac40e836b22011726392816d0e4d0a860fe8da4830f194c46c413983fa369409c8e5f030e112c2fd80351c42190c454836b0541061e3a58e4e827307f46d281fd0c76092409c83391cf904e62fb8e4f03fa18ec1248e8d0c3e000c71085c91d1218cc7408639114622a4355836b030e376c0358453095a30bc6fa8dbf04fe025c09c463988a62eba2e4c73b0faa18aa150c453220108d61508c728007000c72741ed88fe108a001c235046639e411a81ed0b920ce431c8e290bee114c001463986721cec31185c900ba18ac40e86ab06d6228c3af8845061218e40ff8e668c730ce4555827f1b8e114c61740038c461cec31f800300ba22ea001c8a906d6228c3f58dfd0686143c00143398ee61db419c45c9846607f46d38d9d1b32432c35588a3103622441a0873b0c4a18fc2e4870286730a0434541ff889644f20f6c23504660ee41d9836303fa07b474687391d661dc43b78e030672369c6ce8dab1b420cfc39385fb0e6207fa19cce031c420cfc19c91071cf10ce63b8876f1036207419c836b000601fc28680350e5e39c20f6ce2103da18cc74441ed83fa3acc11a823307720ecc1b1863903da0cfc70141ed8abe159428c861f226e1aac45182330ede07b4394475f8bee18fa0f6c73103fa39e474081ed0a43114c6d2423587720ecc1b181fd077a157c3b6876f0aca072c124860f046a1d7c325862d059e14844e68e591c5a391c7038e97067e0a8462d8c5d0f32317a4e6c3b307720d8c72789c5877a0ecc167876f1c76388474083410542316c62a86f918bd1d7e0e583b907660d8c0fe82490c1e08d43b987711d1a17cc1dc83b306c61ce43af86531c9e38842af85650a42380c3b7833f13b227344ea86f91d111d7e2af85650a420ee41d983630ede27145048a170dfe3964716833f1c0d1ce672f84491b4908d63b987710abe1dbc317872f24c217ca0fec21f046208d40ba81fd07720ecc1b183bd0ee2157c3b785650a321cbc31982cf1c9e38ec7108e031d020cfc1508c588d5b1cc431f41fd82ea1ab40fe8235043e08e42af85650a423a7c1dc83b306c610fc6ff91b91c9e38847018e890e720cfc2878ca919d637d427f875e8e731ce43a78e589bff111c72f46ad847239e20fec239043e08c411a81fd1c823a2c3558e511c4e1ab40ba8e048d5b1dcc3b78063232e0cfc86b861f03f61ab474841fd9d161aac11a8231043e1dcc3b78dff02ea386c3128e0300c6465c86581fd21ae395472c829b1d35386e10f8e209bff386c3558e33220e05d46ff4e8b914608d410f82391d1639e2746c7730ee2072c20a861b0be51ab614d86ac9d173a2c7468e9f2072397a74fc6251c413a6e31986a49d331dbc3544e8d8ee61dc40e584150c3617cc31991571cb21ce43224e8b9c9e3a043a781ec9cd717ec2fc8e6c9cc746e426791c29cb709a45a04e4380d2011c10f809086430c848ea46438c4a190a077c3eb07860bd420680ef10a90fde2d683f70a2a1a6c40391c483cf1dbc0f34e3d8cba2ee431786589c630f6c2c4921a83bb181c0ee4ca187ae41246a486a692e313cc6504817862613cc5db42e5902e0b924b7c97112e60dc44b748c188b62302457c47f007622bc89046b580821ad2364c04109de0c4c36491a69773193c3268bb917b138763ce8d4297732ee43a8864d0c12193c7188e1d179e14945f2870d1c852ee6307864f177229ac5f14bb98c9e2ee4326864f17b2398c3a8860d0a0e1d5432686090c9e38c470e8bcf1c7a396c5e283710eee402422481791d91396e3278bcf0ea219343048e311cb6387271ec64f179e1d4432686091c6238f470e4e638ea21934304864f1c6238745e78be30d8e) (ReplayFast.packedGroup 6 0xc933861b0ee21db405391c9065203d439886eb025a016c058412d8006029c07a800124ce0ca422a80b081eb03d4000800324ce029c19491c91d1a1dc41d5855f0eda0ee42b2812d058204e45f18be50a4601b455341398e22145a096c76d0ede1b8c5f48bf70f362fd207ac0010006499c0538e630dc62fbc000800324ce029c194874d1c9d02c63a687491ca1029e0008003014e186c0fe85570aca1414731876d0ede082a053c003014e46e422a8e790006029c8dc84550002393c058876317dd02c63a28186814f0004001926707560ee48d2405b80b6197201dc6e30ec5001e25d855f0aae17140008be717c2131c5544003807601cc00184bb014e001c0008e5f0162118407a8e7d144e36fc23d8bd481eb397c0588003097600ec0398461014e001c000847917a902c601d8e5f006a000c25d80a7000e072c30780b11cfa17fc23c842310ca22b407a8261027103d672f8003016239f423c803b006a001c2ff842310c21aac307840f00021dcc3b881cb23ca463400b85f30c5e18c407a8e891c423a1431583291c9d00ee00184bb014e0ef41d581cb0076183c72f8da5155a07b40588e7d052a11e40968e811a8a0a040be412d8ee61dc409641ed8076369455682611cbe183c00184bb014e001c00081cb045e370473e8dbf0bfe11e40f68865115a04e63b987710cf23a04096c62d144a17ca01dc003097600046d28e79008e00ec6df8a0700d23a7c096403b8076011c00184bb014e000413f8f1b140d04b60018ba51cbd00ee0018e5f1cf202c473e8479008e12ec053800700020ee42b281cb1c7604b46df81391c42218c4bb8ddb00ca00ea09cc001000e000c72f8e79016239f471d812d1b7e12ec053806902723a0411b823502fb12bc6ed413980022334146412d8bf622bc57b812d1d0223346ed412d9d3e2e92058c0030976029c110405da392140201dc09720fa00ac09981750245000e02e8e750076001c3b987710aae1db42b281cb1cbe39e420785ff0c1e000c8d680b11bea1424742851f09ea218407a82a10be503d630f862d0c5e18c47408e891c42198435781c52081000e00083b30772393c07a812d0c5e18c43248e891c420d9439e8002825b183c00087730ee2072c09c40f58c1e001c00087730ee2072c07a89750be503d672783b3077218bc3188e8903fe388202ece5f1cea03d400380010aae159402e8e4f0e9e1914452887910a637d48e48e850a0204b202ec0b1007617dc0038da51d0a017443c88a50e8618f43118e9f04523a2207ac0730c76001c000846317b102c600087710eda086a02ece5f000e0b1c742851f02fa37d201dce5f1cfa00045138dbf0076017473c80b11d02001c89588a510f22ae423a82208163000407a8da515fa09845138dbf0076017473c83391c76001c11084751572219443c9097114a02c46ed88cd1d3e40e207ac001144e36fc01d805d1cf20ce471d80070ee61dbc08180f522563a04110924908ea388455c8f2f123d03d60008a271b7e001c4da405d867238ec0008a271b7e185400387730ee2072c07a8da5020601747108631121e17ca02ec1030ee61dbc02e891f0f9a1aac86b8dfb1d0103d671d800700020ef41d9804708b62ec48918e2101ea3a02150c77714a10a363b983bd07661dbc35186a90c6a0b32140c065046f011c83e81b91fbd08d623c8d44845f1dcc3b6861505021a42026c985009a2fba110c7730eda38aa0f6c03b03d9087634d8bf2843718648e48329230a1bca105cbeb17a62f343cd8bd083ff0d945da41fd80a246aa09cc9850be504b62778be281eb0b3c11a404d8c9217ca003c007087e01348dc8738814f00042b48557094a289c251404d814e01340008051028a49f2053c04d087e000432e80070002016c933873880b7155c2b28990809b39e429080078002011c003927d24ce37fc73c40078766001c032855f00ce06dc034801f0ee60ef43b883b90396376c7108e0300b639e4307804d0be60b3471d862f053e0db4744834718a62adc06d8b6080b7001c0338e0300d238840328ddb0002157c1d983b900b606dc1b7833f06c62a7c5aa80db1781016e21f85570aca37fc72791b9058e2472026c00700d2019421f8001077a0ecc30788a105ae0bba003c43f00021e2a001c341178d00060008003044207f46d284531cf10006001821d04420a847278e79000e000430c81391d09000600380010006088473c821b043a0a840268abb1d0101363b987711f1a38ec727840b11dd001e001821b0542088473c821d1c9e00040fe87710eda029c0038c05009a191445288a910f20dac2e4805b09d2380c37981731d0a13d46fa404d8ee21db439887450dea3a12003c2a10006086c71d81031b7e013407e8ddb0002088473c85fb006a07d485d909d061206440cd84751bea108c433886b21261f5c096800703fd029e1508003043638ec0818dbf009a03f46ed8001044239e42fd821d1c9e00d430c81e31d0a42743a2847520ea191202dc05b03fd000672f80a70542000c10e821b0442157c1dc85651d1a0814104820b0c6e393c73c8e3b1cea3a2439d85170c8a22a41b58001185e03f46df8ddb092e433c04b90b902461a72053c2a10006087410d82211c9e39e471d8109014e397c74686371d121cec8eb40a78006029c30c822f1cfa088473c821b1c76)) (q (ReplayFast.packedGroup 6 0x46d4400880519ea1fd43f18d9b021e33cc25d82a08a8320ac41787f5100e065c2a081ae8e871684646473d815242a492746fb9c1a338a08dc73d182e1e8c67a89d10f5233cc6848b7507c21eac67886b719ce2acc366921d0c22165c3b68189034a046c66e861f0e16148c67487390d2a1a8419c8c588237339c23a86fb0d1a198c332878f0ada1c3408d473d8f4633d44e887a919e634245ba83e10f5633c435b8ce7243a2acc308867d0e0621f424e840319ba316423580e30df613f239dc6e31f2d1ce62da878e8df71ce45ba85b30b6e1bec676473999c611ac2bc8599030a1cec67685b10b5e33d467487670e711cee39d8cf50b6a1bea39dc7a319a51ce626d884d1002082c565470987b61dfa381c3df13a21bd467687ab19e21adc16a8ce70df7148c67446f58b6216243c9832b21690a2e8dc84aa84f709ec14583be8d832f3c5f9879d17e11ab61a1833f1fa11a8e7cc83411f111a764e48a2f1462254449682a913791a4607389028d17022c043802a8d131dfc2a885590f26419c24e467597ce2f3c3d48bf08c870f7c4b68ce1211619f42af432b8c66422c331832a8c831c3c4d5463f8c5a439231ec88301661bca097c70f025d0036823800d064918e62d7914689231cac24887248c57013c250843d0c2e1e0a00bc0171615188e00b8cda8693005c1a442a5802e0a920b1c01702c5187e00b8b228bf7005c6f945f9802e49ba074c01701d1079e00b81e68be7005c73045f1802e378a2f6c0171be117a600b88aa893b005c24e45e3802e30222edc0171549173600b87088b97005c85245c9802e494a2e3c017241115a600b8faa89a3005c268432b802e0caa2afc0170be500ae00b802a8aaf16d4386878e803f011c00f4521809210da28fc6251951142617580908a0318c41168f42895f1dc43b7862f0e49128e2ea872488f7005c14a8291012e42f21d3c3b5074e0cba193c055157a46448c441ed9772196200bc01703da0c9a23cc5b10f1d11861ff90b488470ef4211444b87560ef4000828e884700041484419a0ae06ba193c9f50f5629d20f6c32703da261220bc3df2115105620282d48777145423580e3097e47f21dcc3f514c50db626a845e86c300048c5433985b60b06127823781c63a1a11ad0eb240908be85d8f0a842b0f840d241ff8e561e4a0edc59321a5072617a83730df60d32053c38d03be0cd200bc01701ce241a026c66d10ea1fca014c6e31b5100963fe8942803f08e40f94017921e076c00b85890eda105c20c8236802f00a419384cf144a28e40ed876d003e005c01280ed12be036c0e4818920ee36b40558936805300a450780a70bb6105422f85e3011e195c39885f10bd2176c2f6804c83b707fc0ed876f0052007c00b8025141e28e449b890f042a133c0e48a25018a062c83980ab0b96257a10ac90f03b624dc2d88017004a17142c38a25018a02ac2608f1283b706242c581da83ff29ec540879d13e9029e20a832708c605fc19385e90bb6105422e84cf042a08bc0e4876d0d12170c0ed8001077a0eac1dc85ed004a39f453d81ff052e43ec053832f0de61d8c11a8a74845f062449b4215882a0c9c22e85c308c6133c01485e90bb6007c0128191129a0b043b681c903160ea4470800521161a341718261011e25ec46d893f0b96062c20a80ab045e375c10a8dcc85831054193845d099e118c0128191129a17a42ed868914f60b040e483ab077a000414b81ff06c2371a160c415064e11742678463004a06444a68a7b0bd2176c34485bb003e005c2f683b707520eec0028e7b02fe07fc14b823102f207cc05382c10e620ce41b0ca250156243a19cc4151b76370c3028dae864f00a450742c78b5e145a150c589228108de0c58236846b1e64540422f943a036c4a741ff944a19cc4d141878b5e1462058cffb1f6a09b477f402993ea061c21f801f002e02440c3817f0051029e20a841922b900a61178187082a029c8028e4d1c9e05d40e481791eee13c40588529005102c6058853503fe08d2058c415148a02c452a42998c02396a11ac41514ce298429780b11499029e20a874d08160a840538ff9088e3fba053c43f002e08c414c8235088e3f0c7ed817502f23e8c7be833f014e0c444234235882a3efc80d8fd502ea05e47ce82351ef10a862f185db118208e420a8fef1f6a05d47ca81791ee20454046831122fe446a117c1870542111c2209025045e08f411f8ff708164032150c187087e007c00b8091058e105411e823f05420b5e2058fee858f105480d844d20310a8620a9004851b1624140c5af0b8908de2d9856c846b441c4188868845f061c21f801f002e02420ffc52913ea29743d181ff1501088622984492035077602081dc830f10fc0c341ff8b6a07fa0c3c1870442135a014c029120d08a62238ed88443061c20a87390442368c0e44221830e105439c8def0393105c20c85c30b8215b20c3c187082a072210dc44b1dad072676784411dad061e2248186838f071c0e487b88417036c47841ff883201120fec0ab23e107b620a8653011e118a0edc76f0b6223ca0c3c415089e40620bec4f5084d04e601f8607116a109a096c5d50bbe1a3207aca6512e502c626e91992401029e188803d03b60234300901b05d240b2003c5b109ad000600380011ce9016e6bb80039aea1e7468a40018002) (q (ReplayFast.packedGroup 6 0x7342f781d103960cd43ae80c506ca2acc0e088e303c21cbc35186a50a1a270418e83179fd63ecc18b8f6e863b32940e681cb1f5a3e047db831d1ecd0d964f8889106ca2a22351c9b1133e0b6c4f8434790ce0d1c3518f90868f0d1c3568fca90cf3fb43568f9890c7218c136826b1f71218e77d82691e0521661b28a7689db17ac2f2879309da1e3a365c2e1133d04460e681d113f6248c4a490470fe61ffc4f18e0d24060f941b189c2818b031453b811113e2242c42c81a705b20b7c4d886cb06c921660de895a822327040de895b022227c2406c90b01b226c2088c3eb079e0d94320890b0222216451a434d8dfe0d32365c403050515e617a8c2281df0b7c07744ed88061a9a1b2c79d14f90d0e2c285c4818b06fc062415d899e1712062c1bd12b6031448540ed802a008c061887d0d95031600e8023037a03b44e08343116a0d941f583c3002a031443e80c30af213b4496891b02ba38322bcc01d004606f407683eb0bd617942ee81cd002a073c2f781d10d6e098c4068d8b074605cc1b18dd10e5e16c485a86a705a60b6420688550ffe383451a44ed802a009c0a484ed01b628bc4cb812b01523bba276cee71e3e02a4095899c818b007401181bd01da27041a188b506ca005401380c51176052451083eb0786061445e857910c624b443385ab1c1a11ac6ea84ed1e3d218e1f583c3115e218c4e789a9132d22f649889cf145d22ee2f585dd0d6e098c1ef868c916b0e444c048af87d6215442b87ff0fea38341578a1890c70fac1e181cf039648441ef828f0db60b64206885510ae1ffc3fa8e0d240a28ba1b2c1bd06ca0e444b9436591d6248c00a801d004603b44f180db06ca21f406289df01563b9a1b2c8eb1246005401180c3131e02a4773434386de27040e681cb06860d941d186b712a625241b88947127a142c4ab852512961a7604790f886cb1a741b7894906e2251c49e81d1039a0d941b18175039a072c12388b50ea2484234ec641128e0dc44a4434393820d0c32088ae86870dbc34e89c10eda005401381cb004622ec1a1921110fa0f7c36d80c520ce05244f88371119a218c45e80ab126522f60e681d1138e28ac1b188a582963bc2431cdaf062236ca1a1c8bb039a073c43188a50b5a0fe446c8923131e270c1e680a9117a1fcc3ff88cb1de223c44c58343019e315c4d248d9914a0f0c1b8898d124202a445e87f30ffe082c4e448bd86de005445e8193024a2032452c9ff06e2275a431c01511760dbc0e681d106c60d940b98175101a22d400a802301860dbc17888d9114a25cc4b3886312fa0b840958eec91b316242f585e50bba0074011865922ce1dec076868d099e03ea45ac01d004603b445a48bb86de073400a81d111d6244c1b883eb0b5a23a41b1814b02e606b440688cc916b17ac2f281cd039e29944ee82ec8d3b27041d186b7116a0f942c488e10b8a0a842cc869d11d622ec5fd89e28d3b27041b8858907461dfc35b83e506de073446688d9035a06bc3fe814b1302291c34e83fb06d224cc3a8857d10b60bb443e88ef11b628842358a3491df244c7068a3e8d3b1a7406d88e891c30e8c35b85ef004e22d4273858921160ec43b685eb004617042b6848908e5236e0c287670b5a153c26d8a5891b322f432083fb1266481452988fd131626ba466c8010fea291c9028932916b0e8c35b836f039a142c45e87f30ffe22d245ec8bb06e2248490289ca9177248c90289e6916b07341b7850b07ca22d41b888eb1c1a278a45ac8e91c1a2722285c16d0a1522be088837113e122ae36d903e901b162413186db0a0e1d8c282880d22a522960e681cb048e2462451c5b51a4522860c4876d07c2419a423c311108e21a2448c7a30f3a29a2433c92d01b6245a432c3a306c5218e4b380a91231218643089fb0f4a27da430c7a90f562a0a422c371186520c62f680f28bc71c7439c439f86e20e7a07dc0fb191231e475481031dd50b4e16985e3059920be2af862d08b9006600c800f018920ae01486fd14d51bee2c284292136158c281457b8eca15ec426454199a61ea43d38ced022233c2026c04d0c410a2e2d184c50971044608d8b1d19a60f1c1458ce90b622dd42d383eb15961bec400880510061ffc2a087f50f8a1f0c42a8ce7055e161466e85c50976133c6718cd901b643742a1854b0972065434a8125246e1e3c62c86f705be1444206803702960dbc0884541851633a4565811b163a16c440087f5055e33742c385c5099e149466c428b8b621c348e982d508060f941d883a30e7220ac565875d0ec218b4353828b0b0a383a145c11b163a339c2be862d0c16334c5ba83c718b2338c41c86a70a2a273c2a085e70cd2200466e87f50b0e0d440cb81950b8a1bcc0518125099e0a2c3fd482b98b22dd456580d919a60b7c08d8b1d071e0e440bd8177193e0bbc86a80f119ce04ac78e47cd93a2190c2e487cd19e11c0e12e8d1e8237338c38181bf19da334c08d84c715951c0e0df8ced19a6028c4158b7507d61c0c5658ce30fb3383426387d88e0706fc6768cd30f461ea467a8cf315960b7c1708c59182e100c381482b837e33b466989d10f461ea467a8d0919e51f361bb8c9e8f171c2c3508d5e8ebf052c0d4474b8c1642423a2c71d0e2e157a2a0ccd305be305c1278b7501b20fa41e28b1d015215040e08ce30a2a) (ReplayFast.packedGroup 6 0x179444e82590da20732396cb9b1ace036c57146f58b121bb4845877b07460f6c30b872d23a11bb624a892a8d4716044614691a3ea0c92345c50f1f35190e93386e32371188e1d6906886cb0a7c03081fa802b00541b244d9802a136230fc015106117f600a868a8bf700543a245f9802a20ba195c015065517b600a86428bb7005437a447b802a11ea00bc015002d173600a86228b97005468942a5802a0a920b1c01502c5172600a861e8b8f00542fd455f802a17e2074c01501d113b600a85ec89a300542fe449d802a127225ec0150bb50d2600a85cc863b005425e427b802a172a0ffc0150b9107c600a85c683c3005446341d1802a22520e7c01509a1073600a855e8057005401541cb84f607c20cfd0f30efd044634d82c081d70e3c19740c589e600f442e401581d622bc07586a3002a260437681cd039603140e8916b09d9009e1ed86f080470f0c0cf401d815e42bc45f401581d629dc4f887a90d2207fc08884030ede03ac00a81cf003a008c35180c50692009c4f8411183fe22d417680eb05de1a8c0f080c507ae13b418e812502e622ac47581bf022122d607588af8d2229dc3d489f083ff03ac0ff46a38d4627c2455c1bf004d03ae075890a91431004113486182f2085242fc1e322f50d8603480470c320d8242ec115133521663168c028f0315742ad8781169248b241fcbb924d1123e0c485b509ba123c196480d8b1e19e23f2c3e1171d19e630586090ef50ede1e183b68347068c87e4347898e0d1a13dc00104f505f601f817c888717dc33c421b8886086a140c5850501142e1c4850a8f9b163c45547b18b0a47da3bac23d223d0ef61d783bc8847046c58e401f8c1e007a1d5c3ab08451af633f8de68d5b0004708425187a20942173c3ef05cd0d161f783448bfb1db4881433d90ba0cf21cbc5a321e90d5e1cb8356876f0f9c58242ff876e0bfa2f8c3c30fc917be3048bec86170e5c18545eb8b4643721e9c3d3182917963048c928bbb0f7c66843bd877a17c226cc5b5013a1c0c3a243658b6a1d143c94305860a1af21a7c2dd11210a1609f8a6c844f1db43ba420788060efa0ffc85913e107862f585e50bba17bc53b89f10f521a8c74981d1871a03120cfc3eb069e36da07ac37105ea081a076c0ab112103ae3d880f507be03b418e887d033e100c34888af01d6028c4f8895b136206d616f889081d703d443e83df063a03b40cf81c10d2222bc559840301d617740e785ef03960a3c10a82ef02f205ec09f813d16021bc4329875109b207340ff87cd044d067e07a83df063a03b445081c081eb03b400a802301ea028c061819f11420f940e8828503c21ec418e81b4850b0bb400a802301ea030c45080ed08061ab407341b592fe24f43ec897881d7007401181b501d503d6076869101ea131c51a41d185b2078458840f5933e074414280f508022284499428581ea17ac2f286a7019a1ab20e8c9f101ea03b42fe87a303a217ac2f282ed0d4e0784066898683a30b8492787f3107e2dcc067876d039a073c0e88401059a419c1ed82f1050a1ab44e091d306f21bdc0a5885f13a10d1e16e80dd16e503d607681c1042a04f40b9817b02f222840738365101a078407a81ff8d5a0ffc08d40f5839a0cec1a386ad08061e3407a896f1b1207fc4b5480d81da039c45082ed08061ab23e6c80d12b51ec63d886ad8d5a27c23d8c0ed0d210a9e2d087b085070f3431041ff85be0a9c79d40ed837e27c40ff8283124e22f445a85b103fe48dc14182bf080624cc1e380ed11761db40de8a7112b6267c51a83eb0152383406d880710ba36b4206906706ee0f6c4e04283917a22d40ff8403037a0a0a0ffc1bd117a1f3443e82ed03fe26023e6c8611b1222f449983c7116a03b445d85890eda17ac2f281cf03a229c44ad8a21101a0abc0558dad1dca1fd4176885707be10343bf83bf06ea0ffc3e648cda1c60aba45ece31018922ee0e781cb05b20d941ef828e916b29f43d08a70915f132c51048918e86036482b44ed83a2072c1eb832e804f1a8c01388590b5e1c34276486782e61472013c0270d4521861f583e9037a2512013c8590b6224cc53b81bd018a009c00e91d902e20e3c43083d710ce060409290470fe61ffc4e8895b1216480c51a486786ca01cc4ad890b133e28d406d919c90c3072c0e8832f024a411c3f987ff13a2256c6db8a5884cb060c42a885710961fd41328aa090b70b6c206431d83160c72376c1e112151b2e1f48a9a83c307841c881fe8d5b1e8c53e46a58152064a351ca770f4e29c218ec76f080a419a0ffc1e107160c740f0836f0bca17bc0bb86a30d4a27dc4db89c312460bd408589e70d5a07044f7879f13fe10142dc920103fd1ab64e189b713ee06f44a481c91ba227aa352c01500461a8c0618933133e0b840548efe8d4706fc35180e70f5629c2351c1e1063a06e40df817b0bba00542f7802313ee26dc4e189ef129207244f586a30dda1bc41f08597243a0cb486c81a48d472acc430431d870a078218bc0d91e8d07862f285dd039a072c0f08cc2842b165c10a41e190b6194c53281cd02f205d41b281e1062e276c18e8369068e270a18ec1cb0ea21c3419a89eb018a14a4348431783960c743a8870f066a27444e08371062d07860f08751063a0d964f886cb12150c760e68369068e27420f0c5eb0bca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1321e9c2dd049e0f4a428c587099e4502421d0370649208682b88f08fcb0f9c62a478385be0fa41278c0713511c863d48d1a8e0f38d4248462b87ce2dc22fcc66f00390a7640088030f72210c14e45cf87be176a2dec01309cd0bf6319876d21de26e4650889905fa48ba216c42d08bd153e19585168a6b16d426e858f0eda1dec84586e507460ea400a925b2169014e02988db10a112f62c781cf0ef5014e4f988510f46014c1f383eb14fe274c6fb895c80a721443d18a7f00a6214416a8403136610544ae85bf113a28da029c05310a2296c2918a4880a721443d18a7f10a2014c31586b704c60f7c33789a1097a362c41f849d0cf628dc5d58a22897b0e444c144a18e221c1c0e6448f86de1032240c66f04c510be2c7877f0ef60e94340867b09da187c7f185c68827138c7d044118ede42d446e83a309a215b4207c66521150e7617a837302150e66341878286db0e3c3ae405380a62142158c50f2045014e0298934817b1b8c737405380a602f40dc88b911b102f647687a300a7014c0dc8a01122a290426388c680a723841588a7907c2014c47a8e171566487447780bd087a12541cc85c90c921c2c3b081fd82fe119205ec5a1030a48743378ab30d7e103c20984111cba16f42df884f203221b443f8481017a085409284f7149102f60c2849b11e60e7450d4053817a07f41f080530732128410a41fd83fa103c1b641fd817a07f426b436d8b7e406205ec4bd0b6a07f405e843d06da3214559921d0aae1b6433184d50bf10db620784bd017a10f472e88e30a1a07f42e7842f0372123c2d083eb0a9e052c28e87210e3a0db40478f4302fe05e47ea900519523de225ec5b509ca058428c40bd817a1c34196851c817b16d429a832d0a3214742b180bc865b05ac05b819b82e6085205ec76d031216d42cb856d09c61c7428984bd017a1f9424b846303360cb48b4818107161bc23f2c215027a1bc434086171c8914d604380b710c102f622f8465085645a4378813d24c502de05b80bd0055123e47d8954885f27e429889e8865b182c30487e485632384158924b13fa24440dc88d712c50ac647082b1065a23843cf82b0865b1e8c4fc42b1856229cc29588e88563123c0dc832d085e0ac40b58161005614d454387ab140114d626e813f0b2206243b785b50ada026c10a8a850f5627f2247c32d181e185c09f88210a6a2a142478a8690430cb46078617027e284450a848f842a123c41042b1827e164415888fd140228b448a84cb118d23f62da920091f714c44b048f591ea297c2988a4291eb14ac2918a4a91e7240429188fe91df2564291895480a7014c8a592150fc9128625087e4891f1db424788eb827e0852474c7ab13d918ae53c81fd0c561ea4482462b8f5218aa472c4050f65238e2b88573143d23863d489f291af0fac51e84c711ad21460fe885091bf0b8401148db93e61eac53948b9898e28da315c1fd01cd10f61f085970c5608540298083087a184c3f2485181ce24121cec413082222e406d85ab073a21420fec1fd13e523664ae890d146e0fe445c4503a24a19520fec1fd141a06f44ae8503146d22ee34a86f708f1140e45d890c84f709ec01584330a0522ee26288ba91af258c45c8a3c918f259452088bb87d622e606d88b8886b10d449586170ef5227607188b890bb0ec41d485da909b100c2ed41fd837a07f44ae45d18b121712258c2fd07022cda0fec1850ba207f447684b10976133c42e89e113ca16ac44e80db134e22e4201839d0bb6231c1f089248963174442681fd054228020fec5d10822217415084bb099e22ec0fe88f511f616ac44e88e5080648e42ed869507c20f7c25888d711be264c43b41fd81b6036450d89ad03fa100c49788bd87c2176a45dc3eb1172286c47d88bb03fb103c20882af0b0207f245cc4110b5642dc0d7485d94fe213642685ad0822217425d84cf143623d406d88b890bb21342d683f90ece061448688bd11b2286c706880110ba06fc2be892891b322f448685d10b5a1d9c0c28413082221f446c88bb133215f48af899491b3243445e81bf0b5a0fe43b381851c1a200442e857d126922f62e888bd0b1217142ad8a49085248b40bc845e917b213448685ad07f2104450d80db1c1a20143e288bd09652136426890c918f104c2088581109e1fcc15789f2917706fc497484d88ea16b420888bd109a28dc45cc4b310f62024478484d81b628da380d1af0905153e0c284130822153c40481ac8ba322ec4f981bf0ba21c042d88765030a104c20888b9109a200448683eb1c1a28da45cc56f0b0615fc2e284cf12511c0645d85d1037e27cc1f5879d0eca06142098411122a24ec2c1884d1002383452045d18b5616b452085a70b5a16ac4f9843f0b7617442e788c70e6214f444288b90e0228cc47d82d50e1a100c08c89ad01b23d82463c7a7147522f651b8a230982243245dca3d030a104c20885ab117616c4545876707f206fc2e08911127227f470683c71002273c3fa884d145215f43c08a4e917706fc488893913fa0fac1e389cf145205762c3815c916b0fac457c3c7139d21468f3885091570ffc2ed489d8b56038c20884bb096621ec4048514912b225406e80d91721225664080db16d106de07481b690bb1044209884c906319ec0e6482f8b121e0a3a2c2eb1311179632581df2076) (ReplayFast.packedGroup 6 0x1d0a38ec867034905be6648d771ab22d3c64c83c3240a132c05582df07d21fe43fa87e310ae043c20680cf06e205bc67a45cd9b1a385c6c7432383160f5c06691d311ca10142e6871d104e41f465082590cc60a5c46d832291ff31a43a18b7e8a6334942988d1491fb154c6d848fb8a8e226247acbb90ec516f6317846486470c8c2de45cd91ca474c0668d65104e1732479c2df176523be1f683e716ed238616f8b0e802f164c00b44bf8b3a11ac25f84b289a3171c26c440f881e1342378c3df0aa6138c3bf86f121152286307865484f3095445041b382ce16dc0c5825508021ecc11381b324ea09e428c41b383661472458c2831a2204ac67e488187460a3a1ccc3df0db20e622bcc3710af11f963f280b900551b5e56c84bf15a9081e3b78255040d04ee1ee802b016a04ec0d240bb8e1a16d42c0816b0176145e2a985168bc31dbc2f090ef075e0a5414b86d70ec11ce62ea85d90bae0c1c45846d784660bba2b4c8d91c89146e0cd85808593036406d8c7c84eb06e438685b50ede0f740c488e10a3609d405d84e309ca02d40d2813b005615a4050811901e21b5c1df82c90a1647522f0c5e1110243222f0c5e10bce43220cdc16b02c202d40cd4717848e470c231413398d614c463140c1937242d2028c1b90e6a16d41ee8189018229b4897813b02661c5c20192370d3e01443c986850bf51c5e39a85b501e21f9447783af0e2e1e3473947178d7a1ce42f185fb0e2e236414b829503c60bba477c793216a48a469048ed85be3252474c7a91aad238e2cb87110bd902ee1ee813d026a02ea470c5532325236e1da8c3091b31a1433f81cc8fcb1f9401548c784aa0bac14748b9898e132c6a248b5990e14c464a421ba04a086c80c489d8c9219340e641b7880206da440c3071a9120d692e86bc8fcb15a489f462b82d618aa05dc1a5016b02d405d46f18d061bc22b9c5710ae63532390c4c70996351a315c16100551606386851c868b0f344e740218b2e00820a8c0db0831032e065814d15be054468d8581172e0fac46388010ffe1fd442a87211af618ac5a183c710fa0d1461c840d132a0ddc6b787e9197d1c861f58e31168e21f465f8c3913520dbc1b88ce9037e2d0c9028d6f0737098c6c5867b0691042e1bb899502161fd41cd88348b0306f406541519a360534065858915be353c6b084c1037e2d0c05582af0b021fe43f18871090a19bc84583df068a043c06d81508c5706fc06545f387be1ada17fcce109390bf606e804c856f1a5430f41d7893a357a097c82307860fa41279283189902ee05d802a8197236406584f681db07540eb85d28197053456f80cb01da2efc68d87ab168635846bd812f068a30e40548b7301b62e5c15b80c9161904be3d58d7b025e18aa076c2ff01da2d0c64582fd18720d1c6b042fd99162d0c43e8d4f055e02ac3fc8d610fc64602076cb2118ca03b460d83471a0d03b66328b2105fe03b443e818b080a03348e98cff0d2a0bf46838ca30b3a03741e6804c856f03348e98b470d2104be67080cd0d22474a07ac009056d032e5df814d0b2e2b7c68d87ab1af6032c010c72f0041032e55986dd197e1b6c6b781b9172e1afc17f8c8b11221d0c0518801042a20ec09280f50a5e33a45f28d3b0ca604ba010c40307c206243b681e50e422acc90e86cd0db204b42e385f30dde032c183802104291c861f08ab3168e172436687208e5f33842f6896d0e43171c3858d5e8d231c142e3462b90fa2d0c5cb8d61116a353a2a3c6830cfa073227bcd1b0f4635fa076cc6516422dec076887d19fd094e68d87ab1af505366be814d15be094c1a244c987f6487a20fc6370e5d0d161a28c3884a7107c390814d15be094c0de8be505b2346c1e48b9707d606fc5a188b9172e100c6b088c7247247444e788010d3e353c3fa849d0d0a078c348441f95be0bfc0a643d3907e12721a2c2e11a350bfe64582df1a3509361e6819681db132c076414d829a35f20d4c0191fbd0536390814d03520934129c89d1a3509362018adf0c8206fc91c91d10d421a7c24e8bb9037a346c31583c9168609342c38851228212ec6b08b97118e34ec06d85ab0ffe00dc42a8221081a07441b78762849b0f246b08b97139e353a041c083030105360a681a99172346a0a6c8db0e421d9456f85b11a360f2444e864119162d0c3f28ce90306160c0a68587228206f425d88c7112a20043ff88c310861fd442a8c39014606542068be5024a0dbc1b882e7197e09341eb81df14d60a5c197848905fd05363208ce90fca322c1e48d4f228a1fe43fa882510ae0f4c2068c3906de0dc465f8be503be29ac6b7814d02a306f45cb414d97ca45143fb88810fe61ffc055858314ae1d9406c8c8d03520d1442190ff0a8e052c0a6815104a613240398181056e34ec092841f1f2e1afc27b48db837e1c8639088d981ce2b7a3f2c3e90fc91c863d487208ba71ef42e947218e42346246bc4c101b62082190c7711bc90146201876f04aa37741758a6d01820f740c48321052e176471a805103e50c860c483dd018229b41df8321052d18ae1f5862a918f35847068b968b7b0f5c63f82ef0529014e2de843a801b014c00642b780a60ada3dfc0530f7d174e02985d2913f014c44f47bd80a61ef2159c053056522e63ce8d7e913b1e9c6bd487f8cde1212430c5ab01b6)) (q (ReplayFast.packedGroup 6 0x2ee2a280bb0e961ea45f881df14d6148c6ba40bb85ee02ea2a2c7a9198d0be60dc8b1285ef1ea462182f703722d3217bc3471ad10a8e2028688828f1b8c0a380a681bf16b43b383f5049e0f2c45f87f30ffe232c4258ef111e20bcc17c82f702960d9c37b87890d321a5c15180de863720ec18d427b8b1a09ea186c3ff0e1e0e240af830c8437086c220844d089e3b4226cd1111b021bca268c63303990c0e2ac856112ae237216dc3af076a0e141b141d5874a219209bc303026e481a06fc24f0796245c16d88f10ce2075407080df0ba510be2d1894a8827104c217867b0d021b4c2e3861e882732bc21784bd0dca1a8430f4211968e1adc36d8263074a0e8c108867b093a07343c8862d0eb10e6e1c48b47073504be3fa8aa1032615140974017802e19ec34084d10bf61b5420940178b262e6465780170dce1a8426c4959a4424302381c69f039d075e2018b4703ae17241d289590b8e1c0c0e649598d9a08420ebc5df0d42075a276c67b0d0213b24abc32b0f2525563ff88a51375216e42d851492a7193c0f1824a92a31bbc38783890abe1d724a7c39120f10bfe44c86dd071e19f417f875c8e5f100c3978551246e1e4c34f82fe924f1374493494d8b8e48da2edc3db0bb5252e0c191ef09b60092282c5850a0925262d1804c928f1a54230494589da26aa1a6c2f506991f2623580dd0982168c3e4493f8dfe211216dc0af234222fa088c2db022124f61108ece866f183c19b420783120f74103493b8e1a11e2463c3d7118d23a64748d0090b740f41e283e910b524e644a8abe926f0b7c57249359172284a1bfc37f22590e9e1ca862084ef09dc1d3468987ae1dbc36e889919c219f434448c783be231a499c30b1899243e4878d0092632484566492f86aa105413a492d964a1eac5a5492b9a161eac6b34929983e1eac62049278b1e497c29a4925988a248e3d18c1e92431e8c573477f8b2e4874096877e923f2dfc3d18b9e923b2e6c3d58b7e9237334c3d58cf0923316ec3cf8af10f56363a3dfc7bf10d5245e45f80af21510eee2d083ba922b060c1a9924c920702b40558b088f7b2a3c45f8ab08d472ce4587869b169d15c62b887bc8c2b0b8435145e5871a17920e5c615039522e644d8902904f209c32e46d791721b5a196c1610659244e304906e86c3087c1b048478e9e211a13ac2751f1d0d560b783548a9f0f0c2a748ef87d623ba3a5c05101951d1612a87448c071d443a5417d8c0605f2132c3d104c903be1b880ee8c7b185c31e433d878a0cf2488c03d13351cf61e8873c8d931d1c364490f8f5635523bfc3db03fe1dfa486c01d169d1ed6051841b0f69242e3d58c94920f02b416e9180920b12045d5490398d20b7460f489b83de0b845ff47cf8f9e153c5fc47bd95862a640718ada8f4b1bf444d8290833f1db490e8597033d1c9e24b861c81ab035464a45478e4e14720cfc19f0a8d126612c849881ab1e9464b40d181aa03443de49018c56060247dc60924e5238e232845f0c1a2f6a1b2ce451b090b9614f833f05ca0d92393c4e30e4d236e0ef83a720a10c1627183049163154428c43058e360c12450c249114209022b8c8b101b215c2458cb9301ba2daa43fc76308ba1e6c232484f89420a943ae48379c1620dc2778f5301ee3c2241bcf0501ee3d2a413c71103d91e6e0248c8e8e5b1354841471d8baa45b22e6c5670b991bc606e8b8c8bc712843b04295852a185414745e1910649aa2e6c565174e0efa2b8c0db1905153e1e783cd165113ae1f582df104d014602884eb0a372b3427ec7ab15c513ae0288323159a21f43d18ad515ce16d420a92410e1a2a5c55f8ad90dae0db623580e309f90c8e56680bb8f522b92028c0bb10fa05bc02882759202066e3d587a91b1905be3cd87a30f523642028c5bb082a02ec02881c0817702ec26e816f03361e7c48085b507be163c29a877f0cfa073c2a785e2833705bc05d84dd0be61e6c2da804482df02ec26e87ab0f461ea40b787211b1e36343b785b50b1e14d42ee867d0d062e6c00a85fb0762100c2b68895106e359a0b7c7a90f4602ec2f9851b1b2102ee0b7853102de02ec3cd819b03cf44cc36e88fb0e220db20cdc16f0176066c5b38d151a02342c6538d29164a16742358767030622c405587f30ff2213c43881b389d61ed20cdc16f01761e6c471819b0a3902ee2dd8415038202ec0d988db19f506ce16a83b10746155c38692410e6a16d4739827502ee05843b080b50c9217820b7c8b90f561e8c3d4816f1ace35cc6aa8d8f1b1a11ac2b8876f0e6a33c41f381b3229a17345a583c7139e2e6c0c580cd03ce0c8a2e6cd8d229a363c2da8d670b9a48743968b9b0cfa17ec27e41b38e6a33c41ef85b51ace11ac6b98cc50de206cc5a582af01560e7c3fc86bf0ae721c443f877c83671dbc6b381891c2e165c559872d173615b4928840f09f905be3d487a30a3615cc6b58d591b2205bc36e8899156619bc5a78fc9055d05be3d487a30a3636441ef8d591ad615cc66483c302de2e7c1f58e0d139e20045a7886f11c6165c90e866f090a028c38e416f8f46146c3d48d91037206cc0b7451b8f5216ec2da841524821c340e0851b112a22e44748d69173a11ac27e49019a4a1e94693479b9a521e6c69348db8a5e34523cfcd290f3e34922e6c5cd082a07946c848279c46) (ReplayFast.packedGroup 6 0x9d4079887d121e132c2958d25192a06d405188eb0f3d03ce07989350b7609d413e8191123a146c6928023046e246a079c5bb04ea09f490e891d0a361eac0e4892911fe31a466982a7100a03641fa890f105a13b40f3869501e503b62bb851b1a4a24ac49484c701b6257a06bc91d030a146c3d58cd3125223fc3ad8c6881a70fbc17a83cd0306493c054824f05ba1fcc3fc8cb5105220942a687690ed6079c155826f019e034c06b81c503f20de4076814b022d08de6b38c41192a2d2c12782a705ba2acc90e8d55046e184433d82b692cf2b741ce8aca92cb145456c495d879a0c240e992671bf225724b1c7610ec6186424e47918a1a1e424b0c52318c51e463c88523077a0d1c58f495f85c2230a275c37109d5250e2f891e312851f262cd83c307d20b7c4af84c701ba250c4b08347049e1f2458b49619822013457f49438b360dc44a1848092bf257c2918cde92bf0b7c1b884810be2215c0a587f506f2033c3c18c27055e2c0a4a1c7cb10a922fe3868760897f145440287c5097d12061e19234836722fc3fc88710ffa02bc68581b31756120468a41b39a52342c3b381b3128525769058d108ce3143438387a30ce125365a787a3164923e665387ab198900a6201802914d63a3c47c861b129915162a28ca692b734543d58d7292af334c3d48cf2929734543d48d74927b14a467d49238a1a08a21b3c42315d22114589420986ce0da41d282090b9112fe07184be923324646b482c1192d24663d48c690582342a48bcc1f0f52310a1aac5bb06aa24362a08cf292172c943d48b4c92071d9462648dd801e42aa07acdb702aa06141e1802306e20bd407a48cb8d2e329a3adc3f50eb522d66bb812b1991130e09284bb098649c46ba812b198d130e6b484c31a811e4668385231a0911c63d08ca6802b44c434f801482d70fc41f58cd482c31dbc2da84dd114605840b5847104f51a5e34b891885fb0bf448c420d879a08320cfc3dd033d103e2ae840e8bf324648c1430387d61e4214ec3a9060509e60c58278803b0c2400e4121824217e20cdc0b9033503d61f7829c805f00bc07a410b878e042a0cfc189033d103e2aa840e882310443c7486581b60a2a183c16102da0c1a425c17b042920ee10985568f3f148c2958d728f2f0e8c557479187f20fd4637415f8ab648da09bc15f026d1d6e17a8c6683630bd41b981b08e430e240b4818088e3063c23846d18292063489c46778f2e19da333c55f019916de722909e88e316342b6847104f5059e06585b702ce48022d0c0cd1c12198c1314559870a48f22a3c75b22261e3a203c1e503810ef660c8523183508a65ca8523172d085e114821687771b441dd42298c6e1472110c93d044208a21ddc6e10b8e0332102c2050c9609221a9c55324250bce1708bac85cf0b44166862d0779094e2a385188497096c89f41ef8ca6092a0f3c2dd2181007606a80bb04a6079c27b8d1b0f5235f40ed889903ca353c3378b43003a0bfc61c41e783de0b9c0f3816f11d2155c34a82f30f520eec6b442f38776342a0f3c1ef05ce0fd41c791330eda0f6c36e90d31132079c93a881515661d8c2ac856f0cde04b420389250c1207341278667077e0bcc1a987a3121a35621a9c1851a0234a459280af0ece0f441a9819685cf0e3c48f82e709f907be34b81db0aae1a5427e85a10f5201440f78d690582310a2d0c69703b613f42ab869500a224d468582c1183d13f65bf87a917390b9e36e881484a7035405d82530b7607040288929049e24d4176891d0b42061448c873502361c8427e83c5191a036427582e70e7b03c46e947218b7609d43f4853081ab035462746bb8a461d2a06ac6bb01a91bfe0ef8a6a8d771ea463440d5817616ec0e080d503ca0bdc63640d581aa1fa445a42fb82da1c8c28e40bb85f602ec63442118b72062c10842fb85f602ec65345f98d760c1a17dc2fb017617e439e87e90e7a051439085bb0dfe1b8c05386748dff0f5c37f473d8e421c1e34480ca85f702ec383400d85f60032390c0510e0f06e45928d0b159a0d1c60f46ff880a062c06691d3137218cc12c87068da71a6c68546998dfe334a34bc16f0b260bf22fcc0bb0f3e02ec69485f900a2032c0b787e90d13148c68a45f98d1224d40b78923113217e4566468983722c922e9c2dd0ba517e6127866f0e7908462c98211168e03348e9849d222242c217ed0d302dd095e2cd859d1ac1066e12b913e8177066c05d890a85f3131c640419b8176066c17c87a30f5633345638e17019a32e458a86950b3a03741e38347009a303443e8cb285f3066c05d87ab0f52332a0cdc0bb09fa066c05d82f90e961fa43d585231ae50be616f819b07b602ec2dd81b90f560a8c064872105da135448789031e010a8e13889188337066c05dc0bb0bf20be456282a312410be62fc80bb05f2313c151868885f31d2c34b82f90b360f1c3d18cc9019a21f465b869505fa32c234bc74b05461e8c3f486718a4635da2fcc671157e19c405d8ac503722a3c1ed8ab1124209c444c85f915a919c605d8671189e1a5c06587e90a46321a34bc4150d131e8c64c4671817619c417c80bb0ce2302c1a38cb68ce30e3c0dc86dd0f46434c44c85930ce2187c5a74671a1a6164c44c866f0f461b741c782df0ba6311430fca050199174e127873c817702ec17bc7a9192d))) (q (q (ReplayFast.packedGroup 6 0x82601885bb0bf20e440b7839b0412078c38a852309ed081e0dc894c827718c41b4411b806216ec2fc816f1a3a0f84559921d0d6e18440f181f902361e8c103843d0a5e04ec67d4207806216ec2fc839102de1adc33d85c90c961a24103411b806216ec2fc81f902de34741f086b703c604fc694811b087a14bc6a1813b811e1cb208dc391243a2acc30883e10cf61724325813b0236237c103c5e3019507e60188bf30f462f3a0f1c0311a2a1e8c6bb413f806224c209dc64b01ad048690190ad19ad03ce1b8848081af0e241a48760806300c406b85bb01e64904397802103ae032c06486d709aa045c7898b2d166a02a4616411d819e078a08bcad915622a3c56a8bab0cde148c1318adc81e7035c08b84150196033434a91d30dee37dc0188e17080a16e40c580f3027e1dbc1848e090b4204ec33586d7023a226c15587c91286320208bc0f3027e00c406b80d38b7603c444a80d310fa1b5c26a81c10b2e17b438581211e820b7c2058bb307223d3a069c89501e216ec0e080d30b7e045a079c03101ae07e420a80cb0b4203ca0fcca97027e00c406b8ad903f21d2c2f980f283f32afc28a87ff10aa0fa41e189351562103416083710d2a1bbc565413f8062035c184813f1599078e1bc81770ec504fe05a8415019637dc70b8405019a474c2dc818b0ede38242d0866b027e04761ef82271b0e047209fc79112c104ee0668e090cd2474c38590ef0b4210542dc818b0ede164c108877b023e4202090c2ef07222d1208bc2ed126a3d02069d21d07c2135426b8e150b92212c38586490ec102d613e924b0e0e1604028832d107500c601891d301ae033438280b50b8e2ee40698df70372242c2bb870b0e9616ec4ab82f5022e1ea42918d150cce067c1b7817f07222574090852908ca33ea090c4d509ae23646cb411781ae00c46fb895723a6033438280b50b8e2ee406981b90d2a1bdc3a583230b76349c6b484c712860b6433a839103c6254c121917d1c3d02d601881b901a61d2c485854f016a1ea42918d1501ae31a401880cd0d2a474c38585b90316034c3a5859b064616ec70490ef1a1619a406e8529009a33ec47484290b1a20d43e984e1017217f423186530ce902d648585770a9e035c0188df712ae033434a91d30dee034c3a583230612349c64b82df07ce0dc420688570fea09346888283014623a426189431ad100c608b84fd01a61d2c2cd832301ae02d43d483eb1ad2383426380db100a1f1413e803106aa211437b8d5f0d2a12e205ac11709fa034c3a5805101ae0c2468581f912160f74103803106aa04846db880110de1c1c142813f0fba1ed4474403187ba062412a84030dde47643878389061a0c8401885510aba171c05a813b052a0afc05041f99a4e0f3c2ba81171a16035c3c584fd01a61d2c2cd83230a4634544a8835507e236dc0aa89cf100224f46b188e90fea10a4092824d1b2648b405186cf0ad104fe2c887d0822f034c08b84fd0f5231a402885bb1a161c1c25f88e9050a070208bc4fd01a61d2c2cd832301ae349c64b82df0e860364011880512ae1f143778d690d2a131c25c40d38b76045c49780cb019a1a5406b91d30e0a1bdc6fb89170646255c06985c7027e1ea433a839102bf20fc383413f9a4e35a417084c71285034e06b81171bee255c066869523a61bdc48b8323126a04fc3d48c6901a606e4485413f9a4e325c1b885f123c61e0a08bc4fd122e0c8c06b8117055a0d540fc9241019636dc400886f11be349c685893d1bd623a4383813f1b2648b42af815e83f3245c19180d7126a0bdc0a685570d2a08dc0fc42f787e20bd40c28db700462004693890318d10ab606b87350dde032c34a82ad12a20ade291894a855b13f448b89351231045e27e89170646035c485924f0fe61ffc3a1811706aa36dc0a6924103f30bdc634411789fa0c8c48b890b249e1fcc3ff87430152035c39a80cb022e24d449c82f903f10aae60b842318b20d1c671426f8de22d9211bc74301b20fd44ac410f81b6043c75c81aa83f322444218c96833f1a7c2af83d30eb9045e08b895103f2067c49141f98a4630da0cfc6ef0d2a067c2918b3e833f166c2918d9b1aba1fcc26380db0f95045e6218b9d169a493c3f985230ffe35d46db895119e503ce2918adc81af035c2dd82751c2e03cc06588e5019e146c496874b079a033434a85b903161dbc494924f01521fcc3fc88750fc624ac263859d009a12dc087890f08d20b84648853081e703cc2cd85bb04ea035c70b892d079a146c0668695080a474c2dc876f061224ac08b887d07be0954487811d019e013208bc51b1256131c2dd827501ae385c4968577019a1a548e986f7125214ac69282e11186250c0678a6f123503ce2dd827501ae03cc2ee858f0f3d03ce2dd827501ae385c49680cd0d2a146c49a8929249e1fcc414852b192a3494069824f07d2246c6f682ac81af16ec13a827d1566487430880d7080603cc00a80ca81e714ac06b840304fa16ec13a8bef01e624a412a8a9d033d03ce295851b123a34941f580d7125642b43ff885517de16ec13a827d243a0b844d487d900460dbc05180ad12360854487820102e613b41b440d784fa064448e851b01e6032c3a5873501ae349464a8423078613aa06bc93505da247428d87ab01ae31a406c873c81e709f448e851b0b76) (ReplayFast.packedGroup 6 0x150c926824d1815095e5628ca703722c4c10385b104ba20043fa82af196245940dc8b1310021fd41578cb110061f0c40287c5040e16c42678cb71956036c12b869508f2118437b8c9f02aa0e5a12ecac5036e329a12bc8050f8a219465b424d8be608de3ce8cc6803b00743024229803a1eb2113c01d0a6d085600e85388427007429e4211803a1eba104c01d0a7d081e00e8cc083ff007461d41f9803a30f20f4c01d1aa1079600e8ad083c70f4435241db803a06f466041b9803a06fc66041b7a15a32da0afcd411c3a33ea0a0cb4d0f4e2d2a09ec15f028204f20b1c7710ee6073201ad0df006a194c5e740dd81ba2bbc0568af481bb02a40558ba8806b19340d888510b62194c21f8bdd176606dc25d845b08aa2f8406e8035037610540668af901961a541e38948806b00745d98be101ba23cc177873101e22d6479e8ea306da00d43a88d8302c506de329864d03622ecc4288bdd11e64504150858b17e22be48a280ab0ff21f8c8c08be0836306c40d941b58b1217b20d9c40323a106c63489238834b0e8c8c3419f8c1e08e432c41898722067a0b7c79d169d047608e8d2482cf125c8e34165926e2b020b1c2df062d057e6c68d250f3a363a0a3c0db036105063d387991a5104fe5f887a7179d04f66c887a11a4d04ce24d8726823b0b84620411b85c2043a036c01d00d901fe21f807e822f1e745cf40ed85be0fa471190be81d306fc073c0d301ab007407340d3803a2b8205ec69b1ad102ee3698c68816b0abc65840a19592036c66f4051810a1c82026c3d703be2a7446c917a806309bc54a402985c22d7a010cadd05c230da00ec5bb006200840b785f9003a07947178ca6803b00c401085bb0bf205bc00e87a3124238bc4a68697113215dc1e38d590cde188405587f910e212146b5401d80620074010891f017610040b7876d0b7617e465382fd0dba22642a88555071e00a4670827904aa07a40a08301036e03a41698163050e0282014c021164a00c44658d0102de16ec2fc8ca7113219bc4928bab1a15008600e8031004200a40268e1703ca2dba026c021003a06e427e402180a202d401081db11321b7417f838f0c3e02d402880210dba0e3c40a87e9003a08a2010c0b500a2008400e803102362c4c5b783c70176474c066841503ae1c1434a8257196e32c42e3804d17721b6408e40b580a20074018854509fa02ec8e980cd07760e3c38288f50b8d0146010801d006216ec28d827511f2247449683db017603341518577078e24ac34f86a1121e18840ff80ab0ae61fe2010c021003a06e45bf4029803a16ec13a8e171239008601080bd005201443f480b524821cbc1de40b58052008401880bb016902f65928029004201448698551113219bc13081db0dba2b3401885d301aa0e3c2019241246e151c747815f0b8d01460188ca68053008400e80310b7615145bf80bb125e04ca010c01d006216ec13a88f9123a24b41ed87e901760334138869f0d42243c0ff877d0cde342c5d58050803b00c42dd81a7003a05bc2fc8021080e38ba010c031003a329c2dd85f902de079489d401d8b7e03b40d385bb0042101c0698117004203b405e890b003a490401482b70195007601880d5003a06d429180a316fa252a05ec0bd11d2034c1f587a9022e0f1c095c9cf1ad1034e01080ed034e16ec2038117004202f407688e91a3a04fc01885bb01aa007415389170a4634540a386748043045c07681a700621514095813d16260084069413d806202f40958cb107d6045c1e389cf196d04ae018854501da069c05a4117817a03b4191811b03ca1b7417f838f102a045c06540bd81da04ac0ed8323017a1ea41f58d1d07b244bc2ca813d122e069417080a30fb235a205ec12b01da076c1918031017a0f648978595027a245c0d280a302c902f609580ed03b6242c0b389170e96148c2948d15017a33ea0b3c12b01da076c1918031015205961a780d5027f4904099c0290e0d04ae07681a7006215140eb811b01a602d2076c51b01da131c49540ed8b7609d401888f90fd203b4487813312b604fc496812b0d7624a209fc3eb0a360f1c4e7892a826703b42dd8275006223e43f48d1d025601464948051063104ae2dd8275006223e455986d5243a062448783db0a360984153877f042604b406a825d226212446af40ed8a3600c447c85bb04ea21f409587ab07d624a417080ed125a04f410a80a30fb224aa095c5bb04ea00c447c83db06a219bc43e87e90a3624a4099892d027a0854051834f02560352099c5d3026604ae00b831882372b14018c0310236249402884f702de16ec2fc85f30a46078a08dc0310236247c10381f9027e00c408d891f079616ec2fc816f030615dc92787f7107a08443b387a30b3e059466982f507e624541278c69036600c466982f50b7617e40b381e3025614bc67d8cef0d7e0c7c01885bb0bf2059c0f1852f19f60e44329876111aa05bc5a382090cf61a742f1841e82cf00c42dd85f902de1b6c0b38cef1279082620080310b7617e41c8816f04c6078c297852319f6032c047869d0f660ae40f741658422167c3d1818303f200c408d891f0b7617e40b7816507fa08240d9c1b31a01084609f924f0fea215c0fc80310236247c2dd85f902de34a417080f319ea05941fe82091ab2132c30a80cf237613dc6b589050ce1)) (q (ReplayFast.packedGroup 6 0x103442a87ff03d206f45c4800d215a35120bdc1e90af248141cf8d570fea1afc42b9211185a466c00640ef85b207a4718838f1aae003417082df185a31ec5ee81df07ae0954147903b014619bc3ce88c91ab21afc0d888f50365037e6808b35039205ec0f481ad016a037c5c480ef001a353c16f893f18f62f746ac8189247106b61c781ac83930dbc1b880b5035b2f7439d882a82f70f9c1e3840d10aa05ec6a780df01de2e220bdc7ff03d236dc05740ef83d200342c284dd11ce02d40888d570eca1e746ac9241114631ec0a580ee822337440b987cc81bf06f40f440d39a0233746aa80d3016a1e9c6ab81e9037a2e243d081c91ab206e46a740d39a0235543f480c18f4e355a057c1bd171102662d883af04aa096406091d0801b003454b81bd01a50036566809915ce00343d08ae2801b02bc57280e9151e02645738767159a0fac00680d301be2b2c1b8834d15be04446e88add073e1afc09d9211156104ee1b882f5041a15f4128826501e504460578ae5001a026457380df15962b341b8834d15be03a454785ad07d6052c0b981ad0f9a20044df8adc81bf02bc57280e9151e0264573800d030a24241c4811115ba1adc2f9839b074a0e8c5588ad50f7a037c3f98aa9157e1ffc4528b3c82230e2406980af15ca16240748a8f01322b9c00692050fe61ffc77888f10296033c0708ab11552044455f923d040209e459e411181322b9c566811115b103861c485ed0732177c389813b01ad02be04c8ae70f3a2b3204ccacd001a034c2d8809915be02bc571864124821c340df8acb151e0dc4070817b15ca0a148a38adc82f7034c16a83a324822afc2d885890ba2422c1cc84bb03d902be04c8adf159a003406980e9151e1e9c57287350372259a04cc0d30b622b3400680e9151e026457187a706ee07242938ae515962b742c481f11356118438f871915620384209869f0b8e2b5406484bd039e19e430980af0a0e05ec78340e195622b341438abe813303a454780d30b6200343208acb108a0aa437b8add0f2606cc1d18abf0d6e03d43b28ae4801b2b340068ae7054602d2006c00d15c62b3407080d3016a2b3404c85b1001a2b8c2c483db109a422c37486e711562afc56e8acb0a4e0dd456f85c5097607b4558828790b62b620f6c0d30b6221f433e8ad50bf60db456c40e18f4e2b9204ccacd01a602d404c8ae5001a1e9c57140998b121c22006c0b5030a034c7188ae5159a0f240df838f151e160c3ce8ae70c822b2c14388010fea0c941558adf0b4e0ab43ae87630e16003401a81ec801b034c05a81bf1c622b94547838f030a2b341e485830f3a2b9c3208acb050e20043fa832505562b7c2d382ad032a049440383eb0eca242404c81b1157e029c7cb8ab115a6093c19e85250f72038400642ad918a034c7188ae50d7e1b8c3bc8add09b615ec23b8ad510a2149456942ab81a638c457281bf151e160c56683c9071e1e74573864115960a1c40087f5032a0494920893b05aa205445f8abf0d2a0eb41d186e1006a18b4197865903be2b6419c8ab0854f1b8c6b842a381a61e743d08ae51c622b8a143cacd1b6e2b7c3d38ae32482259455f42858af21e9c3ce8cf519e210542a04275871a1d82138cebd08923fba137d1e12159097626785d083ff07fc12e81bd16bd097660f83eb01d22c1c1e38c390b4e07fc558826f182e19041c48271188a0bc4176825d07f608043ce80b51886162413a87f30ffe37840d6827d819e052c2ac836304f30e94195862284eb1884902827884df0f1c2d381ff1b6e0554400880510061fd43e287c30c4230b42c3826f188a450442884bb184a30d406d84b911760e5a137c1ff127e1e7413780b484e32ac460f83eb03fe19041c48c4504e2310c71880b5175a09d440087f5240a0a0c13ccc37073630b213ac5a71bc2262c0d680cf248a2ffa138c79d183d09760ff8e31188609c412e8c1684e307fc7188c4307d6169c0aa8d63024a1e7404c81b1188909be7188c4284bb190455a4257822640d40c9424d87ea03644ac90be846f15842b3818f0c561462103c71d21c9076e22c8049087500763a7801c836f13cc488411b888e214c83f8226816b02d40ed8b6e816b329c10381b7197e046c6628237198e02d465d81b90f4233220dcc4dd0b121db42d7885d0a6a249c2b686650bf6451a05ac207046e331c2c4811b198a06dc65f85af158a06e45898ca7078e0fac2be824d19921cd464f83750b8a12ec12b8c4f05be036420688c310ae302c3fa887d0169095e10381b7197e16bc11b8cc70b1206e45898ca70236093466485c5097615f45628403196e173c06d895f181509362388cc4846f046c66287a7194d046e10381b7197e2b140dc8b13194e0f1c1f5825d10021ffc3fa8855055e32c408d8cc7049a3324920893b02c2313c26c82df091e205208dc207036e32fc5628ca703722c4c12e88010fea0abc6588cb70b5616bc2c385c5097621f411b8c0b029602a408d424d8f3a329a11bc2071ba221f465d8995181506de5628ca7036e095c6648ac5194e06e458988010fea0abc658824d181621f411b424d994e0fac12b8cc90f42331456281b9162620043fa8cb701b6169c05482e1132a106465d84bb040e2b1465381b9162620043fa82af1962161c12b85c5196e036c40287c519920f1c3c08cab0bd6) (q (ReplayFast.packedGroup 6 0x34fc026804502be04a401782af0ff21f8c0558d3f05be46043d38d3482bf057c0f2816103e2350a0b0c2af0ff21f8c055804d02be0b0463b833102c10b060178d3f009a07941ff85db016a12346398c2506ee1b2a137c3c707ce00bc69f837501b20b7c20688570fea075e157804481b30134639402f805e0bdc597804d03ca0adc3208cd9091a31cc5698045055e1fd442b80f3195638c406c402f85ee079415b804d005e31ca0b0d1811a6d04a63d38c74809b07940df8b2f04de35040f282b70806176c65582b70252075c69f804d001a05841f5837713520b0442a426f801a09bc25d8161009a0b84054884301b634ca137c161009a09bc00682f7165e366c3f982c18ffe42b4699426f83ca0adc1508d4082530adc20181e502c20fac02683c504de00340228d41117a04a2137c26f0afe0112137c161009a003402280ad0ce609bc69942b782be350a0b0c1e5037a2e1a026c2f5170e057c6a18c25001a07942d884030b9e42d43c986950dee350469987a701b642b42d58d3f100a490432087050f8a032c66c866d108a01145ec804d0169057e0b0878502bd058616083c503ca0adc612887d02c10b060f282d305820bd417b8b2f03ca16241f6887d184a2b4c8318b87015216b469990ad01b6200420c87f50976064c4ca82a9024a11f469c42f7837e079217ac1bd03c90b4e0b082c18f4234fa15ec75d0bc21d8215bcd3f0f4233ea156c0ab008905860de8b8702c20032154c55322a507a68a785fc82c301140748e31016a0f0c1f58129965e273c69940e3837e2cba06cc1bd037e00bc5988b2f0c8233640228d3307de2e1c052c9cf001900be06c864119b216c45978587228212ec0de8161016a00bc6998d41184a2e1c3b280e2805f34cc1c1829b1a82003450581e9170e210c28a85ab014a20041dc87f5208e2f6401781df025229ac69c416187060dc424088570fea481469c8161029a0e0c0118b8681b32cbc71882a10c8233640de80d90552312c5b1848d18c203cc011885701961fd40dc920518e10aae16f8dc881b30a6c71880b519f612340de864119b20dc424088570fea481406c8a93159e008c08880ca81b3190466c83710902215c3fa920510aa1ffc1f781bd025e0ab401180d90556032a156cb85242e2d6a155c75f0b010aa60eb84d281c7145440380e3030a0cf419c894719b10a8e69f87a71a81079606a81e484db0764136880f115a110a143d0430c2e0744059846f08710a163ea910684cb02d41328d8d0d8e35ca097c183078602a4097427d88d6130424141c181d2070213cc5d90945099636186c51ae906b63b681ac823713c408d42598d0220c2128c04921c1087615e843700920602106cd6903db1e746b541e99a6631cc0718b86839f15742e241c98d0a0722069c0d3179d072621590c282f705ec227844d1db106b63b7813c82f73b5c2299024822f2ecc10e8be0817702ec69440ef8d164052076c3a31855038663183f516f1037e08b8b9c81a72fc43d38bee81832e6c057c7a71739011606f80b51a0201146a780c1015e05ec66e40af83d200340228d4f0182340405781e901be02d40df8b3517ba0f9c7188d570b060e3c1e38db70b4e05544008d630fea2314092924d064a30b405181df014e056c3fd40c19a0235543d08d5901a607a406f80b507fe176c0604045801a34040228d5501c21e846ac40e19aaa07a406f80b5037e2cd468083c7096233741f383750f4e355c1ed81bd109a2e2463d82df039d01160f485af01be02d41c780e11ab222fc01a84d3008a154c8a040e183d2037c07780b481bf0c2468080b503d200340df8b3501c2353c0e481bd17120fac0f68d5501be2f741068d4b240a1fcc3ff90bf1bc231ec06780ed0e8a06b2106c1e90c8235641288c7b05be0832128c0ed0be606b2106c76707d6060c3ce898b1aae20042f98823185a02a449941ed81c2353c0f481c9037a2e242d383eb001a06fc59a87a10f4e35646ab81f1054230b425d8d4501520b840a841c981c2353c66e837101be3554069c0d30a4e352a070c1e9015e07240708d5506ee00341e183eb039f103442a87ff1c1a35120e4c0e11aaa07a400682e105be30b463d81c91ab2100c2e780c083931e846aa40e181be0dc40708cdc835b30b41e381e9032202a417080c9037a2e245ee838703d216243208d5901be062440087f5240a064c6a5831506220c3c36d8f0304663bea0c4c20107f63bc413e88f081db07a432080ed1ab105ee0f486411ab203be71880ed8f3a355a070c1e9035a07a43208d5901c202d47188d570f3a3402070c16d03d216bc38a90d51a96142c0de8b890c82356490287f30ffe23c40f481bd17122f741008c7b01b2003206fc1e901de02d40c48d570b1206f45c48d0107d6037c08881bf1a962cd4006920502f61fd466e885702da26a407040df81be33741c480ec81bf07a40df8b351a9e06f45c480ef016a037c1548d4a81db340407780b5078607a40c48d57037a2e246a7800d01da31ec0df8b3507d616243208d590392352c90287f30fea1ffc42b8ef11352052c070c0e1185907260f486411ab20fac35b85f3074a30b44d4885512aa2f720c4c0ef016a07a468081890c8206fc66e8b3501be05ec6a541ad837e2cd20c4cd010f3a3562077c1e9037e2cd468081e9078e06f45c483eb01de) (ReplayFast.packedGroup 6 0x3e40f58bdf1a7a081c140825517c60b640f78267005e13c42778eaf1dc605248e4904e84cf3b440818f1083df0a7416a8ece83d70cf475282d51d5504ce11480d5003603e402e82d9007205fc82e82070502134c12a85871ee60eb41d183b3080606942e08179051e0a54343867f091249dc721856d06660b4435986eb23da0c843b040f981f20b6410384d3092a0a4a07cc2d9157a499c5519191050102761038293064e0a0202ec133003601740f580fd0139017602e8133003603547a185010c6e18e40ba80cb04ce0cc407c836880bb0174269409d83d6040c774405d826603542c2801b05b2081c1408255059a21f41d18403051e07bc02e809c83df158c06a85850036134c25582070d0e1b020f5ce9d01f23a9a026cbcb15e62d5c5e88bbd17920f54026413381aa081c140813307be1adc426806a8267081c00d80d504520b642698d3d20ba02740a28133052646541b24133840e0a0434286c1036207bc3509238813b081c140825505b216dc8ae86850cfe156c26f81cd0d82100c3508f870139006e06a81bf04520ce400d81a880d72f3c5f987a117dd006e19c82291a7a0ce411480d506ea3f7c00d80f1072e06fc85d806b0706126c1a886a10d3e16c416582d90756122c12a8587036638f41cc856d01d607ac1eb828902660e4c0c084fb21cd0e4e3a9839283d70eac14881eb0e710e66114823701962f145ac81551c010d4636083df06a10e5e11480d5037e0e0c24d833921763f7c00d80f104aa0b643cb85e908060d443604383867203540df90bb0b0e21f42e285b10d810dd6021849e867303540df8229067205fc0218833012200641ba834d07050e3668680db17010e0e03380691eae0b4c7938f351e9a0cfc5e043779eb20a2c7ab43758086024403482d9092e0a041a6825505a23dcc20191ed06d33d5416a8f5886730ce41aac22906990d3e68580db16fd0d365f080db16b10ce606a81bf06723a9a1a3c29d1eb10ce608482d9040e0a047ab8339067b00bc7aa433984aa125c3d28019074647fa19bcf1506630b54786432da3722d7446e824083f3026c0fc404f809e125c83e42f58d721c92179c8ed1a490a064798bce845306f4073420785e62f3a0fcc48b08e5070e14080e6825b207c44740b181620adc1198eba81633afc0178ff080470cbc75e802f1fde1834011875520dd008e0178fef05ea02c424a86ed2002039c31c81bd025a216432e8ffd08f20e2c1c2878719f234b45d08ccd00462a42096c39121ca081c2f9812c816340040178fef236218347da81c305263fec058860103f21d5c7ff86af0eee0e448918ffd0c4e19843c3889f11a208a20fcd00110b207e47fe84790f0e312217ac2f5047e0cb41978ebd0e6218bc0178c031fdd0cbe7fb82b71d790bd60bf82f5219a18bc196c73720010bd617a860d0cb63ffc399900085eb0bd4017873f1fe90bd639f8ec282b305641094193841241fc17a40ff820a03fc73f81928553039c154818686571304006432985a60032191cabd22b6289c84743218d62134218fc63303a10c668568b3a862f1a0430c877a861b0b447b9878d20d90c065a7879d16990bfe2a98186821b02ac06d84c1021a1f7c3f087ff0fea0bf61d38e0c85f3143c77a4227887e089a109c43f04250bde21f842485eb10fc2104209887e082216ec43f0c8900be224802e85ab111c017407780ee00ba169c4c5005d0b06299802e857b111401742b7889e00ba155c52d005d0a9e292802e853b114c017428b889a00ba087c5ab021d04861058120850b1894142424d85ba093205ec0bd1b2109d61c8869c84e315ac20741db8c1a076a0e0c3b1053901b6718806c82170b8408540eb82c6172a01ac1c105aa0ec41d19241127603ac2da870d04e209d414580350c5a20e4353908b1b0219a4891839105790a2e386876102ee160213ac5b50e1a145a138c1c10e1a18e2119c441005d070620a81c082bf12e42a484b481d701b4386886705aa0ec41d183ad248224ec2da870d046603ac2c388510b8a00bc0af838d04ea0cbc41c85e5047205ec49a827082bf1c3416a83ad074624ec153838f0ec103ae386924105aa0eb41d18233075e24ec71880eb02be0a9c3ac87610dc20a2c825903b12690a9e01a862d0cb21b8419b415f8e1a490416a83ad074608cc075893b1c6219041c6827502be179449a423385de0e3413a8233065d03ae16a83a3075a03ac15382d507460eb449d870d23860a2c60e8761006a18b432c8239054709c4017428b871a0ca43ac8035239d009e84580270ef509be01a80e684d73e54287900084d3161c1498e630951099e7d1850f206108864708b2480770e3401d421b851600ba0f8c58501cd07be01786550441079610d8467005d05ee00086fd2372121c64841618ca6258c0f7415f8bde412a058c0b102be3be41348f1682bf099c1358fc4825f11940bd802e82530884017406d80da0032071c41d005f00bc67d40d981562ff2026c3f1139d00be0f281bf009a00bc151404d965e0adc071802f1a7e01340f2887d025e032c06c83e9091a2b4c61281291002215c85f89a9170e0ddc20285db016904be0268c7301c621f4155802f1a7e0adc39a8cd906ea01346288b2f078e103442b8ad30253038c43e8c250fea04bc4ca80b50fd234e2071c1e501c600341378cd9005e))))) (q (q (q (ReplayFast.packedGroup 6 0x17d4032809f0046018401680cb1c4a11846c0829b05560a9c6b9850702e63acc7de81fb103221e480280718082109a030c0230baa00643278651013e019426b82890c1618342eb85d906761cac016c02d0e7e3b2c017900a805b135c3d8800709a6161c03081f91ae601c40168f4b09de3d4a038c76f0316474c111837880c320dc6b9402d9ace036c5cd40238baa00640fb864f0ca2027c450806509ae001c304860b22c2008c26982030c1e18340168335018e42d43c98d8105d601840b9837e80c302c409285d50bb21cac0b981f700e2061c2728e45014602dc03040b181a23b7a030c74d00c2044c3f087f501621ddc76d40b1988e078c5a840618e9a072401787771f3a0cfc67b402d8c12194426b84d30c9e182c306860f0032008c8b0876f03ee019404f85d51142001c05882eb080606cc91c82b5019e1cd4065833b053611d410185f5037a03a458d87cf005a13a42838365024a05cc0518eb303f6206440d88791e6214ec03082ab06f6034412b814081a300bc810406180c201dc08982570fbe1ffc3a0837b06322baa030c427234e3efa016c4d722c20f8c269858701960cec2eb85d909ce046403081fb1032207401681f90ada0994741402d9e6201840fb81c5095644fc2b583bf06b601c4015802d024603dc0dd80d1029e3bcc8d38ef682473cc474e80950566048c0a781bb854e2e52091ceb503b23ac208cc33d1d4d033e2ea85d90e561ec40de80e907c617340c38307077e033c19e8d94819f033c05a837306e20e32067cb7501b6028458c8c131936333c0858ce481631dbc2c385d70baa17641768d81033611e423090b50e5603b43d880e903f202fc3688900813f0194328802309a6193c2eb87751e7e027c7048894813f1834327877503ee182420180b1059a0ed412d808501d202240bc8175018600ac722812280cb194426b81f7000e182426985870032183c3068119216a360415f82c5048245c40de809e804707dc01186510c12182c00c860f05b20904306864f00ca033c12f81bb1b01019626b84d30b0e0194114809e819f0b6412f82d105e5027e7ef809f0955008e0fb864f019e008c17981bb85b2182432780b10239008e0fb80230376033c32882d909ae1824305916103ba36040588c430f4e307a0eec29f019e0b640fb82d1192e1e9c63441bb819e006430782d90482194426b86090c16193c170823b05a203f4835882f080607741668dc504b602d41308d271a161b0c06d886316fe06ec4b440238ca2006430784d308ea135c30686090c16008c170822a8477098445c422b9a16036c0de8b7e83bb098408e4023a06640742778fc520220c4c0ee401981ce006430686090c16193c8b09021203a1ddc39f8d8c803319440178023047e183c304860b0bea3adc76f8edb00820a6427788130f6e109c00c80e683d740640178ed68047183c11d823f0ca2008a058c0fd10bd01ee179800c803311d4115823b047e080c30786090ca2134c7e0828f04c223ec03d880b0d5602c40f58d8110be0f7407e8019037a3f7a058c60d016107ae76b81eb17463f62147c47509a61824813847f08ea134c78980e901910a2623c81b31b0107f60fe8d748407182430586510c9e080c194826684e7050459242679ace1e9c685420381ce45841948d6883fb35cc3d38d1483d70af481441e58d0210c418b86e5101a18720e7c20d1a150726017901c83530f1c1e28b06834b154c0b688b082930b5481641458566080a09ac6b1092504ce12c916082073fe416a8fee81fb0e8c88540fb85ba084444988a681ab47ac06c401b9ec2143c7934011820603540df8229002203ec00d406b8fe2085a00dc01101fa022c043806b01aa06fc11482d9040e0a04099825505a247fc18686330746100c859829120d607cc09a87e5003501ae0a280d5050206cc0354145828a08a406a81bf01f600420a2c0d5050206cc1038011020603f40bf86c10ec219240da4103802203540df8229020606a469e809710a2042406140fd81fa0d54753413381aa06fc140820700220b64099806b04aa100c71f8f7311c504ce00880d5045204cc428801a8267004409981450c9207f20a2c1330c921eea099c20701aa06d4360410990fa1b0207ec0fd02123d5a081c0d50022040c16c8207050207240998bcf17e21e9c5f781b10d8104ce12a82730d0e4642081c22901aa06fc00d40fb899e006a02ec66f01b1006e5e78045178a2be45ac8be107ce22ba008c05d00360b6400880fb02063924097410385b2006c02e82070022040c1408255059e0eb41d18403034a0a3c0a281e50f4a04cc343813c828b0a04103825505b2006c02e801101f6040c16783a3051e0a540d282290cba43940a2871d00da354a0a2c28105b2081c12a801b00ba004408182cf075a0e8c147865d026603542c381cf211d04ce93391b90c8605141c78332820704bc47d912280230a04103805d003608a416c8011020604cc16581a50c7e0d341bb413385b2081c140825520ba3dca008c2551c8601a48fd828f01220e8c008894080bb04cc02e410384aa0b441678629110103e6017829d1e21017611480d5037e006c07c805d17c60524140820701aa0b6432e8e3d11f606c489182a70196147408181eb09e205cc75641eb9daa07ac7694103820607be0178f0c83d71e1c5f94149869a) (ReplayFast.packedGroup 6 0x3a4039850d00d2021c04580a108ba088c0be80c1021a13c408d803f044e221c43c87e705ee17d43038fa31f86447418481f2821b3df4286874f0426221444687eb115221247b58f65042e0cec93a810d02ad03060bc8f790142406c0be80690142022c0438175030e159c28e807d02fe14343a78213110e3cc443480c11f7e085c1af917706b2083c1b081cb0e6a49d414f813c82fb01a4050845d044605d403e817f02f203a411480730a1a403c3a4817d24ea02047bb811b018105f65cd810d801a01146b3810d15f502860ba8069030e154c11f845b044101a60ba851d00fa209c034406b80d60a2c0c7406ba04a08cc80d406982ea05e409c80cf0a3a0c3403e817f04521434034800f00d6417405040698a1a024424f806901430da405080c1a036401410f8f9c814313c416a8fa3201e2e54050833f1fb501f60ba817f02f21434047830508ea030403e818b02fa1d243a6900e80fb11d4286873100fa05f609c817d203640147ce8215043f147c7ea4215844a390c16b837d1f7d05f601f84f105aa3e8c8078215110e221443c8f310d56109c04688971f86087c7ed41399ef20b547be407d8e62147418684750a1a08f411c822d0ea20cd403e8f771ef23dfc7b58f690d6a3d9203ec139202613cc10a888710f23cc40be807d1f7504e6129824b09e204e47e3425384a63e4c7c18f9f08160c4c4b8425384a63f5c0628fae84a7018c19f91050fda3efc8108f3100f9092e18a84f51975031e60f80a9164903060428089011e0c1c193802b060a125c11f831d02f60ba424384bb03ba033c0ba817f02f203a4114807305e6076c21d90430baa1d8c3bd825301821f94134850901e103063b1833501820b6449a80c7049645f414a40c18182349413980b519a60e7468a40c1818200341f580b5187e0bfa198c23f04410c9e0ba80e6863317dc8028f9d050a3f52182c307011e134a0c7c2d5203104ae0ee818f20c1035611f8305008a00340958d0b0256035433780e9164a0bf606c886d10e61ffc3fe82fc851b011400684c11a1504ae06a812b01d20034146804502820fac1e389cf1ace1e9c6b440d5801a0c8418c82290cde03a41938b8315da2e2c5c980d5055d0c9e095822905120c8e0608b7e864308fc1824319845208fc165878501bd04ae114823f059600d406f8319001a00d411f82cb01d204ac5a98d2f07d60f1c6b689cf060a356a095c319047e0b2c693823f0596003418c8321044207741fc83c702560112190c319047e0b2c0748b4c86330034074831906421e7459283f9047e0f541108d0b03ba273c02243218632003401a823f01d208840ee832107920fac0228b4f139e35aa190c0351a510c6601a823f05960c5e11480de861b1374169430782ea0aa2182c1dd04410bfe6b38d5d16720e74671418d8c162ee43ae40e7831a039a05bc0b701cd00b601680e68047008c07342fba11a039a179cdd101cd0b7619180e6830f061c07342d3a2ba039a134c26901cd0b468ad80e6859f1414073415d82ba039a166c34301cd044608880e6851b0a3407341b98372039a12ec25d01cd026604c80e68597174407341b18362039a0dac1b501cd06ce0d980e6858f173c07342c588f2039a15fc8ab01cd0af642680e6856b1bd407342a1a282039a14fd16101cd0a668e880e6852b48e407342938df6039a148c64101cd0a3e31c80e685130a8407342659af2039a12cce6301cd095e4d580e68487484407342418f2a039a11fc5af01cd08ee2d880e6845716cc0734223899e039a110c5c501cd080e2e180e683f7170407341f98b16039a0fbc58901cd07762c380e683b30a7416a8eba83a3039c23086631289072620180b0837f0b1c07341bd802a04f206fc0df16fd04a62318128800f19740038654802b100c00a41bb853a3fe20d2d1bf11e105461698150831b13940c3416582ca0b7c64b416f844200320b6c8c902de2c920a4c18f031a00aa099c2070019033e0a484d70292033c93a816d0e6a0c1428e87230265062e068851c8267134c099813c8293039c2d781a50b89048e15b82331d9d046627987da81a31974003906e819f039c0b685af2402033c93a816d01a20e041c291bd24a2433428e81d102510346067927502da06048a5812901a2244c28e40d18b5e182c28e85190e36180c2a98026819f49d40b682ff0a3a374438d80d1019e19e44898026819f03440b685af02fe14642b1851d0e461c6c6e881bf05fe49d408c825910fa422c01383a50746185c1b190851066490c4dd80ce823305b42d782ff09a61712068c16d1ba249d4349816d0a3a1c6c0d282fb0b5e171493a84d301a2096484640d1896204f2067c93502050196058865d000e100c83780650f1d031e6618007048502de1a981868163140c003865c813f2cb461380a9166501963168d810ca901864458f2c805b161c8a140238c5a197432c91ed17720a2200cc1492039001e1018019000e1824305860f0c1a3f048069027203200b48154007801a194400c860d0c12182c327800709ae45848029021203a1d3489440078ca2001c26984750032183c30686090c1617d4011822d1fa63ec47f08fdd005b1ddc3644023805e02c42778eb7116e3b1a003c64f0ca2001c26b86090c16458409e40078ca2135c14481f7000e182c26984750032183c306864f0bae)) (q (ReplayFast.packedGroup 6 0x13c0bf812e809f05fc02780230252134c24a8497026221f41c882f100a904c6098836f07220e241c782290d8200d406581b3054e1bdc5ca8bb718662f0a098c0230252134c21881b107221b0202ac0550251013e011839105de013c08641198de6139c08c4095812a0032011c7550722008c1628757008e05dc06586c1001a090c05041038206045611d86c08207008c3c786c080ff0f1c03f40ed8476118204acc4505c234a2048cd6b0f42342a046c141164d019e176804880c31db43768435053e00fe243803e804f04bc1018129051e06fc37684e3008e1d84030829f0c2e009a030c0470ec204a4097828f0dda059c01e81fb02f604f414c81b301da24d4176810c808f05dc28e403f9106185c2b680b300a500f673b829d1b450066065812902fe0184114817500d607ec01f803d02720a9c155840b0316143c033818f011a024400c8d251a2a1b8c09b86df016a0c4402382d5179e085418c4047825205fc03082d91f86390c02381f503e60b6c0ea8fdb04c2021423d82e506d1024630881d11a2a02441a48d24812319bc35f80e90bbe4454187800d1a4e2c940b680c70cfe0ab2046c7630a0e345a033cb7f02aa334a01fc179025100f6094817f00c205e401e81390206032c153803e80bf1384169403f8252406c01f8fc3062202344089093223a069201fd01b007e04a472182e30462011c7ed902d05e218a404881c50bfe09fc1b48067066e02540c5847f00bd00f61b780cb0252040c09c82ab05aa00f47df8e4305c608c4023901d0122019c18c403d81960a9c0948869062200f44089093026204540d2c175031503765cd8b7f0f422e7a050c2f1040e09aa04ec223064101fe1ea8d2680b300bc7704055821a0274006401180220032027c281001900ce22f80a0801700341b7838f071203a45e780b5178a2be41e190548013012431d810d025e088c094800900aa499c005838f22e61d8a005c0490c7604a4097800904b2499c3f480d280133ed407480490c760434094812f01ba098475e80330016204c1b5824500fe002402c8eff009e3cfa06ec0e9009218ec086812f0446032406e8efe809306940478048834b00740cf828b1ff101261148049003a12ec0bf819f00e605d40d281f703e20774069887f0439069625d80e9001a2d6457c82210476018c1a686c117e621f40d280a917590126024819f020501260cf801d0976117200ec17f1fca05e40cf80491ee23fbc00e8ff88093012422b8ff68093067c7fb8ff9005a032c0ba819f02060ba47fd85f71c7205e47b8817f1fca38ec155804904d63e540fd82851f9a390c31b8fb5050e06da0cfc1eb0327064c0bf817902ea3dc4135862f01a21d440cf8fb5066a076c18880b483b706dc7c8419388b63fdc0ba845903b6116c047850d02f209ac0c9864d0c12389413c84af0476018c47e812b03d1064e7f78ff704d618bc32b873100c613c423a81dd04ca05742ae84a5144e3ed401e819283d700b406541db82f23dc209ac29f05f604d20a1c1eb028608fc0ed420f86022c920e5c1cb1ad107b60688007058907ae11f830d0866076e03e91468107088c22b808283b30b7c64c41cb8f3a342a0abc1f702ae422a0dbc115036e3ffa0e4c2f91e3106ee33782fc831f408c16a903083173e8c16a8f9c82fb3c4c1198f0c81bb037447b415787460a62031c06302030cac02240638976018c14681f704520a240748045001a2e4459c8d6b07f20f1c15787f30fea1ffc42b88f1020201a4206836f0662032c6db8ce30312055a031c04506560a346b4806319c605f414881ec82fb0cac0acc2671ad1018e00680e906562ce415787f30ffe35a43d3806304522e446db879d029a00d46b54157808a0cac5f041518d3234a2096c6db059d048e26f86b1059d02e61768935017100c6164803080bf017c08a87bf084d03de07b800c823718b430490ef010242ca08cc76d0ad9001e3168006821b06ec75e40e7893a0b1206ac76d01661dea032c0650279031616281b32221030e0fb908a818324d41768102817307647f9802f1d8102de1588f9c80eb01d4290812e8143048c0f54093a03e00bc76e4081847606c40e4407d847e18ac289812a80c301848074069912a0032031c00d008a13046b3406185aa4012016c07d00d205d4179809308ae039c2fe80d5005a0284030818709c6159c2b281db0a3a05fc0bc850d016e020482c835f067649d412d8db9066a018c7e18f691f8e1d3c08c406381723df4817831100c502e63a788471efe0c4c5dd40b79fb63dac7d8874f10d23db4109402d957a470c05c802c81270184034817500fa0bcc0248179019e46e482180811f623f847c580c51ed5018e3a384f319790186034817500fa0bcc0ed804902fe05e4114850d01420184067849f2372410c19a806301263df47e180c5205d024e19f87ef153e2d545e080db1e41018e7b28f85102e3ea2030c0a100d205d403e82f303b6039c0bc850d08ae17f406a80631f463e943a786250bee018410940638126115c0e282f303b61434031833f01823df408a910502b21fb43a382b3205e00f43cd80b71f8602e455e40c18e9e441c0968212814305d403482f3009205fc0bc8f771f36028422b82a8814346e48218fbd018a404a04dc5ab02a1022e03680b4810f030c064809b05a101a603e817502f2) (ReplayFast.packedGroup 6 0x19f406b401d804a18cc03181f7126a0bb487789b9003a0a7c92e8ad70251001e029812901a2001c6af800e80cf00940ee81c10512019c24a848701a9019e0ee80670372014a033c105025202040074053804a00640bf805301624494150818d0362230449a804880a7100c49a8066800b04b406280050366003e49a82ed05450016012876f03ba18345ae8b6d0102014c007893505da00148db832e825b03445dc862f1c7a0a4401181b1126a0bb419682a2807f00948dc8b6d00a63dec14b403d804a077400c804f007a00fa08bc6bd01cd04563a880d0821300940ee86b704c61b6c12e8b4705960ea433d804f004612246c5862f01d5041e012815c81c32e541f580e0820738f40814077870a01da035c45d00d501c63038070820b07c40f240ff83ee25b207ac1f7082d03960ee84aa80ef07dc0c4405d811e0582028c3e702750096115823b00a20374028823f01d2032c115823b01be01b40068b9f16fe2ba405a876707da060c1e38025008a21f45af8029015201743fc87f50f8e209442b89a901e62d641858b7507420e6c1278b9516d2080409982a680bb08ac028823b01be0094022887d16be01b405a80e915d200342ad920503c62e54092812c804b08ac028823b173e1d9c06f806d016a08fc0748ae916fe2e4400680cb0b3202ac15780250ff22e54438805d04c500960c184db004a0662028c0f5047e032c11d8077060608ac0348de110021fd400680e501e203a40fd80ff0d460abc0228105020e194c0848c8100a20b7c11e819e82130ca47ab4051801a014403b8c8103960b7c43e82ed065d041e11d8077022d041603b81fb045601a4078823b022e428c1bb40ff847601dc11580690d5203c47ae40f5847e032c11d8077060608ac0348de1100e233c40287c510021fd400680511a1602ec0978bce81cb0034028807701ca114464a40e5847e08ac028807700d223c440287c5105a08ec18180cb027a042434d83f70b52079c37c804510fa3102028c23b00ee0c0c074822b0b3215c40d788010fea0394028800d01ea2d3c6c782af0f4e011443e8d9080a3003411d80e9169e014407ac23b1a51014607f80e5045608fc11d8077060616642b881af100223143fa80f10196156c15783c7008a066c64c8d910eca160c192904701460494053830901ea2fcc45a8cf5026e014413d40a79b2202d41c783d717e6236c0ef80a704ee056c14b40ff81ca08ac11d8077060616642b881af10021fd4098887d03ad039611580e9047601dc18185990ae206bc3ff885510021fd435480f105da24d47a28049001a02ec3518ea303f60abc0d48f41008a103415b810501fe1d3464c80e5022a0c9405e806d116901de006823b00ee041c6b54133811e15742a88223085a067413a410781b603a411d80771a522d3c1f583c7215a273c40088050ffe01143fa87c510aa041c04a8c450152265404d81151aed041e11d80e9169e095443e8d91208e0c94051810702660b0c5f9413384aa08ec11f80e9169e34a41e380cb016a2fcc45a80f305d6045467a821b0d2a1322083c0e904762d3c43e8d91064a04f4694840b020e2fcc1c881fb201904c6074823b1656343c006855110fa105c0dd8d0280ef01dc006411584461e0203bc23f01d2032c03b81091672342c3ce8d6900da02d449f8ce3022a48141418d5d0736011208ac077021208fc0658d0b0f3a35a403680b5127e338c1c483f9045615443f987ff1bc206241a640d78c92035a084c23b151901de074823b0aa201dc08a813d021221f420b866f008a0bf45a587a11649042608a80db07f2383440087f5100a1f1440187c3021203a42cc81330262018c0228b2d083104c61118139179d045606d83f91c1a20043fa88050f8a200c3e181090ffe21543f18115040e0bc411f855d03fe37a4022822305ba3ed411f823b02822f3c0ff81311351050603686c0826307fc07480b50622078c57c411581b60fe470688010fea20143e288030f86042411f80e9019608ac2cc8551022a01b443e85ed19c2105c33e80b5008a1924336828301ae1e1c1b38b24821308fc065823b0b320ca410d84b30f0e152c2358511008a052c084810d85e2081c05080491c7a043203bc3f91c1a20143e288010fea036c11f80e9019608ec2cc8131065212cc2a1846b008a0aac03b813d169621f49268c4080ef08fc07483f91c1a20043fa80db100a1f1440388cf025e1a5406581310b320ca425985430f0e200c3e1854b0a2205541558141029e054c23681fb0ece0a6c0c283911eae403420584091fee30fc0e382b900ee05147ec41419a4a2c94669924d0b4a07fa098c3f901b6383440087f5100a1f1440388cf025e1e1c0fd823f019608ec0478131027a04e4692814102ce0e141c58cd3028e02d20b3c74d01d208ac1ae90171d9a34f4031810510fa08ba0a0c23f01d22c940fd869502623494047822b0476154439482790b7a0e142d2872505ea445460f85e713761dec12f899502e61a3469e90bb0526345209cc7a101c904c6047865308c90396074823b027a2d2c1e382af008a21f4072412f83f608fc07480cb0476166410d866d0f121bdc37c8045129e04f45a58d2510fa0f1c072c781188226546b940559b6e0554402880301ca1f143e1854b02be144434a86f70589013e01187628017002c02240238046))) (q (q (ReplayFast.packedGroup 6 0x3f417382a309320f940e98db5016a01fc0a8880108160c6c09d400f83ba467c0a580050452037c07480a301ae12ec001850d020e003c6008171099a0b6408781ce803f009c0008107022a1b8c0ee822901d213a400280030a1a008c23a817902ea007c02f864701de02dc0388607008221ac3e08b4104c2014c050820f010a022411e80a9005601240e480970816071c00d4027800a00040838023031a003408a86e303ba035c24388b309fe13e40ad812b076200e414c86c1047a08a408380230302368c82d8dd901ee36f2006c76f02c6192c3604001800a000c28681070046077406b804f00321d8436f86e309fe10cc006803d03021dbc0008079048e1b02006c1dd01ae041c001850d003222cc24a848700461d84027800508ea05d4006815b0ee639e418f8e811b7e39f413686ac801b0ea40a48085001a190c614400581d208a4084887d00da1db40ee80030a1a041c01180d703fe00a4006802702f200f4002864b0b920e941d481a300c2072c00780c7015226ec08680511671009e001850d020e21f4014800d02122d1c0118181011210ec00c8027047a04340c940298006143443e81ff01d208a408481dd020e035c0a58027021a00a41538b3e805312ec05480291aba043c5ca4029854e000a013c00300430a9c68a4003804e032c01a800300da04440238107004603a40108d15045200b40148181029602d46948b2516fe08d4778402981d2009c02381070046000c5a380cb022201b43b681f7009500860748003008e21f401380cb022201b403d80a70262008405a8b07240a1fcc3ff8185045200a2053c0e900f6009c0238107000621f4065811100da00d411480cf00a1012e0b981870ac6063c128804b01ca19ec250851c80a323bc05a80bb0ece014457480a70845014605e8b9516be01445ba40bd830a026c40080a90fea481461b40bb969e31145cf80a90135029e0c2903d01e501ee001804710fa009c08380cb022201b401a80b5167235ac6ae8c350ece01440678ce2808f029c074804700f6009c00181bf09a6032c088806d006a02d459c8d6b1aba30d43b3805117c2046467140a780f6011c07481a9004e000c0df84d30976032c088806d006a02d41148045012a0fb405381310052029458340a78ece06dc0b68b9515d22d7c0288b5902322dd204acb4f012a2e7c06d81ba80f7009c001806d016a0114685807b183e03d433780e9164a0f3406c407b804e032c001807b013b03a4592407b80da02d402280ad0222345401a8d291a1606643f987ff02aa08a45bf4047804e032c00181bf09a603d433e81b519c203fc44e8711008e178a001c027019600d4074820f0452037c016807b03ba041c06b8023019e12ec04e8d0b1a4e34a40e38121100220143fa87c5064a411c05180c7024a060436080030176057a001c8c705d602d422592050286000a04ec027019600d41068027019601ec08380cf006a04ec0ee80d70976008c016822901be03a4107818501b620043ff87f510aa02743ce80bd014e310c09880a902b9029e01a86c103ba035c0539053016902f601380cb006a03a4107802d00f6041c01180cf027608a406f8185013a1e7440287c501b6077406b84bb192e02f40af40a7806a041c067813b01d2083c360802303ba03cc90282d901a235d44a9820509ba213c33f817b069608da04ec7ff10aa200446287f500fe00d46c883250b06411c09c80a3024a31140538181061203cc45a82d90896050a03dc045004e032c01a822901be03a4107807f01160fac052820c804f074401380e90119009e0e8814d004e075c03d4027804e01ee1148322804f02746c68d2500fe359c09e873519e2051c40087ff0fea21540168325208e04e4051812518822fbc01382d900f632740de4027827a07b439a8cf107ce03cc2068cc506de231c0ef8181048e086401341d1819608a46b38d2517360fac0eb887d013a0474620809b015207420ebcd251ace061440087f5008a054c0e8c0e91695044e0558153206a044a02cc0592045072e0f78e9c827733cc3ce8cf481a303443ce81648233194c1c3884081b304ec8f580d8821b04c40ff400d821a0032012c0250231071e1a7800c80c3009403040a181420032032c02500c900c6018800c8257009409540c7818e00320e2c2fd001906fe01282ca83772334006409f813e003204dc09b001906e610d800c81630094058404d809a00320dbcb2d0019036606c800c834b09f4006419f804a0b320cec24d0019047608e800c821f043c0064121824200320cdc8df001900a6014800c831f0094368418b920e00320c4c02506d90616856800c82f7009441a4177883200320b6c8d70019042e085800c82cf0094208416190c200320aec8210019056e012863c82ab082c00640b3804a02ca0a9c2af001903ae01280ea829f19b40064147a40600320a2ce0d001900de01b800c82832654006413b8c42003209ccd9b001904de4d4800c807300e40064133a49a003208fc025023d02a6054800c82630b8400640db81b60032056c0ad001902ae055800c825f009485a411382260032096c0250ad9041616f800c81af009411040d5801a0fac1e189cf17c1022e006804516fe018c685834f01aa34a41fc89cf068a022c03f40d588d600d414880cb17ae334a068c1d9001903160da8ce101ea) (ReplayFast.packedGroup 6 0x19c750813501f10046001800103da0242007c00d001606440078011094e021c02180328023032404f817c801f035c0ee81f100e900360058001001a035c2698495000a1a04048800303da001c00a80c0801b07740fb868e8017342c1f583c70016054c3fa885700021d340488005081a0b1c08284031901002e022887d000b0564001c731000303a40008005027a023400582290646000c022800d02c2029434a80ed02d500360748001000a02341e383d51a55000e0ee80030976035a001c00b000a0004114832301b603a400185a3011a04f4083805519e203b412b87190d2a06e4069887710f60e143fa8809030a14540d58d2b18d6052c09c85c7040230840ea865e801700046b34005800208a40028b9a8013019c15a8006800b00046b38005001621f407a866f0011002e06d800b0002047400185a701d2018c33b8d2507d605da005c001023a00146928c4107d602a4083809a80130714022400581d22d2c000c229000a0004074808b1649001600680051ad60034004822917210026006800b001e01b405a80010012035c2698003127e0314671400f801601b405a800f001a000403180030a1a043461a80ad04522e440ae819b00d2338c0748b3902a61fcc06a87ff00ed003e0008044801b000402280e9001601b405a83c30002002406b84d3000a018c0018229001a003c06280f50cde03642118b4f127e2ba2007c50d012a06dc08681ff0ece05b4574842f17290036114800b00da02d41e180050002018c001850d04c617cc3378095036e043406c816d15d1002e0008005008a073c00580e9041e054c3f987ff030a0c5a005c005001603a4107400b8002011400281cf0156349c19287f30ffe34a40aa8316801307dc00281f100b6000402280630ade07e4107800309b6073c2d1800b01c6106c00486530d81002e23580ab03061c040d287670eca21cc69787fd02a50026101806a800b0014137800d052a1a7c00489630362186c0bf8128801303a4004800f001a001414a82bb04ea0b64005400f801200140068295057609d417881b100021cbc022822905b209bc14880630ec6185c0948073009a044c57c400980120e44004800d052a1a7c02e8004801b00140068cef05de00261488011000a09bc004400d800a09bc148800d00220bbc004c0091ff1003635f800504de0a443c28001001a003c4a787530432004c066808f04ea092438b81d305b213a401d8209121a02d444483b711a60842009c00d000a253c10c875304de1dbc00089b90cd2023c0b98f2904521c5c094806909d202cc1048d951bbe373c6e5888f0fae12b2007c0050ede000c28681f703821b6c36c811f0ac6003c334849d129d003e0fb82c50e16059a006c00504de0a44001850d001a07dc03681c10db61b64366800f058a0904073870b0ea6030c138867d004a0bb400981f51cd1003e0068391038200141378001000614343b0870b036a0072006c22907220014047800d000a09bc07880690036092412382ed03be1364007819e8037001413782910002018c001850d1c2618d400d8f5702524314041400d800a09bc148800100c60b14066875301e201a40068e191eae003e0418128801b001404780cd00d203c416287530d7e001413782910f0a092412382d905da074c0ef890d016a0edc07d81a11ea1002e000800a800b0004269819f0006003403182a7045200c40788f568003000c28681dd020e035c01184bb0002003c00f8229000a1dbc00680f100d244446c082a7172a03847a685a708163cfc01b82ed068e00bc04c811b1eaa121c01f401f8452001409783e5020e003403480f1001e00040ee80d70976000c0118f4d054e102c5ca8f3f0b4e0bb401b8117031a0d1a002c003020e001400082a700b5003e0008003020e0082006c2910006143401181b103660a540c6804f03c20062000c00503ba035c25d8107004608a4000818d001e0034148808100d2000c5bf8d0b121a169c02a400d801e00040838023031a00343ae862f0cb21bdc0ee822901d2001406b84bb0006083c06f8d0b0b4e036c6948d2700fe05541fb85831002201463487f50f8a065c0dc84b30146031c34a846905d61af402b80ea801f041c0118001031a08a4002800f00d206c406f80db0419003e0008107004600343ae862f031a077411480e9000a035c25d80030a1a003c34a801f041e037c106807f0b4e0fac0d78801100a1fd43e284b30a8604cc0ca81ff024a1af409181cc803f041c0118001031a08a4001850d0102045c07882ed021a3cfa007c001020e008c0c6800d0eba18bc32c86f703ba08a400280d70976000c286800f0522020448680f1003e2e446408845033a02d437f81fe803f000c2d18f5f1eba015408d8b9d0eee3d6a007c00301be08342d383eb035e42540dc400d800203a400281070d9e0454013801f0206016432582a508de003407281cb0cc623641628093041e1e1c0548c44801b007c0838023000607742868001022a00140c6800d004e040c32582a508de00a40c0805f00b208a4007919f052206cc0b8806f00d200ac48683411e6900ae753802f1e9500a627d8173025a02dc0178da2801f001411480df01d2083c0008027020e007c081864b054a000c08a80590d9e1b8c35f8023031a017c0c0814b233e003c35e80bf0fca1aa4037816905d6)) (q (ReplayFast.packedGroup 4 0x2c00283eb078e02940228107002621f400c87a118890066001800b000a00441f583c7014a011443e81070026077406b818510021fd40f6800f00ce001c61b802d240a005e05c80170169004e1f5800b000a02a4098809a8023004c083800b000a01140e280110cde1a5400c80a50782030c03f401987ca0fe40978d288027000400980158556032a009c003035a004c26980151a2a13740a18186802b000400180050026134c00580cf19a6051c40087f501b6069c1ce8141016a307c5e7838b20a603c4093887d00c9004e00081c305823452008c00b000a036c2d58161029e0e5443d88090289003e001887d0025002600180b1092a002400180b10031002e04e80010e9a00141f581850f421ffc42a81370022108c074800f169e002c15f401180021d341f58005030a1ffc42a8137100a20b43d080db01d2003c5a78b07001621f407a82bd0202011433e868302de2c3c1ab8189244e17ec0654005800a03a459c400f800609ca006c00303f9002e1f083df160d001600281071a1600043a6800b07d630d4022813115350016005800f09a6001424b80010006134c0ee809103da001c004c02d02510016007800d001600140548c34800b000400184d303ba004404880090009004e03382b480230004001802d00220244002874902ae) (q (ReplayFast.packedGroup 3 0x1400080e915d1000600080050012002c00183c7172201140a980d90ff219bc3f180f505f6055c14f80c316be02d4120818b021618cc5b487031729000e00182230021000e002800300020774004800d015e07b443e8067001e2d7c5ca8007021600b400b400980060022008c005000606fc191400d800200340e18014801b0004002822905822e52005c003000a0c8a004c0dd000b000c000800b000a00441f583c7014a01140ee81850ffe215440287c510021fd406d810701ae06b400980190e9a04f43d3840d18860b640b2813f08060a5482981b300121a5405a834b03724814065800d00fa0bca00cc0010022) (ReplayFast.packedGroup 0 0x114800516fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32418 : (runProg 6 (evenMask 217) (s32418,get4 s32418 0) p32418).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  intro h20 h35 h44 h56 h64 h72 h76 h80 h96 h99 h103 h108 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32418 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3462,(R (R Z7658 u35 35) u99 99),(R u1 Z3 1)⟩,⟨Z967,(R Z4551 u96 96),Z967,Z967⟩,⟨(R u93 Z1593 93),Z5430,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2529 49),(R (R Z6258 u35 35) u99 99),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3710,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1134,(R (R Z4720 u56 56) u120 120),Z1134,Z1134⟩,⟨Z1945,(R (R (R Z5562 u56 56) u103 103) u120 120),Z1945,Z1945⟩,⟨Z2777,(R (R Z6588 u35 35) u99 99),Z2777,Z2777⟩⟩,⟨⟨Z363,(R Z4027 u72 72),Z363,Z363⟩,⟨(R u93 Z1287 93),Z5093,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2183 u108 108),(R (R (R Z5721 u56 56) u96 96) u120 120),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3020,Z6974,Z3020,Z3020⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R (R Z4298 u20 20) u56 56) u120 120),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u76 Z1442 76),(R Z5265 u96 96),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2338 45),Z5861,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3208 u128 128),Z7308,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3527,(R (R Z7738 u35 35) u99 99),(R u65 Z28 65)⟩,⟨Z1019,(R (R Z4606 u56 56) u120 120),Z1019,Z1019⟩,⟨Z1734,(R Z5461 u96 96),Z1734,Z1734⟩,⟨(R u49 Z2576 49),(R (R Z6416 u35 35) u99 99),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z244,Z3773,Z244,Z244⟩,⟨Z1155,(R (R Z4789 u20 20) u72 72),Z1155,Z1155⟩,⟨Z1969,(R Z5601 u96 96),Z1969,Z1969⟩,⟨Z2831,Z6725,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z452 65),Z4142,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1341,(R Z5142 u96 96),Z1341,Z1341⟩,⟨(R Z2241 u99 99),(R Z5744 u96 96),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3044,(R (R Z7044 u35 35) u99 99),Z3044,Z3044⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4355 u56 56) u120 120),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1483 29),Z5311,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2386 45),Z5992,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 Z3271 64),(R (R Z7362 u35 35) u99 99),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3574,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1036,(R Z4647 u103 103),Z1036,Z1036⟩,⟨(R u44 Z1829 44),(R (R Z5503 u56 56) u120 120),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R (R Z2651 u20 20) u56 56),Z6472,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z293,Z3866,Z293,Z293⟩,⟨Z1186,(R Z4824 u72 72),Z1186,Z1186⟩,⟨Z2034,(R (R Z5643 u56 56) u120 120),Z2034,Z2034⟩,⟨Z2958,Z6823,Z2958,Z2958⟩⟩,⟨⟨(R u76 Z499 76),Z4194,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1369,Z5177,Z1369,Z1369⟩,⟨(R u45 Z2297 45),(R (R Z5784 u56 56) u120 120),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u64 Z3065 64),Z7110,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R Z4454 u56 56) u120 120),(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R u80 (R Z827 u72 72) 80) u96 96)⟩,⟨Z1500,(R (R Z5355 u20 20) u103 103),Z1500,Z1500⟩,⟨(R u80 Z2470 80),Z6070,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3328,(R (R Z7531 u35 35) u99 99),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3632,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1095,Z4684,Z1095,Z1095⟩,⟨(R Z1867 u99 99),(R Z5532 u96 96),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u49 Z2682 49),Z6538,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z317,(R Z3992 u72 72),Z317,Z317⟩,⟨Z1215,(R (R (R Z4894 u56 56) u72 72) u120 120),Z1215,Z1215⟩,⟨(R u109 Z2116 109),(R Z5682 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2987,(R (R Z6854 u35 35) u99 99),Z2987,Z2987⟩⟩,⟨⟨(R u76 Z542 76),Z4243,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1406,Z5223,Z1406,Z1406⟩,⟨(R u109 Z2321 109),(R (R (R Z5824 u56 56) u103 103) u120 120),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3103 u108 108) u128 128),(R (R Z7143 u35 35) u99 99),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨Z921,(R Z4519 u96 96),Z921,Z921⟩,⟨(R u93 Z1536 93),(R (R (R (R Z5393 u20 20) u56 56) u103 103) u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2512 113),Z6150,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3393,(R (R Z7602 u35 35) u99 99),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3467,Z7692,(R u1 Z10 1)⟩,⟨Z971,Z4568,Z971,Z971⟩,⟨(R u64 Z1619 64),Z5436,(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R u113 Z2549 113),Z6350,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u76 Z181 76),Z3727,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1138,Z4730,Z1138,Z1138⟩,⟨Z1953,Z5572,Z1953,Z1953⟩,⟨(R Z2781 u120 120),(R (R Z6596 u35 35) u99 99),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z372,(R (R (R Z4033 u56 56) u72 72) u120 120),Z372,Z372⟩,⟨Z1307,Z5099,Z1307,Z1307⟩,⟨Z2187,(R (R Z5727 u96 96) u103 103),Z2187,Z2187⟩,⟨Z3029,Z6989,Z3029,Z3029⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4314,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u76 Z1449 76),(R (R Z5281 u56 56) u120 120),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2358 109),Z5867,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3237,Z7320,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3536,(R (R Z7772 u35 35) u99 99),(R u65 Z32 65)⟩,⟨Z1023,Z4615,Z1023,Z1023⟩,⟨Z1749,Z5474,Z1749,Z1749⟩,⟨(R u49 Z2588 49),Z6432,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z261,Z3799,Z261,Z261⟩,⟨Z1169,(R (R (R (R Z4795 u20 20) u56 56) u72 72) u120 120),Z1169,Z1169⟩,⟨Z1974,(R Z5606 u96 96),Z1974,Z1974⟩,⟨(R (R Z2837 u103 103) u120 120),Z6740,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z466,Z4155,Z466,Z466⟩,⟨Z1348,(R Z5146 u96 96),Z1348,Z1348⟩,⟨(R u44 Z2247 44),(R (R (R Z5749 u56 56) u96 96) u120 120),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3048,Z7060,Z3048,Z3048⟩⟩,⟨⟨(R Z745 u16 16),Z4388,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1487 93),(R Z5318 u20 20),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2396 45),Z6014,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u64 Z3280 64),(R (R Z7367 u35 35) u99 99),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3585,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1040,(R (R Z4659 u56 56) u120 120),Z1040,Z1040⟩,⟨(R u44 Z1833 44),Z5507,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2662,Z6494,Z2662,Z2662⟩⟩,⟨⟨(R Z297 u72 72),Z3879,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1193,(R Z4842 u72 72),Z1193,Z1193⟩,⟨Z2043,(R (R Z5649 u56 56) u120 120),Z2043,Z2043⟩,⟨Z2969,Z6834,Z2969,Z2969⟩⟩,⟨⟨Z510,(R Z4210 u96 96),Z510,Z510⟩,⟨Z1381,Z5186,Z1381,Z1381⟩,⟨(R u45 Z2303 45),Z5797,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 (R u44 Z3069 44) 64),Z7116,(R u64 (R u44 Z3069 44) 64),(R u64 (R u44 Z3069 44) 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4482 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1504 29),(R (R Z5364 u20 20) u96 96),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2492 49),Z6086,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3339,(R (R Z7537 u35 35) u99 99),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3639,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1108,Z4702,Z1108,Z1108⟩,⟨Z1871,(R (R (R Z5538 u56 56) u96 96) u120 120),Z1871,Z1871⟩,⟨(R u113 Z2719 113),Z6554,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z343,(R Z4002 u72 72),Z343,Z343⟩,⟨(R (R Z1227 u20 20) u56 56),(R (R Z5069 u56 56) u120 120),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z2136,(R (R Z5694 u56 56) u120 120),Z2136,Z2136⟩,⟨Z2991,(R (R Z6892 u35 35) u99 99),Z2991,Z2991⟩⟩,⟨⟨(R u76 Z546 76),(R Z4256 u20 20),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1410,(R (R Z5231 u56 56) u120 120),Z1410,Z1410⟩,⟨(R u109 Z2325 109),(R (R (R Z5833 u56 56) u103 103) u120 120),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7206 u35 35) u99 99),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z926,(R Z4527 u96 96),Z926,Z926⟩,⟨(R u29 Z1555 29),(R Z5409 u20 20),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2516 113),Z6178,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3417,Z7639,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3493,(R (R Z7700 u35 35) u99 99),(R u65 Z20 65)⟩,⟨Z983,Z4583,Z983,Z983⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5445,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2553 113),(R (R Z6368 u35 35) u99 99),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3733,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1143,(R Z4765 u72 72),Z1143,Z1143⟩,⟨Z1960,Z5579,Z1960,Z1960⟩,⟨Z2785,Z6660,Z2785,Z2785⟩⟩,⟨⟨(R Z378 u16 16),(R Z4043 u72 72),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1321,Z5122,Z1321,Z1321⟩,⟨(R Z2215 u35 35),(R Z5732 u96 96),(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z3033,Z6995,Z3033,Z3033⟩⟩,⟨⟨Z671,Z4332,Z671,Z671⟩,⟨(R u76 Z1459 76),(R (R (R Z5288 u56 56) u103 103) u120 120),(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨(R u109 Z2362 109),(R (R Z5871 u56 56) u120 120),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3259 u128 128),Z7332,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3543,(R (R Z7785 u35 35) u99 99),(R u1 Z37 1)⟩,⟨Z1027,(R Z4626 u103 103),Z1027,Z1027⟩,⟨Z1755,Z5479,Z1755,Z1755⟩,⟨(R u113 Z2605 113),Z6451,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z270,Z3818,Z270,Z270⟩,⟨Z1175,(R (R (R Z4809 u56 56) u72 72) u120 120),Z1175,Z1175⟩,⟨(R Z1998 u35 35),(R (R Z5621 u56 56) u120 120),(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨(R u113 Z2921 113),Z6765,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z483 u12 12),Z4162,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1355,Z5155,Z1355,Z1355⟩,⟨(R u44 Z2254 44),(R (R Z5757 u56 56) u120 120),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3052,Z7089,Z3052,Z3052⟩⟩,⟨⟨Z750,(R (R Z4406 u56 56) u120 120),Z750,Z750⟩,⟨(R u93 Z1491 93),(R Z5333 u20 20),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2411 109),Z6038,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3318,(R (R Z7492 u35 35) u99 99),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3595,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1050 29),Z4668,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1837,Z5522,Z1837,Z1837⟩,⟨Z2670,Z6512,Z2670,Z2670⟩⟩,⟨⟨Z302,Z3888,Z302,Z302⟩,⟨Z1197,(R Z4863 u72 72),Z1197,Z1197⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5658 u96 96),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2976,Z6842,Z2976,Z2976⟩⟩,⟨⟨Z529,(R Z4222 u103 103),Z529,Z529⟩,⟨Z1394,Z5190,Z1394,Z1394⟩,⟨(R u109 Z2313 109),(R (R Z5807 u56 56) u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3080,Z7122,Z3080,Z3080⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4498 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1508 29),(R (R Z5371 u20 20) u96 96),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2502 49),Z6122,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3353,Z7576,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3675,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1118,(R (R Z4710 u56 56) u120 120),Z1118,Z1118⟩,⟨(R u109 Z1906 109),Z5544,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2753,Z6564,Z2753,Z2753⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4010 u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R (R (R Z1253 u72 72) u96 96) u120 120),(R Z5074 u20 20),(R (R (R Z1253 u72 72) u96 96) u120 120),(R (R (R Z1253 u72 72) u96 96) u120 120)⟩,⟨(R u44 Z2151 44),(R (R Z5702 u56 56) u120 120),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2996,Z6909,Z2996,Z2996⟩⟩,⟨⟨Z564,(R Z4266 u20 20),Z564,Z564⟩,⟨Z1414,Z5252,Z1414,Z1414⟩,⟨(R u45 Z2330 45),(R (R Z5843 u56 56) u120 120),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7229 u35 35) u99 99),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z932,(R (R (R Z4538 u56 56) u96 96) u120 120),Z932,Z932⟩,⟨(R u29 Z1565 29),(R (R (R Z5413 u20 20) u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2520 113),Z6194,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3430,Z7644,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3500,(R (R Z7733 u35 35) u99 99),(R u65 Z24 65)⟩,⟨Z988,(R Z4590 u103 103),Z988,Z988⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5457 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2557 113),Z6402,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3756,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1147,(R Z4783 u72 72),Z1147,Z1147⟩,⟨Z1965,(R (R Z5583 u56 56) u120 120),Z1965,Z1965⟩,⟨Z2805,Z6713,Z2805,Z2805⟩⟩,⟨⟨(R u65 Z440 65),(R Z4126 u20 20),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1328,(R Z5130 u103 103),Z1328,Z1328⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z5738 u96 96),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3038,(R (R Z7007 u35 35) u99 99),Z3038,Z3038⟩⟩,⟨⟨Z696,(R Z4339 u103 103),Z696,Z696⟩,⟨(R u29 Z1470 29),(R (R Z5303 u56 56) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2382,Z5968,Z2382,Z2382⟩,⟨(R u64 Z3265 64),Z7341,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3550,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1031,(R (R (R Z4636 u56 56) u103 103) u120 120),Z1031,Z1031⟩,⟨Z1761,(R (R Z5495 u56 56) u120 120),Z1761,Z1761⟩,⟨(R Z2626 u99 99),(R (R Z6458 u35 35) u99 99),(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨Z283,Z3850,Z283,Z283⟩,⟨Z1180,(R Z4816 u72 72),Z1180,Z1180⟩,⟨(R Z2002 u35 35),(R Z5629 u103 103),(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨(R u113 Z2934 113),(R (R Z6809 u35 35) u99 99),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z491,Z4183,Z491,Z491⟩,⟨Z1359,(R (R (R Z5168 u56 56) u103 103) u120 120),Z1359,Z1359⟩,⟨(R u44 (R Z2265 u12 12) 44),(R (R Z5770 u56 56) u120 120),(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨(R u44 Z3060 44),Z7101,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4432,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u93 Z1495 93),(R (R (R Z5348 u20 20) u56 56) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2424 109),Z6055,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3323,Z7509,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3616,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1077 93),(R (R Z4678 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1860,(R (R Z5528 u56 56) u120 120),Z1860,Z1860⟩,⟨(R Z2677 u120 120),Z6528,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z308,(R (R Z3986 u20 20) u72 72),Z308,Z308⟩,⟨Z1201,(R (R (R (R Z4879 u56 56) u72 72) u103 103) u120 120),Z1201,Z1201⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R Z5668 u56 56) u120 120),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2983,(R (R Z6850 u35 35) u99 99),Z2983,Z2983⟩⟩,⟨⟨(R Z536 u12 12),Z4231,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1401,(R (R (R Z5204 u20 20) u56 56) u120 120),Z1401,Z1401⟩,⟨(R u109 Z2317 109),(R (R Z5813 u56 56) u120 120),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3099 u108 108) u128 128),(R (R Z7139 u35 35) u99 99),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R Z906 u20 20),Z4512,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1532 93),(R (R (R Z5378 u20 20) u56 56) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2508 113),(R (R Z6134 u35 35) u99 99),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3373,(R (R Z7597 u35 35) u99 99),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3684,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1125,(R (R Z4715 u56 56) u120 120),Z1125,Z1125⟩,⟨Z1936,Z5554,Z1936,Z1936⟩,⟨(R Z2757 u56 56),(R (R Z6580 u35 35) u99 99),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z356,(R (R Z4018 u72 72) u103 103),Z356,Z356⟩,⟨(R u29 Z1261 29),(R (R (R Z5084 u20 20) u56 56) u120 120),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2170,Z5706,Z2170,Z2170⟩,⟨Z3005,(R (R Z6950 u35 35) u99 99),Z3005,Z3005⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4282 u20 20) u103 103),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R (R Z1437 u12 12) u20 20),(R Z5261 u96 96),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u45 Z2334 45),(R (R Z5853 u56 56) u120 120),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3183,(R (R Z7248 u35 35) u99 99),Z3183,Z3183⟩⟩,⟨⟨Z954,(R Z4543 u96 96),Z954,Z954⟩,⟨(R u29 Z1569 29),(R Z5417 u20 20),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2524 49),Z6218,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3455,(R (R Z7654 u35 35) u99 99),Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3463,Z7665,(R u1 Z5 1)⟩,⟨Z968,Z4556,Z968,Z968⟩,⟨(R u93 Z1594 93),(R Z5432 u96 96),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2530 49),(R (R Z6260 u35 35) u99 99),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3719,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1135,Z4722,Z1135,Z1135⟩,⟨Z1946,(R Z5565 u103 103),Z1946,Z1946⟩,⟨Z2778,(R (R Z6590 u35 35) u99 99),Z2778,Z2778⟩⟩,⟨⟨Z365,(R Z4030 u72 72),Z365,Z365⟩,⟨(R u93 Z1292 93),(R Z5094 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2184 u108 108),(R Z5724 u96 96),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3023,Z6979,Z3023,Z3023⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4299 u20 20) u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1443,(R Z5267 u96 96),Z1443,Z1443⟩,⟨(R u45 Z2339 45),(R (R Z5863 u56 56) u120 120),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3209,Z7310,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3528,(R (R Z7739 u35 35) u99 99),(R u65 Z29 65)⟩,⟨Z1020,(R (R Z4607 u56 56) u120 120),Z1020,Z1020⟩,⟨Z1735,Z5464,Z1735,Z1735⟩,⟨(R u49 Z2577 49),Z6418,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z247,Z3793,Z247,Z247⟩,⟨Z1158,(R (R Z4790 u20 20) u72 72),Z1158,Z1158⟩,⟨Z1971,(R Z5602 u96 96),Z1971,Z1971⟩,⟨(R (R Z2834 u103 103) u120 120),Z6736,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z455,(R Z4146 u96 96),Z455,Z455⟩,⟨Z1342,(R Z5143 u96 96),Z1342,Z1342⟩,⟨(R u44 Z2243 44),(R Z5746 u96 96),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3045,Z7045,Z3045,Z3045⟩⟩,⟨⟨Z714,(R (R Z4356 u56 56) u120 120),Z714,Z714⟩,⟨(R u93 Z1484 93),(R Z5313 u20 20),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2393 45),(R (R Z5994 u35 35) u99 99),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u64 Z3274 64),(R (R Z7364 u35 35) u99 99),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3575,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1037,Z4651,Z1037,Z1037⟩,⟨Z1830,(R (R Z5504 u56 56) u120 120),Z1830,Z1830⟩,⟨(R Z2652 u20 20),Z6474,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R Z294 u72 72),Z3868,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1187,(R Z4825 u72 72),Z1187,Z1187⟩,⟨Z2035,Z5644,Z2035,Z2035⟩,⟨Z2959,Z6826,Z2959,Z2959⟩⟩,⟨⟨(R u76 Z500 76),Z4196,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1370,(R (R Z5179 u56 56) u120 120),Z1370,Z1370⟩,⟨(R u45 Z2299 45),(R (R Z5785 u56 56) u120 120),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u44 Z3066 44),Z7112,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4470 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1501 29),(R Z5356 u20 20),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u80 Z2476 80),Z6078,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3333,(R (R Z7533 u35 35) u99 99),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3633,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1096,(R (R Z4694 u56 56) u120 120),Z1096,Z1096⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z5535 u96 96),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u113 Z2708 113),Z6546,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z320,(R Z3994 u72 72),Z320,Z320⟩,⟨(R Z1222 u20 20),(R (R (R Z4898 u56 56) u72 72) u120 120),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u109 Z2121 109),(R (R (R Z5683 u56 56) u103 103) u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2988,Z6871,Z2988,Z2988⟩⟩,⟨⟨(R u76 Z543 76),Z4247,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1407,Z5225,Z1407,Z1407⟩,⟨(R u109 Z2322 109),(R (R (R Z5828 u56 56) u103 103) u120 120),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3104 u108 108) u128 128),Z7150,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨Z922,(R (R Z4522 u96 96) u103 103),Z922,Z922⟩,⟨(R Z1552 u96 96),(R (R (R Z5399 u20 20) u56 56) u120 120),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u113 Z2513 113),Z6154,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3395,(R (R Z7603 u35 35) u99 99),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3488,Z7694,(R u1 Z11 1)⟩,⟨Z972,(R (R Z4573 u56 56) u120 120),Z972,Z972⟩,⟨(R u64 Z1624 64),(R (R Z5439 u56 56) u120 120),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2550 113),Z6354,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3729,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1139,Z4731,Z1139,Z1139⟩,⟨Z1954,(R (R Z5573 u56 56) u120 120),Z1954,Z1954⟩,⟨(R Z2782 u120 120),Z6606,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z374 u16 16),(R (R (R Z4034 u56 56) u72 72) u120 120),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1309,Z5100,Z1309,Z1309⟩,⟨(R Z2188 u108 108),(R (R (R (R Z5728 u56 56) u96 96) u103 103) u120 120),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3030,Z6990,Z3030,Z3030⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4316,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u76 Z1453 76),Z5284,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u109 Z2359 109),Z5868,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3254,(R (R Z7323 u35 35) u99 99),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3538,(R (R Z7773 u35 35) u99 99),(R u65 Z34 65)⟩,⟨Z1024,Z4618,Z1024,Z1024⟩,⟨Z1750,Z5476,Z1750,Z1750⟩,⟨(R u49 Z2590 49),Z6434,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z262,Z3800,Z262,Z262⟩,⟨Z1170,(R Z4799 u72 72),Z1170,Z1170⟩,⟨Z1975,(R (R Z5613 u56 56) u120 120),Z1975,Z1975⟩,⟨(R (R Z2838 u103 103) u120 120),Z6742,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z478,Z4156,Z478,Z478⟩,⟨Z1351,(R Z5147 u96 96),Z1351,Z1351⟩,⟨(R u44 Z2248 44),(R Z5750 u96 96),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3049,Z7062,Z3049,Z3049⟩⟩,⟨⟨(R Z746 u16 16),(R Z4390 u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1488 93),(R Z5320 u20 20),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2397 45),Z6024,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u64 Z3283 64),(R (R Z7368 u35 35) u99 99),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3589,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1041,Z4663,Z1041,Z1041⟩,⟨Z1834,Z5511,Z1834,Z1834⟩,⟨Z2663,Z6496,Z2663,Z2663⟩⟩,⟨⟨Z298,Z3880,Z298,Z298⟩,⟨Z1194,(R (R (R Z4845 u56 56) u72 72) u120 120),Z1194,Z1194⟩,⟨Z2045,Z5650,Z2045,Z2045⟩,⟨Z2972,Z6836,Z2972,Z2972⟩⟩,⟨⟨Z512,Z4214,Z512,Z512⟩,⟨Z1382,(R (R Z5187 u56 56) u120 120),Z1382,Z1382⟩,⟨(R u45 Z2306 45),(R (R Z5798 u56 56) u120 120),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 Z3070 64),Z7118,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4486,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1505 29),(R (R (R Z5365 u20 20) u96 96) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2494 49),Z6102,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3341,Z7567,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3641,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1111,Z4704,Z1111,Z1111⟩,⟨(R u45 Z1873 45),(R Z5539 u96 96),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2720 113),Z6558,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4006 u72 72) u96 96),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1228,Z5070,Z1228,Z1228⟩,⟨(R u44 Z2138 44),Z5695,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2993,Z6893,Z2993,Z2993⟩⟩,⟨⟨(R u76 Z547 76),(R Z4258 u20 20),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1411,Z5234,Z1411,Z1411⟩,⟨(R u109 Z2326 109),(R (R (R Z5834 u56 56) u103 103) u120 120),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7218 u35 35) u99 99),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z927,(R Z4530 u96 96),Z927,Z927⟩,⟨(R u29 Z1556 29),(R Z5410 u20 20),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2517 113),Z6182,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3422,Z7640,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,(R (R Z7702 u35 35) u99 99),(R u65 Z21 65)⟩,⟨Z984,Z4584,Z984,Z984⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5446 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2554 113),Z6378,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z194,Z3735,Z194,Z194⟩,⟨Z1144,(R Z4774 u72 72),Z1144,Z1144⟩,⟨Z1961,Z5580,Z1961,Z1961⟩,⟨(R Z2786 u120 120),Z6674,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4046 u72 72),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1322,(R (R Z5123 u56 56) u120 120),Z1322,Z1322⟩,⟨Z2231,(R Z5733 u96 96),Z2231,Z2231⟩,⟨Z3034,(R (R Z7001 u35 35) u99 99),Z3034,Z3034⟩⟩,⟨⟨(R Z692 u16 16),Z4334,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1461 u96 96),(R Z5291 u103 103),(R Z1461 u96 96),(R Z1461 u96 96)⟩,⟨(R u109 Z2363 109),Z5954,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3260 u128 128),Z7333,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3545,(R (R Z7788 u35 35) u99 99),(R u1 Z38 1)⟩,⟨Z1028,(R Z4627 u103 103),Z1028,Z1028⟩,⟨Z1756,Z5480,Z1756,Z1756⟩,⟨(R u113 Z2612 113),Z6452,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z272,Z3823,Z272,Z272⟩,⟨Z1177,(R Z4810 u72 72),Z1177,Z1177⟩,⟨(R Z1999 u35 35),Z5622,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨(R u113 Z2927 113),(R (R Z6770 u35 35) u99 99),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4174 u56 56) u120 120),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1356,(R Z5157 u103 103),Z1356,Z1356⟩,⟨(R u44 Z2256 44),(R (R (R Z5764 u56 56) u103 103) u120 120),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R u44 Z3055 44),Z7095,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4407 u56 56) u120 120),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1492 93),(R (R (R Z5336 u20 20) u56 56) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2412 109),Z6046,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3319,Z7501,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3613,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1056 29),Z4670,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u44 Z1838 44),(R Z5524 u103 103),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2674,Z6516,Z2674,Z2674⟩⟩,⟨⟨Z303,Z3889,Z303,Z303⟩,⟨Z1198,(R (R (R Z4864 u56 56) u72 72) u120 120),Z1198,Z1198⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z5659 u56 56) u96 96) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2978,Z6844,Z2978,Z2978⟩⟩,⟨⟨Z530,Z4226,Z530,Z530⟩,⟨Z1395,Z5192,Z1395,Z1395⟩,⟨(R u109 Z2314 109),Z5808,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3082,Z7125,Z3082,Z3082⟩⟩,⟨⟨Z883,(R (R Z4499 u56 56) u120 120),Z883,Z883⟩,⟨(R u29 Z1509 29),(R (R Z5372 u20 20) u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2505 49),Z6123,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3355,(R (R Z7579 u35 35) u99 99),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z141,Z3679,Z141,Z141⟩,⟨Z1119,(R (R Z4711 u56 56) u120 120),Z1119,Z1119⟩,⟨(R Z1920 u103 103),(R (R Z5547 u56 56) u120 120),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2754,(R (R Z6570 u35 35) u99 99),Z2754,Z2754⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4012 u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1254,(R (R Z5077 u20 20) u96 96),Z1254,Z1254⟩,⟨(R u44 Z2152 44),(R (R Z5703 u56 56) u120 120),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2997,Z6918,Z2997,Z2997⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z4270 u20 20) u96 96),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1417,Z5253,Z1417,Z1417⟩,⟨(R u45 Z2331 45),(R (R Z5847 u56 56) u120 120),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7230,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z933,(R (R (R Z4539 u56 56) u96 96) u120 120),Z933,Z933⟩,⟨(R u29 Z1566 29),(R (R (R Z5414 u20 20) u56 56) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2521 113),(R (R Z6198 u35 35) u99 99),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3451,Z7646,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3503,(R (R Z7735 u35 35) u99 99),(R u65 Z25 65)⟩,⟨Z1016,(R Z4591 u103 103),Z1016,Z1016⟩,⟨Z1712,(R Z5458 u96 96),Z1712,Z1712⟩,⟨(R u113 Z2558 113),Z6404,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3763,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1148,(R (R Z4784 u20 20) u72 72),Z1148,Z1148⟩,⟨Z1966,(R Z5590 u103 103),Z1966,Z1966⟩,⟨Z2807,Z6719,Z2807,Z2807⟩⟩,⟨⟨(R u65 Z441 65),Z4130,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1329,Z5133,Z1329,Z1329⟩,⟨(R Z2238 u108 108),(R (R (R Z5739 u56 56) u96 96) u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3041,Z7010,Z3041,Z3041⟩⟩,⟨⟨(R u80 Z708 80),(R Z4340 u103 103),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1473 29),(R (R Z5307 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2383 45),Z5974,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 Z3267 64),(R (R Z7344 u35 35) u99 99),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3564,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1033,(R Z4639 u103 103),Z1033,Z1033⟩,⟨Z1762,(R (R Z5499 u56 56) u120 120),Z1762,Z1762⟩,⟨Z2628,(R (R Z6460 u35 35) u99 99),Z2628,Z2628⟩⟩,⟨⟨Z290,Z3854,Z290,Z290⟩,⟨Z1181,(R Z4817 u72 72),Z1181,Z1181⟩,⟨Z2030,(R (R Z5634 u56 56) u120 120),Z2030,Z2030⟩,⟨(R u113 Z2939 113),Z6819,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z496 76),Z4187,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1360,(R Z5169 u103 103),Z1360,Z1360⟩,⟨(R u44 (R Z2266 u12 12) 44),(R (R Z5775 u56 56) u120 120),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3061,Z7107,Z3061,Z3061⟩⟩,⟨⟨(R u80 Z807 80),Z4436,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1496 93),(R Z5349 u20 20),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2435,Z6062,Z2435,Z2435⟩,⟨Z3324,Z7512,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3617,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1082 93),(R (R Z4679 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1863,Z5529,Z1863,Z1863⟩,⟨Z2678,(R (R Z6534 u35 35) u99 99),Z2678,Z2678⟩⟩,⟨⟨Z309,(R (R Z3988 u20 20) u72 72),Z309,Z309⟩,⟨Z1203,(R (R Z4882 u72 72) u103 103),Z1203,Z1203⟩,⟨(R u45 Z2084 45),Z5675,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2984,(R (R Z6851 u35 35) u99 99),Z2984,Z2984⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4238 u56 56) u120 120),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1402,Z5212,Z1402,Z1402⟩,⟨(R u109 Z2318 109),Z5816,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3100 u128 128),(R (R Z7140 u35 35) u99 99),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z907 u20 20),(R Z4514 u96 96),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1533 93),(R Z5381 u20 20),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2509 113),(R (R Z6136 u35 35) u99 99),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3375,(R (R Z7599 u35 35) u99 99),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3688,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1128,(R (R Z4716 u56 56) u120 120),Z1128,Z1128⟩,⟨Z1937,(R (R Z5555 u56 56) u120 120),Z1937,Z1937⟩,⟨Z2768,(R (R Z6582 u35 35) u99 99),Z2768,Z2768⟩⟩,⟨⟨Z357,(R (R Z4019 u72 72) u103 103),Z357,Z357⟩,⟨(R u29 Z1266 29),(R Z5085 u20 20),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2172,(R (R (R Z5713 u56 56) u96 96) u120 120),Z2172,Z2172⟩,⟨Z3009,Z6956,Z3009,Z3009⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z4284 u20 20) u103 103),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R (R Z1438 u12 12) u20 20),(R Z5262 u96 96),(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R u45 Z2335 45),(R (R Z5857 u56 56) u120 120),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3205 u128 128),(R (R Z7257 u35 35) u99 99),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z957 u20 20),(R Z4546 u96 96),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1590 93),Z5422,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2525 49),Z6222,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3456,(R (R Z7655 u35 35) u99 99),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3464,(R (R Z7688 u35 35) u99 99),(R u1 Z8 1)⟩,⟨Z969,Z4564,Z969,Z969⟩,⟨(R u93 Z1595 93),Z5433,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2531 49),Z6272,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u76 Z175 76),Z3725,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1136,Z4723,Z1136,Z1136⟩,⟨Z1948,Z5567,Z1948,Z1948⟩,⟨Z2779,(R (R Z6592 u35 35) u99 99),Z2779,Z2779⟩⟩,⟨⟨Z366,(R Z4031 u72 72),Z366,Z366⟩,⟨(R u93 Z1293 93),Z5097,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2185 u108 108),(R (R Z5725 u96 96) u103 103),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3026,Z6982,Z3026,Z3026⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4300 u20 20) u56 56) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u76 Z1447 76),Z5270,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u109 Z2356 109),(R (R Z5864 u56 56) u120 120),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3211,(R (R Z7311 u35 35) u99 99),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3531,(R (R Z7770 u35 35) u99 99),(R u65 Z30 65)⟩,⟨Z1021,(R (R Z4608 u56 56) u120 120),Z1021,Z1021⟩,⟨Z1736,(R (R Z5469 u56 56) u120 120),Z1736,Z1736⟩,⟨(R u49 Z2579 49),Z6426,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z249,Z3794,Z249,Z249⟩,⟨Z1160,(R (R Z4792 u20 20) u72 72),Z1160,Z1160⟩,⟨Z1972,(R Z5603 u96 96),Z1972,Z1972⟩,⟨(R Z2835 u120 120),Z6738,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z459,(R Z4147 u96 96),Z459,Z459⟩,⟨Z1343,(R (R (R Z5144 u56 56) u96 96) u120 120),Z1343,Z1343⟩,⟨(R u44 Z2244 44),(R (R (R Z5747 u56 56) u96 96) u120 120),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3046,Z7056,Z3046,Z3046⟩⟩,⟨⟨Z722,(R Z4378 u96 96),Z722,Z722⟩,⟨(R u93 Z1485 93),(R Z5314 u20 20),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2394 45),(R (R Z5996 u35 35) u99 99),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u64 Z3276 64),(R (R Z7365 u35 35) u99 99),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3581,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1038,Z4656,Z1038,Z1038⟩,⟨Z1831,(R (R Z5505 u56 56) u120 120),Z1831,Z1831⟩,⟨(R (R Z2653 u20 20) u56 56),Z6478,(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩⟩,⟨⟨(R Z295 u72 72),Z3874,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1190,(R (R (R Z4834 u56 56) u72 72) u120 120),Z1190,Z1190⟩,⟨Z2037,(R (R Z5647 u56 56) u120 120),Z2037,Z2037⟩,⟨Z2962,Z6829,Z2962,Z2962⟩⟩,⟨⟨(R u76 Z501 76),Z4198,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1374,(R (R Z5183 u56 56) u120 120),Z1374,Z1374⟩,⟨(R u45 Z2300 45),(R (R (R Z5792 u56 56) u103 103) u120 120),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3067,Z7114,Z3067,Z3067⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4476,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1502 29),(R (R (R Z5359 u20 20) u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6082,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3335,(R (R Z7534 u35 35) u99 99),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3635,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1101,(R (R Z4696 u56 56) u120 120),Z1101,Z1101⟩,⟨(R (R Z1869 u99 99) u108 108),(R Z5536 u96 96),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u113 Z2713 113),Z6548,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z323,(R Z3995 u72 72),Z323,Z323⟩,⟨(R (R Z1223 u20 20) u56 56),(R (R (R Z4899 u56 56) u72 72) u120 120),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R u109 Z2122 109),(R Z5684 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2989,Z6889,Z2989,Z2989⟩⟩,⟨⟨(R u76 Z544 76),Z4251,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1408,Z5228,Z1408,Z1408⟩,⟨(R u109 Z2323 109),(R Z5829 u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7179 u35 35) u99 99),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z923,(R (R Z4523 u96 96) u103 103),Z923,Z923⟩,⟨Z1553,(R (R (R Z5404 u20 20) u56 56) u120 120),Z1553,Z1553⟩,⟨(R u113 Z2514 113),Z6156,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3401,(R (R Z7634 u35 35) u99 99),Z3401,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3489,(R (R Z7697 u35 35) u99 99),(R u1 Z18 1)⟩,⟨Z979,(R (R Z4575 u56 56) u120 120),Z979,Z979⟩,⟨(R Z1627 u16 16),Z5440,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2551 113),Z6362,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z183,Z3730,Z183,Z183⟩,⟨Z1140,(R (R Z4752 u20 20) u72 72),Z1140,Z1140⟩,⟨Z1956,(R (R Z5577 u56 56) u120 120),Z1956,Z1956⟩,⟨(R Z2783 u120 120),Z6614,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z375 u16 16),(R (R (R Z4035 u56 56) u72 72) u120 120),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1310,Z5110,Z1310,Z1310⟩,⟨Z2189,(R (R Z5729 u96 96) u103 103),Z2189,Z2189⟩,⟨Z3031,(R (R Z6992 u35 35) u99 99),Z3031,Z3031⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4322,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1454,(R Z5285 u103 103),Z1454,Z1454⟩,⟨(R u109 Z2360 109),(R (R Z5869 u56 56) u120 120),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3255,Z7324,Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z35,Z3540,(R (R Z7782 u35 35) u99 99),Z35⟩,⟨Z1025,Z4619,Z1025,Z1025⟩,⟨Z1751,(R (R Z5477 u56 56) u120 120),Z1751,Z1751⟩,⟨(R u113 Z2602 113),Z6444,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z263,Z3813,Z263,Z263⟩,⟨Z1172,(R Z4803 u72 72),Z1172,Z1172⟩,⟨Z1976,Z5618,Z1976,Z1976⟩,⟨(R Z2839 u103 103),(R (R Z6755 u35 35) u99 99),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4158 u103 103),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1353,Z5150,Z1353,Z1353⟩,⟨(R u44 Z2250 44),(R Z5751 u96 96),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3050,Z7083,Z3050,Z3050⟩⟩,⟨⟨(R Z747 u16 16),(R Z4391 u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1489 93),(R (R (R Z5323 u20 20) u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2398 45),Z6030,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u64 (R Z3285 u56 56) 64),Z7489,(R u64 (R Z3285 u56 56) 64),(R u64 (R Z3285 u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3591,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1042,Z4664,Z1042,Z1042⟩,⟨(R u44 Z1835 44),Z5516,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2668,(R (R Z6498 u35 35) u99 99),Z2668,Z2668⟩⟩,⟨⟨(R Z299 u72 72),Z3881,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1195,(R (R (R (R Z4855 u56 56) u72 72) u96 96) u120 120),Z1195,Z1195⟩,⟨(R Z2056 u56 56),Z5651,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z2973,Z6837,Z2973,Z2973⟩⟩,⟨⟨Z524,Z4216,Z524,Z524⟩,⟨Z1383,(R (R Z5188 u56 56) u120 120),Z1383,Z1383⟩,⟨(R u45 Z2307 45),Z5801,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u64 (R u44 Z3071 44) 64),(R (R Z7119 u35 35) u99 99),(R u64 (R u44 Z3071 44) 64),(R u64 (R u44 Z3071 44) 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4492,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1506 29),(R (R Z5368 u20 20) u96 96),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2495 49),Z6114,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3351,(R (R Z7569 u35 35) u99 99),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3671,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1114,Z4706,Z1114,Z1114⟩,⟨(R u45 Z1886 45),(R Z5540 u96 96),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2731,Z6560,Z2731,Z2731⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4007 u72 72) u96 96),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R (R (R Z1251 u72 72) u96 96) u120 120),Z5072,(R (R (R Z1251 u72 72) u96 96) u120 120),(R (R (R Z1251 u72 72) u96 96) u120 120)⟩,⟨(R u44 Z2140 44),(R (R Z5698 u56 56) u120 120),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2994,Z6905,Z2994,Z2994⟩⟩,⟨⟨(R u76 Z548 76),(R Z4260 u20 20),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1412,Z5242,Z1412,Z1412⟩,⟨(R u109 Z2328 109),(R Z5837 u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7221,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z930,(R Z4531 u96 96),Z930,Z930⟩,⟨(R u29 Z1557 29),(R Z5411 u20 20),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2518 113),Z6187,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3424,Z7641,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3496,(R (R Z7703 u35 35) u99 99),(R u65 Z22 65)⟩,⟨Z985,Z4587,Z985,Z985⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5447,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2555 113),Z6382,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3738,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1145,(R Z4777 u72 72),Z1145,Z1145⟩,⟨Z1962,(R (R Z5581 u56 56) u120 120),Z1962,Z1962⟩,⟨Z2787,Z6680,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z408 1),(R Z4047 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1323,Z5124,Z1323,Z1323⟩,⟨Z2234,(R (R (R Z5734 u56 56) u96 96) u120 120),Z2234,Z2234⟩,⟨Z3035,(R (R Z7003 u35 35) u99 99),Z3035,Z3035⟩⟩,⟨⟨(R Z694 u16 16),Z4336,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1468 29),(R (R Z5294 u56 56) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2364 109),Z5958,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3261 u128 128),(R (R Z7334 u35 35) u99 99),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3546,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1029,(R (R (R Z4634 u56 56) u103 103) u120 120),Z1029,Z1029⟩,⟨Z1759,(R (R (R Z5484 u56 56) u103 103) u120 120),Z1759,Z1759⟩,⟨(R u113 Z2614 113),Z6454,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z281,Z3830,Z281,Z281⟩,⟨Z1178,(R Z4812 u72 72),Z1178,Z1178⟩,⟨(R Z2000 u35 35),(R Z5627 u103 103),(R Z2000 u35 35),(R Z2000 u35 35)⟩,⟨(R u113 Z2928 113),Z6774,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4175 u56 56) u120 120),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1357,(R (R Z5161 u56 56) u120 120),Z1357,Z1357⟩,⟨(R u44 Z2259 44),(R Z5766 u103 103),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u64 Z3057 64),(R (R Z7098 u35 35) u99 99),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u80 Z758 80),Z4416,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1493 93),(R Z5342 u20 20),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2420 109),Z6050,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3320,(R (R Z7503 u35 35) u99 99),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3614,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1070 93),Z4676,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1856,Z5526,Z1856,Z1856⟩,⟨(R Z2675 u120 120),Z6520,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z305,Z3890,Z305,Z305⟩,⟨Z1199,(R (R (R Z4872 u56 56) u72 72) u120 120),Z1199,Z1199⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z5660 u96 96),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2979,Z6846,Z2979,Z2979⟩⟩,⟨⟨Z531,Z4227,Z531,Z531⟩,⟨Z1396,(R Z5196 u20 20),Z1396,Z1396⟩,⟨(R u109 Z2315 109),(R (R Z5811 u56 56) u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3087,(R (R Z7128 u35 35) u99 99),Z3087,Z3087⟩⟩,⟨⟨Z900,Z4504,Z900,Z900⟩,⟨(R u29 Z1510 29),(R Z5373 u20 20),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2506 113),Z6127,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3357,(R (R Z7588 u35 35) u99 99),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z148,Z3680,Z148,Z148⟩,⟨Z1121,(R (R Z4712 u56 56) u120 120),Z1121,Z1121⟩,⟨Z1924,Z5549,Z1924,Z1924⟩,⟨(R Z2755 u56 56),(R (R Z6572 u35 35) u99 99),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4015 u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1255 29),(R Z5079 u20 20),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2156,(R (R Z5704 u56 56) u120 120),Z2156,Z2156⟩,⟨Z2998,(R (R Z6923 u35 35) u99 99),Z2998,Z2998⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4276 u20 20),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1420,(R (R Z5254 u56 56) u120 120),Z1420,Z1420⟩,⟨(R u45 Z2332 45),(R (R Z5848 u56 56) u120 120),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3158,Z7235,Z3158,Z3158⟩⟩,⟨⟨Z934,(R (R (R Z4540 u56 56) u96 96) u120 120),Z934,Z934⟩,⟨(R u29 Z1567 29),(R Z5415 u20 20),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2522,(R (R Z6200 u35 35) u99 99),Z2522,Z2522⟩,⟨Z3452,Z7649,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3505,(R (R Z7736 u35 35) u99 99),(R u65 Z26 65)⟩,⟨Z1017,(R Z4592 u103 103),Z1017,Z1017⟩,⟨Z1723,(R Z5459 u96 96),Z1723,Z1723⟩,⟨Z2574,Z6410,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z232 65),Z3765,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1149,(R (R Z4785 u20 20) u72 72),Z1149,Z1149⟩,⟨Z1967,Z5593,Z1967,Z1967⟩,⟨(R Z2809 u56 56),(R (R Z6722 u35 35) u99 99),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u65 Z446 65),Z4132,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1330,(R (R Z5134 u56 56) u120 120),Z1330,Z1330⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z5740 u96 96),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3042,Z7041,Z3042,Z3042⟩⟩,⟨⟨(R u80 Z710 80),Z4342,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1476 29),(R (R Z5308 u56 56) u120 120),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2384 45),Z5980,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u64 Z3268 64),(R (R Z7353 u35 35) u99 99),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3566,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1034,(R Z4643 u103 103),Z1034,Z1034⟩,⟨Z1763,Z5500,Z1763,Z1763⟩,⟨(R Z2649 u56 56),Z6462,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z291,Z3855,Z291,Z291⟩,⟨Z1182,(R (R Z4818 u72 72) u103 103),Z1182,Z1182⟩,⟨Z2031,Z5635,Z2031,Z2031⟩,⟨Z2942,(R (R Z6820 u35 35) u99 99),Z2942,Z2942⟩⟩,⟨⟨(R u76 Z497 76),(R Z4190 u20 20),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1362,Z5173,Z1362,Z1362⟩,⟨(R u44 (R Z2267 u12 12) 44),(R (R Z5779 u56 56) u120 120),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨(R u44 Z3062 44),Z7108,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4438 u103 103),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1497 93),(R (R Z5352 u20 20) u96 96),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u64 (R u44 Z2447 44) 64),(R (R Z6066 u35 35) u99 99),(R u64 (R u44 Z2447 44) 64),(R u64 (R u44 Z2447 44) 64)⟩,⟨Z3325,(R (R Z7513 u35 35) u99 99),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3618,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1083 93),(R (R Z4680 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1865 u99 99) u108 108),Z5530,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R Z2679 u120 120),(R (R Z6535 u35 35) u99 99),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z310,(R Z3990 u72 72),Z310,Z310⟩,⟨Z1204,(R (R (R Z4885 u56 56) u72 72) u120 120),Z1204,Z1204⟩,⟨(R u109 Z2110 109),(R (R Z5676 u56 56) u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2985,(R (R Z6852 u35 35) u99 99),Z2985,Z2985⟩⟩,⟨⟨(R u76 Z539 76),(R (R Z4239 u56 56) u120 120),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1403,Z5217,Z1403,Z1403⟩,⟨(R u109 Z2319 109),(R (R (R Z5819 u56 56) u103 103) u120 120),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3101 u108 108) u128 128),(R (R Z7141 u35 35) u99 99),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨Z908,(R Z4516 u96 96),Z908,Z908⟩,⟨(R u93 Z1534 93),(R (R (R Z5386 u20 20) u56 56) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2510 113),Z6138,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3382,(R (R Z7600 u35 35) u99 99),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3691,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1132,(R (R Z4718 u56 56) u120 120),Z1132,Z1132⟩,⟨Z1940,(R Z5559 u103 103),Z1940,Z1940⟩,⟨Z2769,(R (R Z6584 u35 35) u99 99),Z2769,Z2769⟩⟩,⟨⟨Z359,(R Z4022 u72 72),Z359,Z359⟩,⟨(R u93 Z1281 93),(R Z5087 u20 20),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2179,(R Z5718 u96 96),Z2179,Z2179⟩,⟨Z3012,Z6971,Z3012,Z3012⟩⟩,⟨⟨(R u76 Z605 76),(R Z4286 u20 20),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R (R Z1439 u12 12) u20 20),(R Z5263 u96 96),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u45 Z2336 45),(R (R Z5858 u56 56) u120 120),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3206 u128 128),(R (R Z7259 u35 35) u99 99),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z959 u20 20),(R Z4547 u96 96),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1591 93),Z5426,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2526 49),Z6244,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3458,(R (R Z7656 u35 35) u99 99),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3465,Z7689,(R u1 Z9 1)⟩,⟨Z970,Z4566,Z970,Z970⟩,⟨(R Z1604 u96 96),Z5434,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u49 Z2532 49),Z6288,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u76 Z176 76),Z3726,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1137,Z4727,Z1137,Z1137⟩,⟨Z1951,(R (R Z5568 u56 56) u120 120),Z1951,Z1951⟩,⟨Z2780,(R (R Z6594 u35 35) u99 99),Z2780,Z2780⟩⟩,⟨⟨Z369,(R Z4032 u72 72),Z369,Z369⟩,⟨Z1304,(R (R Z5098 u56 56) u120 120),Z1304,Z1304⟩,⟨(R Z2186 u108 108),(R (R Z5726 u96 96) u103 103),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3028,Z6986,Z3028,Z3028⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4310 u20 20),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1448,(R (R Z5273 u56 56) u120 120),Z1448,Z1448⟩,⟨(R u109 Z2357 109),(R (R Z5865 u56 56) u120 120),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 Z3216 64),Z7312,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3533,(R (R Z7771 u35 35) u99 99),(R u65 Z31 65)⟩,⟨Z1022,Z4612,Z1022,Z1022⟩,⟨Z1737,(R Z5473 u103 103),Z1737,Z1737⟩,⟨(R u49 Z2586 49),Z6428,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z255,Z3797,Z255,Z255⟩,⟨Z1167,(R (R Z4794 u20 20) u72 72),Z1167,Z1167⟩,⟨Z1973,(R (R (R Z5604 u56 56) u96 96) u120 120),Z1973,Z1973⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z6739 u35 35) u99 99),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z465,Z4152,Z465,Z465⟩,⟨Z1347,(R Z5145 u96 96),Z1347,Z1347⟩,⟨(R u44 Z2245 44),(R (R (R Z5748 u56 56) u96 96) u120 120),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3047,(R (R Z7059 u35 35) u99 99),Z3047,Z3047⟩⟩,⟨⟨Z724,(R Z4379 u96 96),Z724,Z724⟩,⟨(R u93 Z1486 93),(R Z5317 u20 20),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2395 45),Z6008,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 Z3277 64),(R (R Z7366 u35 35) u99 99),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3582,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1039,(R (R Z4658 u56 56) u120 120),Z1039,Z1039⟩,⟨(R u44 Z1832 44),Z5506,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R (R Z2654 u20 20) u56 56),Z6488,(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩⟩,⟨⟨(R Z296 u72 72),Z3875,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1191,(R Z4835 u72 72),Z1191,Z1191⟩,⟨Z2039,(R (R Z5648 u56 56) u120 120),Z2039,Z2039⟩,⟨Z2965,(R (R Z6830 u35 35) u99 99),Z2965,Z2965⟩⟩,⟨⟨Z504,Z4206,Z504,Z504⟩,⟨Z1380,Z5184,Z1380,Z1380⟩,⟨(R u45 Z2302 45),(R Z5793 u103 103),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u44 Z3068 44),Z7115,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4478,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1503 29),(R Z5360 u20 20),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2490 49),Z6084,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3337,(R (R Z7536 u35 35) u99 99),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3637,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1107,Z4700,Z1107,Z1107⟩,⟨(R Z1870 u108 108),(R Z5537 u96 96),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2714 113),Z6552,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z340,(R Z3996 u72 72),Z340,Z340⟩,⟨(R (R Z1224 u20 20) u56 56),(R (R (R Z4900 u56 56) u72 72) u120 120),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z2133,(R (R Z5689 u56 56) u120 120),Z2133,Z2133⟩,⟨Z2990,Z6890,Z2990,Z2990⟩⟩,⟨⟨(R u76 Z545 76),(R Z4254 u20 20),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1409,Z5230,Z1409,Z1409⟩,⟨(R u109 Z2324 109),(R (R (R Z5832 u56 56) u103 103) u120 120),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7203,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z924,(R Z4526 u96 96),Z924,Z924⟩,⟨(R u29 Z1554 29),(R (R (R Z5408 u20 20) u56 56) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2515 113),Z6170,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3413,Z7635,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3491,(R (R Z7699 u35 35) u99 99),(R u65 Z19 65)⟩,⟨Z980,(R (R Z4576 u56 56) u120 120),Z980,Z980⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5441,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2552 113),(R (R Z6366 u35 35) u99 99),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u76 Z187 76),Z3732,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1142,(R (R (R Z4764 u56 56) u72 72) u120 120),Z1142,Z1142⟩,⟨Z1957,Z5578,Z1957,Z1957⟩,⟨(R Z2784 u120 120),Z6658,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z377 u16 16),(R (R (R Z4036 u56 56) u72 72) u120 120),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1315,(R (R Z5111 u56 56) u120 120),Z1315,Z1315⟩,⟨(R u44 Z2199 44),(R (R Z5731 u96 96) u103 103),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3032,Z6993,Z3032,Z3032⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4326 u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u76 Z1455 76),(R Z5287 u103 103),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2361 109),(R (R Z5870 u56 56) u120 120),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3258 u128 128),Z7326,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3542,(R (R Z7784 u35 35) u99 99),(R u1 Z36 1)⟩,⟨Z1026,(R Z4622 u103 103),Z1026,Z1026⟩,⟨Z1753,Z5478,Z1753,Z1753⟩,⟨(R u113 Z2603 113),Z6449,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z267,Z3816,Z267,Z267⟩,⟨Z1173,(R Z4804 u72 72),Z1173,Z1173⟩,⟨Z1987,Z5620,Z1987,Z1987⟩,⟨(R u49 Z2895 49),Z6758,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4159 u103 103),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1354,(R (R Z5153 u56 56) u120 120),Z1354,Z1354⟩,⟨(R u44 Z2253 44),(R Z5752 u96 96),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3051,(R (R Z7086 u35 35) u99 99),Z3051,Z3051⟩⟩,⟨⟨(R Z748 u16 16),Z4394,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1490 93),(R Z5327 u20 20),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2409 109),Z6034,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u64 (R Z3289 u56 56) 64),Z7491,(R u64 (R Z3289 u56 56) 64),(R u64 (R Z3289 u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3594,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1044 29),Z4667,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 Z1836 44),(R (R Z5517 u56 56) u120 120),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2669,(R (R Z6500 u35 35) u99 99),Z2669,Z2669⟩⟩,⟨⟨Z300,Z3885,Z300,Z300⟩,⟨Z1196,(R Z4861 u72 72),Z1196,Z1196⟩,⟨Z2067,(R (R Z5655 u96 96) u103 103),Z2067,Z2067⟩,⟨Z2975,(R (R Z6839 u35 35) u99 99),Z2975,Z2975⟩⟩,⟨⟨Z525,Z4220,Z525,Z525⟩,⟨Z1386,(R (R Z5189 u56 56) u120 120),Z1386,Z1386⟩,⟨(R u45 Z2312 45),(R (R Z5803 u56 56) u120 120),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u44 Z3072 44),Z7120,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4494,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1507 29),(R (R (R (R Z5369 u20 20) u56 56) u96 96) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2497 49),Z6118,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3352,Z7570,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3672,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1116,Z4708,Z1116,Z1116⟩,⟨(R u109 Z1905 109),(R Z5541 u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2734,Z6562,Z2734,Z2734⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4008 u72 72) u96 96),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R (R (R Z1252 u72 72) u96 96) u120 120),(R Z5073 u20 20),(R (R (R Z1252 u72 72) u96 96) u120 120),(R (R (R Z1252 u72 72) u96 96) u120 120)⟩,⟨(R u44 Z2150 44),Z5699,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2995,Z6906,Z2995,Z2995⟩⟩,⟨⟨Z557,(R Z4262 u20 20),Z557,Z557⟩,⟨Z1413,(R (R Z5243 u56 56) u120 120),Z1413,Z1413⟩,⟨Z2329,(R (R Z5839 u56 56) u120 120),Z2329,Z2329⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7227,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z931,(R Z4534 u96 96),Z931,Z931⟩,⟨(R u29 Z1564 29),(R (R (R Z5412 u20 20) u56 56) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2519 113),Z6190,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3427,(R (R Z7643 u35 35) u99 99),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3498,Z7710,(R u65 Z23 65)⟩,⟨Z986,Z4588,Z986,Z986⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5450 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2556 113),Z6390,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3741,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1146,(R (R (R Z4780 u56 56) u72 72) u120 120),Z1146,Z1146⟩,⟨Z1963,(R (R Z5582 u56 56) u120 120),Z1963,Z1963⟩,⟨Z2802,Z6696,Z2802,Z2802⟩⟩,⟨⟨Z429,Z4122,Z429,Z429⟩,⟨Z1327,Z5129,Z1327,Z1327⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z5735 u96 96),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3037,(R (R Z7004 u35 35) u99 99),Z3037,Z3037⟩⟩,⟨⟨(R Z695 u16 16),(R Z4338 u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1469 29),(R (R Z5299 u56 56) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2365 109),Z5962,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3263,Z7335,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3547,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1030,(R (R (R Z4635 u56 56) u103 103) u120 120),Z1030,Z1030⟩,⟨Z1760,(R (R Z5490 u56 56) u120 120),Z1760,Z1760⟩,⟨(R u113 Z2616 113),Z6456,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z282,Z3847,Z282,Z282⟩,⟨Z1179,(R Z4814 u72 72),Z1179,Z1179⟩,⟨Z2001,(R (R (R Z5628 u56 56) u103 103) u120 120),Z2001,Z2001⟩,⟨(R u113 Z2933 113),(R (R Z6797 u35 35) u99 99),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4176 u56 56) u120 120),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1358,Z5162,Z1358,Z1358⟩,⟨(R u44 (R Z2264 u12 12) 44),(R Z5767 u103 103),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨(R u64 (R u44 Z3058 44) 64),Z7099,(R u64 (R u44 Z3058 44) 64),(R u64 (R u44 Z3058 44) 64)⟩⟩,⟨⟨Z776,(R Z4426 u96 96),Z776,Z776⟩,⟨(R u93 Z1494 93),(R Z5345 u20 20),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2421 109),Z6054,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3322,Z7508,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z88,Z3615,Z88,Z88⟩,⟨(R u93 Z1076 93),(R (R Z4677 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1857,Z5527,Z1857,Z1857⟩,⟨(R Z2676 u120 120),Z6524,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z306,(R Z3979 u72 72),Z306,Z306⟩,⟨Z1200,(R Z4873 u72 72),Z1200,Z1200⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z5662 u96 96),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2982,(R (R Z6848 u35 35) u99 99),Z2982,Z2982⟩⟩,⟨⟨(R Z535 u12 12),Z4230,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1400,(R (R Z5197 u20 20) u96 96),Z1400,Z1400⟩,⟨(R u109 Z2316 109),(R (R Z5812 u56 56) u120 120),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3093,(R (R Z7137 u35 35) u99 99),Z3093,Z3093⟩⟩,⟨⟨Z901,Z4510,Z901,Z901⟩,⟨(R u93 Z1531 93),(R Z5375 u20 20),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2507 113),Z6130,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3359,Z7594,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z154,Z3682,Z154,Z154⟩,⟨Z1122,(R (R Z4714 u56 56) u120 120),Z1122,Z1122⟩,⟨Z1934,Z5550,Z1934,Z1934⟩,⟨(R Z2756 u56 56),(R (R Z6578 u35 35) u99 99),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z354,(R Z4016 u72 72),Z354,Z354⟩,⟨(R u29 Z1260 29),(R Z5081 u20 20),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2161,Z5705,Z2161,Z2161⟩,⟨Z2999,Z6929,Z2999,Z2999⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z4280 u20 20),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1426,Z5257,Z1426,Z1426⟩,⟨(R u45 Z2333 45),(R (R Z5849 u56 56) u120 120),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 Z3169 64),(R (R Z7239 u35 35) u99 99),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z936,(R Z4542 u96 96),Z936,Z936⟩,⟨(R u29 Z1568 29),(R Z5416 u20 20),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2523 49),Z6210,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3454,(R (R Z7652 u35 35) u99 99),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3506,(R (R Z7737 u35 35) u99 99),(R u65 Z27 65)⟩,⟨Z1018,Z4595,Z1018,Z1018⟩,⟨Z1730,(R (R (R Z5460 u56 56) u96 96) u120 120),Z1730,Z1730⟩,⟨Z2575,(R (R Z6414 u35 35) u99 99),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z233 65),Z3767,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1154,(R (R Z4787 u20 20) u72 72),Z1154,Z1154⟩,⟨Z1968,(R (R Z5594 u56 56) u120 120),Z1968,Z1968⟩,⟨Z2828,Z6723,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z447 65),Z4136,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1332,(R Z5141 u96 96),Z1332,Z1332⟩,⟨(R (R Z2240 u99 99) u108 108),(R (R (R Z5743 u56 56) u96 96) u120 120),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3043,Z7042,Z3043,Z3043⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z4354 u56 56) u120 120),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1477 29),(R (R Z5309 u56 56) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2385 45),Z5990,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u64 Z3270 64),Z7359,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3572,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1035,(R Z4646 u103 103),Z1035,Z1035⟩,⟨Z1818,Z5502,Z1818,Z1818⟩,⟨(R (R Z2650 u20 20) u56 56),Z6470,(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩⟩,⟨⟨Z292,Z3861,Z292,Z292⟩,⟨Z1184,(R (R (R Z4822 u56 56) u72 72) u120 120),Z1184,Z1184⟩,⟨Z2032,(R (R Z5639 u56 56) u120 120),Z2032,Z2032⟩,⟨Z2946,Z6821,Z2946,Z2946⟩⟩,⟨⟨(R u76 Z498 76),(R Z4192 u20 20),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1368,(R (R Z5174 u56 56) u120 120),Z1368,Z1368⟩,⟨(R u44 (R Z2268 u12 12) 44),(R (R Z5783 u56 56) u120 120),(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨(R u64 (R u44 Z3064 44) 64),(R (R Z7109 u35 35) u99 99),(R u64 (R u44 Z3064 44) 64),(R u64 (R u44 Z3064 44) 64)⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4450,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u93 Z1499 93),(R Z5353 u20 20),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u64 (R u44 Z2452 44) 64),(R (R Z6068 u35 35) u99 99),(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,⟨Z3327,(R (R Z7522 u35 35) u99 99),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3620,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1091,Z4683,Z1091,Z1091⟩,⟨(R (R Z1866 u99 99) u108 108),Z5531,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R Z2680 u120 120),(R (R Z6536 u35 35) u99 99),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z314,(R Z3991 u72 72),Z314,Z314⟩,⟨Z1209,(R (R (R Z4890 u56 56) u72 72) u120 120),Z1209,Z1209⟩,⟨(R u109 Z2115 109),(R Z5680 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2986,(R (R Z6853 u35 35) u99 99),Z2986,Z2986⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4240 u56 56) u120 120),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1404,(R (R Z5218 u56 56) u120 120),Z1404,Z1404⟩,⟨(R u109 Z2320 109),(R Z5823 u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3102 u108 108),(R (R Z7142 u35 35) u99 99),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z920,(R Z4518 u96 96),Z920,Z920⟩,⟨(R u93 Z1535 93),(R Z5389 u20 20),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2511 113),Z6146,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3392,(R (R Z7601 u35 35) u99 99),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3707,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1133,(R (R Z4719 u56 56) u120 120),Z1133,Z1133⟩,⟨Z1943,(R Z5561 u103 103),Z1943,Z1943⟩,⟨Z2770,(R (R Z6586 u35 35) u99 99),Z2770,Z2770⟩⟩,⟨⟨Z360,(R Z4023 u72 72),Z360,Z360⟩,⟨(R u93 Z1286 93),Z5090,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2182,(R Z5719 u96 96),Z2182,Z2182⟩,⟨Z3018,(R (R Z6973 u35 35) u99 99),Z3018,Z3018⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4294 u20 20),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1441,(R (R (R Z5264 u56 56) u96 96) u120 120),Z1441,Z1441⟩,⟨(R u45 Z2337 45),(R (R Z5859 u56 56) u120 120),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3207 u128 128),(R (R Z7262 u35 35) u99 99),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z960 u20 20),(R Z4550 u96 96),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1592 93),(R (R Z5427 u56 56) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2528 49),Z6248,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3460,(R (R Z7657 u35 35) u99 99),Z3460,Z3460⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32418 ok32418)
