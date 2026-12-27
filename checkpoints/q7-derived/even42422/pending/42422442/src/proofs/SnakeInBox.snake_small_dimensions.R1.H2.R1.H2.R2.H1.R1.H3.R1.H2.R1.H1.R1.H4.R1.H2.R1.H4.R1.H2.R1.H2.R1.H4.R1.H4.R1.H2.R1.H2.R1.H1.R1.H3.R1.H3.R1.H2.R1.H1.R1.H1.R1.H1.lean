import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s27147 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391869) (lf 57349) (lf 57349)) (node (lf 120958896808084) (lf 112161729380396) (lf 120958896808084) (lf 120958896808084)) (node (lf 4094009373) (lf 1933420) (lf 4094009373) (lf 4094009373)) (lf 16443613413)) (node (node (lf 13490069641) (lf 7822284257551779889168) (lf 13490069641) (lf 13490069641)) (node (lf 1400875) (lf 9371900851529957670964) (lf 1400875) (lf 1400875)) (lf 126458200121478) (lf 139654017663206)) (node (node (lf 9346855575561) (lf 112160387203096) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737416605713) (lf 117661435084876) (lf 35737416605713) (lf 35737416605713)) (lf 114912724066449) (lf 1720444884026638398)) (node (node (lf 117110136283269) (lf 94568603549726) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104730989123407855638) (lf 82472901722126) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 122060556353738) (lf 3506491))) (node (node (node (lf 10000343173) (lf 7084234350616960499728) (lf 10000343173) (lf 10000343173)) (node (lf 1315106070263537668) (lf 98967723868206) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 4228309023) (lf 9076734929752535203888) (lf 4228309023) (lf 4228309023)) (lf 15638257863)) (node (node (lf 15944059559941) (lf 6420169582758764707864) (lf 15944059559941) (lf 15944059559941)) (node (lf 26941055082509) (lf 7896125297933001785398) (lf 26941055082509) (lf 26941055082509)) (lf 114912455614601) (lf 7852564533)) (node (node (lf 114908697059469) (lf 6420241642551826022428) (lf 114908697059469) (lf 114908697059469)) (node (lf 12282405043) (lf 6493884492663606050824) (lf 12282405043) (lf 12282405043)) (lf 16309182611) (lf 3178761)) (node (node (lf 87421443301523) (lf 100066161770526) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653869361651826838) (lf 7674674278363839266836) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14832803997) (lf 3457357))) (node (node (node (lf 4764852231) (lf 7084261372214724771856) (lf 4764852231) (lf 4764852231)) (node (lf 1324114369164140550) (lf 9371864819434403758126) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 11806208975238779568176) (lf 129757942218856) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 15638241481)) (node (node (lf 112710479126669) (lf 7527046284777389129752) (lf 112710479126669) (lf 112710479126669)) (node (lf 130303739076749) (lf 109964048269376) (lf 130303739076749) (lf 130303739076749)) (lf 128656552321162) (lf 13798700558169410289718)) (node (node (lf 10134659219) (lf 6715425576528734748700) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337380) (lf 129751499767816) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 9003002017000365523092) (lf 3522845)) (node (node (lf 6715326495144419672198) (lf 1294366) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416639129) (lf 108862657576996) (lf 12416639129) (lf 12416639129)) (lf 1843297) (lf 3473761))) (node (node (node (lf 13745036271621) (lf 95667175669776) (lf 13745036271621) (lf 13745036271621)) (node (lf 15637880999) (lf 7896071253637961613364) (lf 15637880999) (lf 15637880999)) (lf 117111747289221) (lf 7315693645)) (node (node (lf 25840603750407) (lf 98966247473176) (lf 25840603750407) (lf 25840603750407)) (node (lf 91277957943850287122169870) (lf 9371864833728054919240) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 130306960629957) (lf 16577896681)) (node (node (lf 83418980840614172431630340) (lf 7822320292945868685340) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 6936804533563976614036) (lf 6493893502061884063756) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1108007568553951382) (lf 3375405)) (node (node (lf 101715094462601) (lf 98967589650476) (lf 101715094462601) (lf 101715094462601)) (node (lf 1414164371881738282) (lf 114361557975096) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 1990887) (lf 3260783)))) (node (node (node (node (lf 1204357) (lf 3506557) (lf 1204357) (lf 1204357)) (node (lf 1288081172555022350) (lf 9371864818334892130348) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 12953559213) (lf 135255768875116) (lf 12953559213) (lf 12953559213)) (lf 16443547813)) (node (node (lf 5033287691) (lf 109960827043856) (lf 5033287691) (lf 5033287691)) (node (lf 11745468587) (lf 7527136373262611120182) (lf 11745468587) (lf 11745468587)) (lf 40136939708425) (lf 7986913395)) (node (node (lf 44531361898505) (lf 1245208) (lf 44531361898505) (lf 44531361898505)) (node (lf 97318524526737) (lf 1736788) (lf 97318524526737) (lf 97318524526737)) (lf 114912656949392) (lf 1148553160883421374)) (node (node (lf 7822230218758660702340) (lf 7527055295275178770462) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101717107957911) (lf 114358739402766) (lf 101717107957911) (lf 101717107957911)) (lf 794717) (lf 3408193))) (node (node (node (lf 11074117765) (lf 83572547584016) (lf 11074117765) (lf 11074117765)) (node (lf 12148056197) (lf 7527091332868290822190) (lf 12148056197) (lf 12148056197)) (node (lf 8523341855) (lf 114361557975096) (lf 8523341855) (lf 8523341855)) (lf 16040911015)) (node (node (lf 42334217805837) (lf 85772107743256) (lf 42334217805837) (lf 42334217805837)) (node (lf 90671650296583557193433100) (lf 117659958689846) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 128106595131529) (lf 16443662517)) (node (node (lf 97316510998665) (lf 7379472334386467536924) (lf 97316510998665) (lf 97316510998665)) (node (lf 16308953267) (lf 7674485120582419595272) (lf 16308953267) (lf 16308953267)) (lf 12544308438262509879364) (lf 3326223)) (node (node (lf 100615985504407) (lf 105563719991326) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737953558553) (lf 1228822) (lf 35737953558553) (lf 35737953558553)) (lf 6510338135) (lf 3277139))) (node (node (node (lf 9597689991) (lf 9371657637358869921808) (lf 9597689991) (lf 9597689991)) (node (lf 12282290311) (lf 1425454) (lf 12282290311) (lf 12282290311)) (lf 1441187619047669808) (lf 7315742763)) (node (node (lf 112711552835717) (lf 94568200896536) (lf 112711552835717) (lf 112711552835717)) (node (lf 8707709976289488486540) (lf 116561118134336) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 44535388872717) (lf 17114783975)) (node (node (lf 14161207443) (lf 98966515908636) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740181) (lf 7674638242969750470664) (lf 101716973740181) (lf 101716973740181)) (lf 65426780905495) (lf 3490079)) (node (node (lf 7896026205551489900678) (lf 117658348077086) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12416622745) (lf 96768163708966) (lf 12416622745) (lf 12416622745)) (lf 1585320401457348688) (lf 3195235))) (node (node (node (lf 9731907719) (lf 7822230214356251344912) (lf 9731907719) (lf 9731907719)) (node (lf 12416491657) (lf 7822320306140008218676) (lf 12416491657) (lf 12416491657)) (lf 1026937276696404100) (lf 130307900154029)) (node (node (lf 87420906365063) (lf 7822239225953552613400) (lf 87420906365063) (lf 87420906365063)) (node (lf 105015105872015) (lf 1638472) (lf 105015105872015) (lf 105015105872015)) (lf 8707800064226900869260) (lf 2007273)) (node (node (lf 99516339626131) (lf 116558702215196) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857884217955877012) (lf 90169349013516) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 761939) (lf 3211569)) (node (node (lf 101165338640532) (lf 7527091331768779194412) (lf 101165338640532) (lf 101165338640532)) (node (lf 1564851) (lf 1605700) (lf 1564851) (lf 1564851)) (lf 7852597349) (lf 3482023)))) (node (node (node (node (lf 80273610948740) (lf 3408255) (lf 80273610948740) (lf 80273610948740)) (node (lf 122606218043535) (lf 139649520484396) (lf 122606218043535) (lf 122606218043535)) (node (lf 12684992669) (lf 107763280150566) (lf 12684992669) (lf 12684992669)) (lf 7449944167)) (node (node (lf 13624254603) (lf 116557896908816) (lf 13624254603) (lf 13624254603)) (node (lf 15772016811) (lf 9371810780636921724982) (lf 15772016811) (lf 15772016811)) (lf 57729796874309) (lf 16577880275)) (node (node (lf 44533509398541) (lf 117657945423896) (lf 44533509398541) (lf 44533509398541)) (node (lf 12953460909) (lf 1835104) (lf 12953460909) (lf 12953460909)) (lf 1728595) (lf 17047486656)) (node (node (lf 17044108140563) (lf 6715425577628246376478) (lf 17044108140563) (lf 17044108140563)) (node (lf 100617327796375) (lf 7674638246268285353998) (lf 100617327796375) (lf 100617327796375)) (lf 6241820701) (lf 3547567))) (node (node (node (lf 13221798021) (lf 85771570872336) (lf 13221798021) (lf 13221798021)) (node (lf 125906229502117) (lf 9371765740242601426990) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292335) (lf 129755526299716) (lf 12819292335) (lf 12819292335)) (lf 9076870068535266164902)) (node (node (lf 112709673787531) (lf 6420178589958019465240) (lf 112709673787531) (lf 112709673787531)) (node (lf 90673421238059478307602444) (lf 116560447045686) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 1044949476249747592) (lf 134705544077493)) (node (node (lf 936828446616682632) (lf 94568469331996) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 31339638579221) (lf 91268592222216) (lf 31339638579221) (lf 31339638579221)) (lf 117112149942421) (lf 3277077)) (node (node (lf 118209782161559) (lf 8265042151815214858270) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639157) (lf 96767089967126) (lf 12416639157) (lf 12416639157)) (lf 6376054815) (lf 3359063))) (node (node (node (lf 10134610055) (lf 7084324422609508073488) (lf 10134610055) (lf 10134610055)) (node (lf 127005875364007) (lf 9371900848231422787630) (lf 127005875364007) (lf 127005875364007)) (lf 46734412161093) (lf 15906726059)) (node (node (lf 7527046280383705464964) (lf 7527055291976643887128) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941189349415) (lf 7896161332227578953792) (lf 26941189349415) (lf 26941189349415)) (lf 114912724082885) (lf 16577781943)) (node (node (lf 29139004465171) (lf 100066027552796) (lf 29139004465171) (lf 29139004465171)) (node (lf 103916265447589) (lf 107761266884616) (lf 103916265447589) (lf 103916265447589)) (lf 118211661586583) (lf 3309861)) (node (node (lf 31337759301653) (lf 6715398563727063498796) (lf 31337759301653) (lf 31337759301653)) (node (lf 1581241) (lf 130853024677926) (lf 1581241) (lf 1581241)) (lf 15101305041) (lf 3178857))) (node (node (node (lf 84122371432581) (lf 7379517363785671557136) (lf 84122371432581) (lf 84122371432581)) (node (lf 15637815433) (lf 7896125296833490157620) (lf 15637815433) (lf 15637815433)) (lf 1468229558448218118) (lf 130307833036972)) (node (node (lf 96217938911367) (lf 7822284261949826400280) (lf 96217938911367) (lf 96217938911367)) (node (lf 8781442908838841073806) (lf 9371954905720602493000) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1712209) (lf 135256306679992)) (node (node (lf 99516339658901) (lf 7896161312436369653788) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339772698647) (lf 129751768203276) (lf 31339772698647) (lf 31339772698647)) (lf 680011) (lf 3391797)) (node (node (lf 1286173) (lf 100067101294636) (lf 1286173) (lf 1286173)) (node (lf 1548349) (lf 127556637229126) (lf 1548349) (lf 1548349)) (lf 7315693637) (lf 3228023)))) (node (node (node (node (lf 1409392645) (lf 5756068777307456864272) (lf 1409392645) (lf 1409392645)) (node (lf 122058542669966) (lf 117659287601196) (lf 122058542669966) (lf 122058542669966)) (node (lf 4362592303) (lf 7674737344151785357360) (lf 4362592303) (lf 4362592303)) (lf 7449927751)) (node (node (lf 909820592747806859) (lf 116557896908816) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 26941055131685) (lf 109963377180726) (lf 26941055131685) (lf 26941055131685)) (lf 114912455614661) (lf 2007157)) (node (node (lf 10035389090457605750792) (lf 7084261378811794538524) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 864788446912544912) (lf 139652204838996) (lf 864788446912544912) (lf 864788446912544912)) (lf 16309199059) (lf 3293443)) (node (node (lf 30238650327059) (lf 9371756724247253647390) (lf 30238650327059) (lf 30238650327059)) (node (lf 7010591510958326464662) (lf 101165002326036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15101305045) (lf 3162439))) (node (node (node (lf 2617319431) (lf 6346391609265000529936) (lf 2617319431) (lf 2617319431)) (node (lf 56628540203047) (lf 9371810776238875213870) (lf 56628540203047) (lf 56628540203047)) (node (lf 17114325167) (lf 127556637229126) (lf 17114325167) (lf 17114325167)) (lf 197919140266056)) (node (node (lf 86321394720901) (lf 9371657641756916432920) (lf 86321394720901) (lf 86321394720901)) (node (lf 97318390243469) (lf 9371954895824997842998) (lf 97318390243469) (lf 97318390243469)) (lf 1486246156249423882) (lf 69826975162455)) (node (node (lf 936845489248239752) (lf 7527055294175667142684) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 64325255864357) (lf 108860778528776) (lf 64325255864357) (lf 64325255864357)) (lf 1098999269653364932) (lf 3375389)) (node (node (lf 100615985488007) (lf 112160789856286) (lf 100615985488007) (lf 100615985488007)) (node (lf 106115288719513) (lf 114359276273686) (lf 106115288719513) (lf 106115288719513)) (lf 15101321375) (lf 3318163))) (node (node (node (lf 13355901063) (lf 9371720687753653223440) (lf 13355901063) (lf 13355901063)) (node (lf 12416589991) (lf 100067638165556) (lf 12416589991) (lf 12416589991)) (lf 112713432342661) (lf 1071986469458493610)) (node (node (lf 1171471) (lf 9371729699350954491928) (lf 1171471) (lf 1171471)) (node (lf 61026184060967) (lf 9371909865326282195008) (lf 61026184060967) (lf 61026184060967)) (lf 121510062301381) (lf 140204310323415)) (node (node (lf 46732801155093) (lf 7822284264148849655836) (lf 46732801155093) (lf 46732801155093)) (node (lf 103915996881045) (lf 129751499767816) (lf 103915996881045) (lf 103915996881045)) (lf 135804653068439) (lf 3309863)) (node (node (lf 1261038683667218452) (lf 6715425585324827770924) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 499763) (lf 129754184122416) (lf 499763) (lf 499763)) (lf 1892581) (lf 3342697))) (node (node (node (lf 110511187370117) (lf 100065222246416) (lf 110511187370117) (lf 110511187370117)) (node (lf 1044931881714614408) (lf 117659824472116) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 126458200129735) (lf 69826438291503)) (node (node (lf 783713206245908618) (lf 109961363914776) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1450033) (lf 139651667968076) (lf 1450033) (lf 1450033)) (lf 53331750363153) (lf 1711431637323710524)) (node (node (lf 117110136316053) (lf 9371909845535072895004) (lf 117110136316053) (lf 117110136316053)) (node (lf 65424633258007) (lf 107761535320076) (lf 65424633258007) (lf 65424633258007)) (lf 1810635) (lf 3506487)) (node (node (lf 1279072875734867980) (lf 9371810775139363586092) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 532541) (lf 129756331606096) (lf 532541) (lf 532541)) (lf 15906709733) (lf 3449251))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3416479) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 120958896808076) (lf 7822338316140471222316) (lf 120958896808076) (lf 120958896808076)) (node (lf 499757) (lf 1949806) (lf 499757) (lf 499757)) (lf 15906676933)) (node (node (lf 13490135177) (lf 105562780467216) (lf 13490135177) (lf 13490135177)) (node (lf 3154485291) (lf 117659824472116) (lf 3154485291) (lf 3154485291)) (lf 1646665) (lf 131407344877742)) (node (node (lf 26939175854093) (lf 7896125281440327368728) (lf 26939175854093) (lf 26939175854093)) (node (lf 1369121227842879504) (lf 9371909871923351961676) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 123709085556881) (lf 17114783983)) (node (node (lf 6641530511650192507012) (lf 9371720695450234617886) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93696104703966975552176150) (lf 82472901722126) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1810525) (lf 3522875))) (node (node (node (lf 11074084997) (lf 7526956208386795044880) (lf 11074084997) (lf 11074084997)) (node (lf 12148121765) (lf 98967723868206) (lf 12148121765) (lf 12148121765)) (node (lf 8523341879) (lf 127555160834096) (lf 8523341879) (lf 8523341879)) (lf 15638257831)) (node (node (lf 24740957921293) (lf 6715317487938654404632) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926672416805) (lf 112162400469046) (lf 59926672416805) (lf 59926672416805)) (lf 128106595147913) (lf 7852433461)) (node (node (lf 97316511015049) (lf 6641602571436743295004) (lf 97316511015049) (lf 97316511015049)) (node (lf 12148170899) (lf 7674476113383164837896) (lf 12148170899) (lf 12148170899)) (lf 1089988771796639890) (lf 3211529)) (node (node (lf 100615582834835) (lf 100066161770526) (lf 100615582834835) (lf 100615582834835)) (node (lf 1515577) (lf 101165136543766) (lf 1515577) (lf 1515577)) (lf 14832738461) (lf 3178833))) (node (node (node (lf 2617434119) (lf 86871082516496) (lf 2617434119) (lf 2617434119)) (node (lf 12282355879) (lf 116559910174766) (lf 12282355879) (lf 12282355879)) (lf 11806208975238779568176) (lf 1908965)) (node (node (lf 112711552868493) (lf 94568200896536) (lf 112711552868493) (lf 112711552868493)) (node (lf 6936768500368374268044) (lf 112163071557696) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1679437) (lf 17114783987)) (node (node (lf 12013707411) (lf 7379508363183486566428) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593337364) (lf 130851011411976) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1098999269653250196) (lf 3359007)) (node (node (lf 7895918115861830975622) (lf 139648580960286) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953526453) (lf 114360215797796) (lf 12953526453) (lf 12953526453)) (lf 1585320401457348688) (lf 3490145))) (node (node (node (lf 40133852274697) (lf 9371729694952907980816) (lf 40133852274697) (lf 40133852274697)) (node (lf 15637733513) (lf 105565196386356) (lf 15637733513) (lf 15637733513)) (lf 1026937276964864197) (lf 7315693613)) (node (node (lf 9961448974183116652550) (lf 9371756720948718764056) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 131403519221903) (lf 116561655005256) (lf 131403519221903) (lf 131403519221903)) (lf 130305886822541) (lf 16577896633)) (node (node (lf 86321931657363) (lf 109961632350236) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002857885867424759972) (lf 7674485122781442850828) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1108003719927611542) (lf 3391789)) (node (node (lf 101715094446217) (lf 9371756731943835041836) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564861) (lf 1507384) (lf 1564861) (lf 1564861)) (lf 1990891) (lf 3285391)))) (node (node (node (node (lf 1138823) (lf 3539325) (lf 1138823) (lf 1138823)) (node (lf 1288081174635470870) (lf 116559775957036) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 12953559197) (lf 7305703376888051138596) (lf 12953559197) (lf 12953559197)) (lf 15369543845)) (node (node (lf 5033517067) (lf 112159850332176) (lf 5033517067) (lf 5033517067)) (node (lf 11611234443) (lf 105565330604086) (lf 11611234443) (lf 11611234443)) (lf 57729796874311) (lf 7852679219)) (node (node (lf 44533509398543) (lf 139648178307096) (lf 44533509398543) (lf 44533509398543)) (node (lf 12953460911) (lf 139652204838996) (lf 12953460911) (lf 12953460911)) (lf 123159329734800) (lf 2089185)) (node (node (lf 7822230220957683957892) (lf 95668115193886) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015777091735) (lf 1163278) (lf 105015777091735) (lf 105015777091735)) (lf 6510321693) (lf 3473729))) (node (node (node (lf 13221601413) (lf 9371630615761105649680) (lf 13221601413) (lf 13221601413)) (node (lf 15369412773) (lf 100067235512366) (lf 15369412773) (lf 15369412773)) (node (lf 12953575607) (lf 108864805060676) (lf 12953575607) (lf 12953575607)) (lf 16577781959)) (node (node (lf 81000834017446539126980612) (lf 7895909108658213191704) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90673421238059478307651620) (lf 1490998) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1044949476249747652) (lf 16443547861)) (node (node (lf 114908697043081) (lf 7527046286976412385308) (lf 114908697043081) (lf 114908697043081)) (node (lf 16308920467) (lf 81372987424776) (lf 16308920467) (lf 16308920467)) (lf 12544200348022960848916) (lf 3408145)) (node (node (lf 118208171548823) (lf 7527172388865490616350) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737953542169) (lf 90170020102166) (lf 35737953542169) (lf 35737953542169)) (lf 8523620447) (lf 3391829))) (node (node (node (lf 10134560903) (lf 6420241635954756255760) (lf 10134560903) (lf 10134560903)) (node (lf 15503646887) (lf 139649654702126) (lf 15503646887) (lf 15503646887)) (lf 1441187618913452080) (lf 7449960523)) (node (node (lf 112711552966797) (lf 9371720692151699734552) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709974640019669132) (lf 117660629778496) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 59928820162573) (lf 17114783959)) (node (node (lf 14161436819) (lf 9371756723147742019612) (lf 14161436819) (lf 14161436819)) (node (lf 99517816152213) (lf 96766150443016) (lf 99517816152213) (lf 99517816152213)) (lf 12617996332616565440534) (lf 3522847)) (node (node (lf 7896026205551422750854) (lf 9371909846634584522782) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1515701) (lf 108862791794726) (lf 1515701) (lf 1515701)) (lf 193520556818512) (lf 3228003))) (node (node (node (lf 10268778631) (lf 98965710602256) (lf 10268778631) (lf 10268778631)) (node (lf 15637880997) (lf 8265042163909842763828) (lf 15637880997) (lf 15637880997)) (lf 1026937276964839556) (lf 130307497500845)) (node (node (lf 96216999387271) (lf 100065759117336) (lf 96216999387271) (lf 96216999387271)) (node (lf 131403384938639) (lf 139651399532616) (lf 131403384938639) (lf 131403384938639)) (lf 8707854109071898132620) (lf 2007225)) (node (node (lf 117108525670547) (lf 117658213859356) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857885867424645268) (lf 96766418878476) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 761931) (lf 3244337)) (node (node (lf 828746454143238280) (lf 100067101294636) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564843) (lf 127556503011396) (lf 1564843) (lf 1564843)) (lf 7047258181) (lf 3277173)))) (node (node (node (node (lf 1409359877) (lf 3441023) (lf 1409359877) (lf 1409359877)) (node (lf 104464276177038) (lf 7896161321232462676012) (lf 104464276177038) (lf 104464276177038)) (node (lf 864795044384964764) (lf 101166881374256) (lf 864795044384964764) (lf 864795044384964764)) (lf 7047274567)) (node (node (lf 11476787339) (lf 117657408552976) (lf 11476787339) (lf 11476787339)) (node (lf 15771984011) (lf 7527172402059630149686) (lf 15771984011) (lf 15771984011)) (lf 44535120437257) (lf 16577880243)) (node (node (lf 44533509398537) (lf 139648178307096) (lf 44533509398537) (lf 44533509398537)) (node (lf 11879686289) (lf 2080894) (lf 11879686289) (lf 11879686289)) (lf 5839167571) (lf 3162371)) (node (node (lf 30238650343447) (lf 7527082316872943042590) (lf 30238650343447) (lf 30238650343447)) (node (lf 135801968418967) (lf 82473304375316) (lf 135801968418967) (lf 135801968418967)) (lf 761933) (lf 3195205))) (node (node (node (lf 7231862348606289805445) (lf 7822122127965194256400) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125906229436549) (lf 105564793733166) (lf 125906229436549) (lf 125906229436549)) (node (lf 12819292319) (lf 130855037943876) (lf 12819292319) (lf 12819292319)) (lf 1908841)) (node (node (lf 95118293049483) (lf 7379409281792660979736) (lf 95118293049483) (lf 95118293049483)) (node (lf 97318390292645) (lf 9371900852629469298742) (lf 97318390292645) (lf 97318390292645)) (lf 1044949476249731208) (lf 1103514964915290292)) (node (node (lf 7674638247921714299016) (lf 9371720694350722990108) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 64325255864371) (lf 96766150443016) (lf 64325255864371) (lf 64325255864371)) (lf 134705007206597) (lf 3211543)) (node (node (lf 100615985488019) (lf 9371846796239801221150) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107974297) (lf 101165136543766) (lf 101717107974297) (lf 101717107974297)) (lf 8523603999) (lf 3490135))) (node (node (node (lf 11208351879) (lf 7527046280379342618640) (lf 11208351879) (lf 11208351879)) (node (lf 1035927981531652230) (lf 117659421818926) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 11953940561512800755716) (lf 16040943819)) (node (node (lf 7527046286980976582794) (lf 95667712540696) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941189349391) (lf 116561118134336) (lf 26941189349391) (lf 26941189349391)) (lf 130306155323595) (lf 16577650871)) (node (node (lf 46731190509587) (lf 7822239228152575868956) (lf 46731190509587) (lf 46731190509587)) (node (lf 103916265447573) (lf 108860778528776) (lf 103916265447573) (lf 103916265447573)) (lf 135804116164759) (lf 3162407)) (node (node (lf 31337759301641) (lf 95669054717996) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953526425) (lf 108863462883376) (lf 12953526425) (lf 12953526425)) (lf 123709958095056) (lf 3211625))) (node (node (node (lf 9731907717) (lf 7527091316375616405520) (lf 9731907717) (lf 9731907717)) (node (lf 15637880969) (lf 112162266251316) (lf 15637880969) (lf 15637880969)) (lf 127008023060679) (lf 130307430383788)) (node (node (lf 6420178585566483398790) (lf 7896071238244798824472) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959783715651726) (lf 139651399532616) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 53331750395977) (lf 208914994790460)) (node (node (lf 117108525703317) (lf 116558702215196) (lf 117108525703317) (lf 117108525703317)) (node (lf 65424767508519) (lf 7305649320498383061004) (lf 65424767508519) (lf 65424767508519)) (lf 1558297154291384394) (lf 3424565)) (node (node (lf 1279055281468375052) (lf 9371765739143089799212) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 4362575925) (lf 134153707094086) (lf 4362575925) (lf 4362575925)) (lf 7315693605) (lf 3252619)))) (node (node (node (node (lf 2483134469) (lf 6346364587667236257808) (lf 2483134469) (lf 2483134469)) (node (lf 999903581552427150) (lf 139649520484396) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4362592287) (lf 108863462883376) (lf 4362592287) (lf 4362592287)) (lf 7986798631)) (node (node (lf 1155085) (lf 117657408552976) (lf 1155085) (lf 1155085)) (node (lf 59926672416811) (lf 9371846809433940754486) (lf 59926672416811) (lf 59926672416811)) (lf 128106595147973) (lf 7852679253)) (node (node (lf 10035389090457605734408) (lf 86871887822876) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1466419) (lf 139652339056726) (lf 1466419) (lf 1466419)) (lf 14295916691) (lf 3416479)) (node (node (lf 47830836371475) (lf 7084369466302363254814) (lf 47830836371475) (lf 47830836371475)) (node (lf 9076653869361651925158) (lf 114359142055956) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15101305037) (lf 3293511))) (node (node (node (lf 4764803079) (lf 6420178585559972954128) (lf 4764803079) (lf 4764803079)) (node (lf 1324087980348203014) (lf 112161863598126) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 17114325151) (lf 129755660517446) (lf 17114325151) (lf 17114325151)) (lf 197919140249672)) (node (node (lf 95117487743109) (lf 6641602569237720039448) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304007577741) (lf 139650191573046) (lf 130304007577741) (lf 130304007577741)) (lf 15772262603) (lf 69826975162423)) (node (node (lf 1543675923) (lf 95667980976156) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864341) (lf 114358336749576) (lf 64325255864341) (lf 64325255864341)) (lf 990909030104334484) (lf 3391773)) (node (node (lf 118208171532423) (lf 9371864810638310735902) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953526455) (lf 129752439291926) (lf 12953526455) (lf 12953526455)) (lf 17114587351) (lf 3375457))) (node (node (node (lf 13356032135) (lf 7527055287578597376016) (lf 13356032135) (lf 13356032135)) (node (lf 11879637129) (lf 9371765743541136310324) (lf 11879637129) (lf 11879637129)) (lf 125908377215173) (lf 1941613)) (node (node (lf 17043571204107) (lf 7084360455804573614104) (lf 17043571204107) (lf 17043571204107)) (node (lf 61026184060943) (lf 139650862661696) (lf 61026184060943) (lf 61026184060943)) (lf 130306155323589) (lf 140204310192311)) (node (node (lf 29139004465157) (lf 105563585773596) (lf 29139004465157) (lf 29139004465157)) (node (lf 134702859460773) (lf 135249057988616) (lf 134702859460773) (lf 134702859460773)) (lf 135804116066455) (lf 3326247)) (node (node (lf 1261038683667218440) (lf 7084360466799689891884) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 499755) (lf 130853695766576) (lf 499755) (lf 499755)) (lf 1925349) (lf 3244397))) (node (node (node (lf 13490004101) (lf 9371765723749927010320) (lf 13490004101) (lf 13490004101)) (node (lf 1044936279761125512) (lf 1474612) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 117661167575174) (lf 1648378493627318318)) (node (node (lf 783713206245908614) (lf 7822320290746845429784) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 35737416622125) (lf 7896161338824648720460) (lf 35737416622125) (lf 35737416622125)) (lf 1513262256791027728) (lf 2089087)) (node (node (lf 99516339626117) (lf 139648446742556) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424633159703) (lf 8707754992490189996044) (lf 65424633159703) (lf 65424633159703)) (lf 1827027) (lf 3211577)) (node (node (lf 10478164998020038557708) (lf 7822320301741961707564) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 4094074925) (lf 130855843250256) (lf 4094074925) (lf 4094074925)) (lf 16443580645) (lf 3187075))))) (node (node (node (node (node (lf 1106053) (lf 3441021) (lf 1106053) (lf 1106053)) (node (lf 990895282651824268) (lf 7896125292435443646508) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 499741) (lf 1998964) (lf 499741) (lf 499741)) (lf 15906676901)) (node (node (lf 7379382255801213173892) (lf 9371810759746200797200) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7181033515) (lf 139650057355316) (lf 7181033515) (lf 7181033515)) (lf 44535120453701) (lf 139654017663150)) (node (node (lf 44531361898509) (lf 112160387203096) (lf 44531361898509) (lf 44531361898509)) (node (lf 11879702701) (lf 139651667968076) (lf 11879702701) (lf 11879702701)) (lf 123709085524113) (lf 17114718431)) (node (node (lf 7822122132367603810436) (lf 6641611579735509680158) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93696104730989123407757334) (lf 91268994875406) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 6510321749) (lf 3350935))) (node (node (node (lf 13221568645) (lf 83572547584016) (lf 13221568645) (lf 13221568645)) (node (lf 11611185285) (lf 9371756733043346669614) (lf 11611185285) (lf 11611185285)) (node (lf 4228243487) (lf 8707746009480191049784) (lf 4228243487) (lf 4228243487)) (lf 16577847527)) (node (node (lf 42333143965709) (lf 7084252369413516525592) (lf 42333143965709) (lf 42333143965709)) (node (lf 59926672416781) (lf 9371864823832450269238) (lf 59926672416781) (lf 59926672416781)) (lf 128107132035269) (lf 13724904574675183108148)) (node (node (lf 114908697059465) (lf 6715389547731715719196) (lf 114908697059465) (lf 114908697059465)) (node (lf 16308936883) (lf 78074452492296) (lf 16308936883) (lf 16308936883)) (lf 1744981) (lf 3178765)) (node (node (lf 118207768879251) (lf 9371765731446508404766) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953558581) (lf 108861718052886) (lf 35737953558581) (lf 35737953558581)) (lf 1008927826794610844) (lf 3244369))) (node (node (node (lf 4764917767) (lf 7822131135164449013776) (lf 4764917767) (lf 4764917767)) (node (lf 11745419399) (lf 117659421818926) (lf 11745419399) (lf 11745419399)) (lf 1441187619047702584) (lf 1908937)) (node (node (lf 95118293049477) (lf 7822194189957278826520) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488486564) (lf 7822338327135587500096) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 44535388921925) (lf 16577880279)) (node (node (lf 14161191059) (lf 98966515908636) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025196665124454420) (lf 8707601867903835865096) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 1761367) (lf 3408159)) (node (node (lf 7896026205551489900690) (lf 116558836432926) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 106115288703129) (lf 1343524) (lf 106115288703129) (lf 106115288703129)) (lf 1585320401457348688) (lf 3514795))) (node (node (node (lf 9740205138888510980100) (lf 7084360451406527102992) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879620745) (lf 9371810779537410097204) (lf 11879620745) (lf 11879620745)) (lf 954875284611965060) (lf 7315497005)) (node (node (lf 87420906365067) (lf 7084369463003828371480) (lf 87420906365067) (lf 87420906365067)) (node (lf 96218744414351) (lf 117661166649416) (lf 96218744414351) (lf 96218744414351)) (lf 8707854109071898132676) (lf 2023657)) (node (node (lf 99516071190675) (lf 112160655638556) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424759956) (lf 81373255860236) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1108007568553853078) (lf 3457325)) (node (node (lf 828746454143238280) (lf 7084369473998944649260) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548467) (lf 108864805060676) (lf 1548467) (lf 1548467)) (lf 133056612319460) (lf 3309935)))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (node (lf 1288081174635470862) (lf 117659287601196) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 12685058221) (lf 8707755005684329529380) (lf 12685058221) (lf 12685058221)) (lf 9003074085041038983332)) (node (node (lf 9597722763) (lf 7822338300747308433424) (lf 9597722763) (lf 9597722763)) (node (lf 15772000427) (lf 7822284278442500816950) (lf 15772000427) (lf 15772000427)) (lf 44535120453641) (lf 16443662547)) (node (node (lf 26939175837705) (lf 116558433779736) (lf 26939175837705) (lf 26939175837705)) (node (lf 11879702673) (lf 1753174) (lf 11879702673) (lf 11879702673)) (lf 123159329702032) (lf 2089153)) (node (node (lf 7822230220957885309060) (lf 95668115193886) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101717107859607) (lf 129751902421006) (lf 101717107859607) (lf 101717107859607)) (lf 6241820749) (lf 3506497))) (node (node (node (lf 11074183301) (lf 6346382602065745772560) (lf 11074183301) (lf 11074183301)) (node (lf 15369281669) (lf 7822239238048180518958) (lf 15369281669) (lf 15369281669)) (node (lf 12953575599) (lf 114362363281476) (lf 12953575599) (lf 12953575599)) (lf 16577781927)) (node (node (lf 86321394720907) (lf 85772107743256) (lf 86321394720907) (lf 86321394720907)) (node (lf 90673421184014633310388236) (lf 139650191573046) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 936859236700815496) (lf 16443547829)) (node (node (lf 114910844559501) (lf 94568469331996) (lf 114910844559501) (lf 114910844559501)) (node (lf 1089971177462849682) (lf 82472499068936) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 12544308438262509879316) (lf 3457297)) (node (node (lf 100615582834823) (lf 109961766567966) (lf 100615582834823) (lf 100615582834823)) (node (lf 1405154423445291032) (lf 91269531746326) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 6510338079) (lf 3424597))) (node (node (node (lf 11208302727) (lf 6641602564839673528336) (lf 11208302727) (lf 11208302727)) (node (lf 15503515783) (lf 7896161322331974303790) (lf 15503515783) (lf 15503515783)) (lf 869299194305118384) (lf 16040960235)) (node (node (lf 6346382602072256233604) (lf 6641611576436974796824) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709976289488437388) (lf 1572928) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 59928551661581) (lf 17114783927)) (node (node (lf 945853788350218387) (lf 7084369465202851627036) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 134702322573477) (lf 101164197019656) (lf 134702322573477) (lf 134702322573477)) (lf 12618104422856248672278) (lf 3178789)) (node (node (lf 1253401) (lf 123155906297886) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 114360350015526) (lf 12416622745) (lf 12416622745)) (lf 193520556802128) (lf 3260771))) (node (node (node (lf 110511187370119) (lf 9371756716550672252944) (lf 110511187370119) (lf 110511187370119)) (node (lf 15637717129) (lf 109963242962996) (lf 15637717129) (lf 15637717129)) (lf 1630279) (lf 130307833233612)) (node (node (lf 96217938927759) (lf 9371765728147973521432) (lf 96217938927759) (lf 96217938927759)) (node (lf 7010555477762724118670) (lf 116561655005256) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 8707854107422429315212) (lf 16443580601)) (node (node (lf 117110136283283) (lf 1277980) (lf 117110136283283) (lf 117110136283283)) (node (lf 1499191) (lf 114358605185036) (lf 1499191) (lf 1499191)) (lf 778323) (lf 3195187)) (node (node (lf 101165338640520) (lf 7822239236948668891180) (lf 101165338640520) (lf 101165338640520)) (node (lf 1466539) (lf 114362497499206) (lf 1466539) (lf 1466539)) (lf 7047258149) (lf 3162487)))) (node (node (node (node (lf 2483101701) (lf 3506559) (lf 2483101701) (lf 2483101701)) (node (lf 122056462221454) (lf 116559775957036) (lf 122056462221454) (lf 122056462221454)) (node (lf 1564735) (lf 9076626843361478115376) (lf 1564735) (lf 1564735)) (lf 7047274535)) (node (node (lf 13624270987) (lf 1179664) (lf 13624270987) (lf 13624270987)) (node (lf 1053937981860438154) (lf 109963377180726) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 57729259970569) (lf 16309182643)) (node (node (lf 10035389073414974177288) (lf 6420178592157042720796) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 106114751766673) (lf 117661971955796) (lf 106114751766673) (lf 106114751766673)) (lf 12470512451469814947858) (lf 3227907)) (node (node (lf 47830836387863) (lf 98966650126366) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015642742935) (lf 90169885884436) (lf 105015642742935) (lf 105015642742935)) (lf 6241755165) (lf 3227973))) (node (node (node (lf 1105927) (lf 85771570872336) (lf 1105927) (lf 1105927)) (node (lf 1026919682631049348) (lf 7822284274044454305838) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 17114325175) (lf 135253084520516) (lf 17114325175) (lf 17114325175)) (lf 197919140266084)) (node (node (lf 112710479093899) (lf 86871619387416) (lf 112710479093899) (lf 112710479093899)) (node (lf 130303739125925) (lf 117659958689846) (lf 130303739125925) (lf 130303739125925)) (lf 7181279307) (lf 2023543)) (node (node (lf 936845489248256140) (lf 6641611578635998052380) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 29140480991253) (lf 101164197019656) (lf 29140480991253) (lf 29140480991253)) (lf 121510330671253) (lf 3277079)) (node (node (lf 118208171532435) (lf 112160789856286) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416639157) (lf 107762206408726) (lf 12416639157) (lf 12416639157)) (lf 15101321431) (lf 3359067))) (node (node (node (lf 13355835527) (lf 94567664025616) (lf 13355835527) (lf 13355835527)) (node (lf 12416508069) (lf 139649654702126) (lf 12416508069) (lf 12416508069)) (lf 117111747322053) (lf 16040943787)) (node (node (lf 7527046286980775231620) (lf 7822203197156533583896) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 61026184060971) (lf 9371900858127027437632) (lf 61026184060971) (lf 61026184060971)) (lf 114912724082829) (lf 140204310421719)) (node (node (lf 29139004497941) (lf 9371765730346996776988) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973625493) (lf 114358336749576) (lf 101716973625493) (lf 101716973625493)) (lf 135804653068487) (lf 3211559)) (node (node (lf 31337759285257) (lf 95669054717996) (lf 31337759285257) (lf 31337759285257)) (node (lf 1515673) (lf 114361021104176) (lf 1515673) (lf 1515673)) (lf 843877) (lf 3228009))) (node (node (node (lf 110510650499205) (lf 100065222246416) (lf 110510650499205) (lf 110510650499205)) (node (lf 828759099600830600) (lf 9371864822732938641460) (lf 828759099600830600) (lf 828759099600830600)) (lf 118210990497927) (lf 1957999)) (node (node (lf 711647915559436422) (lf 105563317338136) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8781505959783715618958) (lf 116561923440716) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 44535388905489) (lf 208914994659388)) (node (node (lf 99516071190661) (lf 9371900838335818137628) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424767508503) (lf 7305703363693911605260) (lf 65424767508503) (lf 65424767508503)) (lf 1827037) (lf 3408183)) (node (node (lf 1279072873654419468) (lf 105564659515436) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 4362575917) (lf 1704016) (lf 4362575917) (lf 4362575917)) (lf 7852564517) (lf 3277175)))) (node (node (node (node (lf 4630814725) (lf 6641512492847125954576) (lf 4630814725) (lf 4630814725)) (node (lf 1351717) (lf 6715425586424339398702) (lf 1351717) (lf 1351717)) (node (lf 8523358271) (lf 8707755012281399296048) (lf 8523358271) (lf 8523358271)) (lf 6912794663)) (node (node (lf 15944059559947) (lf 139647641436176) (lf 15944059559947) (lf 15944059559947)) (node (lf 59926403964965) (lf 112162400469046) (lf 59926403964965) (lf 59926403964965)) (lf 110514274869385) (lf 7852679221)) (node (node (lf 79724190736521) (lf 86871887822876) (lf 79724190736521) (lf 79724190736521)) (node (lf 3691421747) (lf 5239505895649074839560) (lf 3691421747) (lf 3691421747)) (lf 16309215443) (lf 3514795)) (node (node (lf 47832447049751) (lf 7379517371482252951582) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925142) (lf 1212436) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15101304989) (lf 3244363))) (node (node (node (lf 1543626759) (lf 6641539514444890226704) (lf 1543626759) (lf 1543626759)) (node (lf 1324114369164197927) (lf 7822338317239982850094) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 9371810785588483047582) (lf 127557308317776) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 15638257865)) (node (node (lf 112709673787525) (lf 6715389545532692463640) (lf 112709673787525) (lf 112709673787525)) (node (lf 103915460010125) (lf 109964048269376) (lf 103915460010125) (lf 103915460010125)) (lf 13758980235) (lf 69826975031351)) (node (node (lf 3422724115) (lf 95667980976156) (lf 3422724115) (lf 3422724115)) (node (lf 64324987297813) (lf 1114120) (lf 64324987297813) (lf 64324987297813)) (lf 1098999269653364884) (lf 3440925)) (node (node (lf 118209782210711) (lf 116558836432926) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639129) (lf 96768029491236) (lf 12416639129) (lf 12416639129)) (lf 14967038111) (lf 3408225))) (node (node (node (lf 7305658333200028598407) (lf 95667175669776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15637815463) (lf 7527136372163099492404) (lf 15637815463) (lf 15637815463)) (lf 117111478853765) (lf 7315742797)) (node (node (lf 17043571204103) (lf 7379508360984463310872) (lf 17043571204103) (lf 17043571204103)) (node (lf 61026049810447) (lf 112163608428616) (lf 61026049810447) (lf 61026049810447)) (lf 114912724033677) (lf 9372058511608756486326)) (node (node (lf 46731190509573) (lf 9371810766343270563868) (lf 46731190509573) (lf 46731190509573)) (node (lf 134702859460757) (lf 9003074032256896827400) (lf 134702859460757) (lf 134702859460757)) (lf 1108007568553951430) (lf 3195179)) (node (node (lf 1261038683667202056) (lf 7527082324569524437036) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 516147) (lf 134152230699056) (lf 516147) (lf 516147)) (lf 1990885) (lf 3211631))) (node (node (node (lf 10268844169) (lf 7527136352371890192400) (lf 10268844169) (lf 10268844169)) (node (lf 1044936280432230536) (lf 139650057355316) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 126457260597382) (lf 140203773485231)) (node (node (lf 783713206178758790) (lf 8265042148516679974936) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 26941189365777) (lf 116561923440716) (lf 26941189365777) (lf 26941189365777)) (lf 12396644407632368042000) (lf 1720444884563640414)) (node (node (lf 117108525670533) (lf 6420241643651337650206) (lf 117108525670533) (lf 117108525670533)) (node (lf 93694038668630720082395158) (lf 114358605185036) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1827019) (lf 3359035)) (node (node (lf 103364630315148) (lf 7896107278036934131756) (lf 103364630315148) (lf 103364630315148)) (node (lf 4094074909) (lf 134154378182736) (lf 4094074909) (lf 4094074909)) (lf 15638241477) (lf 3219847))))) (node (node (node (node (node (lf 1138821) (lf 3473789) (lf 1138821) (lf 1138821)) (node (lf 1302559) (lf 112161729380396) (lf 1302559) (lf 1302559)) (node (lf 12953559221) (lf 2015350) (lf 12953559221) (lf 12953559221)) (lf 16443547845)) (node (node (lf 1006739467) (lf 109960827043856) (lf 1006739467) (lf 1006739467)) (node (lf 10994736874783114616842) (lf 7379562420672666271798) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 57729259987013) (lf 139654017630382)) (node (node (lf 26939175854089) (lf 116558433779736) (lf 26939175854089) (lf 26939175854089)) (node (lf 106114751783085) (lf 117661971955796) (lf 106114751783085) (lf 106114751783085)) (lf 123159329734856) (lf 17114718399)) (node (node (lf 7822230220957885309074) (lf 6715398556030482104350) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93696104730988573316399126) (lf 96766553096206) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 6510321741) (lf 3375425))) (node (node (node (lf 10000375941) (lf 7822104113566684741648) (lf 10000375941) (lf 10000375941)) (node (lf 15369347237) (lf 7084369475098456277038) (lf 15369347237) (lf 15369347237)) (node (lf 8523341871) (lf 108863999754296) (lf 8523341871) (lf 8523341871)) (lf 16040911047)) (node (node (lf 42334217707533) (lf 7379400274593406222360) (lf 42334217707533) (lf 42334217707533)) (node (lf 59926403915789) (lf 116560447045686) (lf 59926403915789) (lf 59926403915789)) (lf 114912455598217) (lf 16443662549)) (node (node (lf 114910844559503) (lf 7084324429206577840156) (lf 114910844559503) (lf 114910844559503)) (node (lf 12282388627) (lf 6493893499862860808200) (lf 12282388627) (lf 12282388627)) (lf 64327135043605) (lf 3244303)) (node (node (lf 87421443301511) (lf 105563719991326) (lf 87421443301511) (lf 87421443301511)) (node (lf 31339772813337) (lf 114359276273686) (lf 31339772813337) (lf 31339772813337)) (lf 1826911) (lf 3293521))) (node (node (node (lf 4765048839) (lf 86871082516496) (lf 4765048839) (lf 4765048839)) (node (lf 15503581351) (lf 123156980039726) (lf 15503581351) (lf 15503581351)) (lf 1441187619047702576) (lf 7449976939)) (node (node (lf 112710479093893) (lf 7895981166252251250712) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707655931444491223180) (lf 9371864829330008408128) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 59928820162629) (lf 16577880247)) (node (node (lf 12013723795) (lf 7822230220953321111580) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740197) (lf 8707610875103090622472) (lf 101716973740197) (lf 101716973740197)) (lf 65426781003799) (lf 3440927)) (node (node (lf 7896026202252887867526) (lf 9371900839435329765406) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953526453) (lf 129753378816036) (lf 12953526453) (lf 12953526453)) (lf 193520556818524) (lf 3539297))) (node (node (node (lf 84122371432583) (lf 98965710602256) (lf 84122371432583) (lf 84122371432583)) (node (lf 15637815461) (lf 109963242962996) (lf 15637815461) (lf 15637815461)) (lf 1026932878649892996) (lf 13429720636300764741676)) (node (node (lf 96216999387275) (lf 100065759117336) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403384971407) (lf 123158724870216) (lf 131403384971407) (lf 131403384971407)) (lf 8117504253868195217548) (lf 2023609)) (node (node (lf 117108257235091) (lf 112160655638556) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002839869819446395028) (lf 82472767504396) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 778333) (lf 3359023)) (node (node (lf 84122707067016) (lf 7379517379178834346028) (lf 84122707067016) (lf 84122707067016)) (node (lf 1548459) (lf 114362363281476) (lf 1548459) (lf 1548459)) (lf 1876069) (lf 3342703)))) (node (node (node (node (lf 1204363) (lf 3383707) (lf 1204363) (lf 1204363)) (node (lf 105014031999119) (lf 1409068) (lf 105014031999119) (lf 105014031999119)) (node (lf 12685058205) (lf 6789194543922755797030) (lf 12685058205) (lf 12685058205)) (lf 1892455)) (node (node (lf 11476770955) (lf 112159850332176) (lf 11476770955) (lf 11476770955)) (node (lf 11745452171) (lf 105565330604086) (lf 11745452171) (lf 11745452171)) (lf 57729259986953) (lf 16443662515)) (node (node (lf 44531361882121) (lf 9371900836136794882072) (lf 44531361882121) (lf 44531361882121)) (node (lf 106114751783057) (lf 139652339056726) (lf 106114751783057) (lf 106114751783057)) (lf 1008921229187940496) (lf 1843393)) (node (node (lf 1237015) (lf 9371729702649489375262) (lf 1237015) (lf 1237015)) (node (lf 135802102669463) (lf 130851414065166) (lf 135802102669463) (lf 135802102669463)) (lf 761941) (lf 3522881))) (node (node (node (lf 13221666949) (lf 6641530507245635469328) (lf 13221666949) (lf 13221666949)) (node (lf 99517413499013) (lf 100067235512366) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575583) (lf 127556503011396) (lf 12953575583) (lf 12953575583)) (lf 15503777959)) (node (node (lf 95117487743115) (lf 9371648634557661675544) (lf 95117487743115) (lf 95117487743115)) (node (lf 90673421238059478307651596) (lf 7896161326730020814902) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 1044945627757707400) (lf 16443416757)) (node (node (lf 792713258540826760) (lf 7822194192156302082076) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1482805) (lf 82472499068936) (lf 1482805) (lf 1482805)) (lf 134704470319301) (lf 3490065)) (node (node (lf 118207768879239) (lf 7822320294045380313118) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288719541) (lf 7674638250666331865110) (lf 106115288719541) (lf 106115288719541)) (lf 8523604055) (lf 3539285))) (node (node (node (lf 13355786375) (lf 6715389541134645952528) (lf 13355786375) (lf 13355786375)) (node (lf 100617059360903) (lf 116559910174766) (lf 100617059360903) (lf 100617059360903)) (lf 1613893) (lf 15906726091)) (node (node (lf 7526974222789667537028) (lf 6715398552731947221016) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1433647) (lf 139650862661696) (lf 1433647) (lf 1433647)) (lf 100344827939109294114947084) (lf 16577781975)) (node (node (lf 1220629) (lf 7527091322972686172188) (lf 1220629) (lf 1220629)) (node (lf 134702322573461) (lf 8707691939896383438856) (lf 134702322573461) (lf 134702322573461)) (lf 135804116164807) (lf 3195173)) (node (node (lf 13745439023113) (lf 139648580960286) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526425) (lf 1359910) (lf 12953526425) (lf 12953526425)) (lf 15101321425) (lf 3309923))) (node (node (node (lf 13490004103) (lf 7084369458605781860368) (lf 13490004103) (lf 13490004103)) (node (lf 12416589961) (lf 112162266251316) (lf 12416589961) (lf 12416589961)) (lf 56630687899719) (lf 130307833233580)) (node (node (lf 96217938911371) (lf 105563317338136) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959783715651750) (lf 117661166649416) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8707854109071898083468) (lf 1908921)) (node (node (lf 86321931657349) (lf 139648446742556) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339772796951) (lf 1146892) (lf 31339772796951) (lf 31339772796951)) (lf 778315) (lf 3277107)) (node (node (lf 101165338624136) (lf 7896026213243641315372) (lf 101165338624136) (lf 101165338624136)) (node (lf 104466222563498) (lf 1622086) (lf 104466222563498) (lf 104466222563498)) (lf 7852630117) (lf 3211639)))) (node (node (node (node (lf 4630585349) (lf 3539327) (lf 4630585349) (lf 4630585349)) (node (lf 122058542669974) (lf 9371900847131911159852) (lf 122058542669974) (lf 122058542669974)) (node (lf 4362592311) (lf 107763951239216) (lf 4362592311) (lf 4362592311)) (lf 7986864231)) (node (node (lf 13624500363) (lf 139647641436176) (lf 13624500363) (lf 13624500363)) (node (lf 1417261) (lf 8265042165009354391606) (lf 1417261) (lf 1417261)) (lf 57729796874249) (lf 1108019665060905138)) (node (node (lf 10035389090457605750796) (lf 6715326497336932417564) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12953460881) (lf 9371909876321398472788) (lf 12953460881) (lf 12953460881)) (lf 14430150867) (lf 3260675)) (node (node (lf 47832447000599) (lf 98966650126366) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968320663) (lf 96766955749396) (lf 135801968320663) (lf 135801968320663)) (lf 761885) (lf 3293509))) (node (node (node (lf 1543577607) (lf 9371648630159615164432) (lf 1543577607) (lf 1543577607)) (node (lf 1368103) (lf 105564793733166) (lf 1368103) (lf 1368103)) (node (lf 12819226783) (lf 114362497499206) (lf 12819226783) (lf 12819226783)) (lf 1621353597059760200)) (node (node (lf 112711552835723) (lf 86871619387416) (lf 112711552835723) (lf 112711552835723)) (node (lf 103915728511141) (lf 9371909859828724056118) (lf 103915728511141) (lf 103915728511141)) (lf 5167996939) (lf 69826975260759)) (node (node (lf 936845489248256136) (lf 6715398554930970476572) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 31339638464533) (lf 107761266884616) (lf 31339638464533) (lf 31339638464533)) (lf 134704470204565) (lf 3424537)) (node (node (lf 118209782145171) (lf 7896125284738862252062) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953526455) (lf 108861718052886) (lf 12953526455) (lf 12953526455)) (lf 17114603743) (lf 3391835))) (node (node (node (lf 11208417415) (lf 94567664025616) (lf 11208417415) (lf 11208417415)) (node (lf 11208532105) (lf 100067638165556) (lf 11208532105) (lf 11208532105)) (lf 125907840344261) (lf 15772246187)) (node (node (lf 7527046286980976582788) (lf 95667712540696) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 26941189316623) (lf 117660629778496) (lf 26941189316623) (lf 26941189316623)) (lf 130305886871693) (lf 140204310421687)) (node (node (lf 46731190542357) (lf 105563585773596) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702591025301) (lf 127552476479496) (lf 134702591025301) (lf 134702591025301)) (lf 122609976533143) (lf 3260711)) (node (node (lf 1261021641035644936) (lf 9371729710346070769708) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 516157) (lf 1441840) (lf 516157) (lf 516157)) (lf 1594336947366314084) (lf 3309929))) (node (node (node (lf 10268778629) (lf 7822239221555506102288) (lf 10268778629) (lf 10268778629)) (node (lf 1044936280432230564) (lf 116560312827956) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 127008023044231) (lf 69826438324271)) (node (node (lf 783705509597364358) (lf 9371810764144247308312) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8781505959233624260750) (lf 1671244) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 53331750395921) (lf 208914457788476)) (node (node (lf 117108257235077) (lf 117658213859356) (lf 117108257235077) (lf 117108257235077)) (node (lf 65424633258023) (lf 7674638245168773726220) (lf 65424633258023) (lf 65424633258023)) (lf 1810643) (lf 3424567)) (node (node (lf 1279072875734867988) (lf 105564659515436) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 4362575901) (lf 127557308317776) (lf 4362575901) (lf 4362575901)) (lf 6778560549) (lf 3342711)))) (node (node (node (node (lf 9463472261) (lf 6715299469142098378768) (lf 9463472261) (lf 9463472261)) (node (lf 1315106069726666756) (lf 7527082325669036064814) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 4228309039) (lf 8707800048277673082928) (lf 4228309039) (lf 4228309039)) (lf 16040927463)) (node (node (lf 42333143932939) (lf 6346382606463792283672) (lf 42333143932939) (lf 42333143932939)) (node (lf 59926403964941) (lf 7822338321638029361206) (lf 59926403964941) (lf 59926403964941)) (lf 128107132035271) (lf 7852564565)) (node (node (lf 97316511015053) (lf 9371657643955939688476) (lf 97316511015053) (lf 97316511015053)) (node (lf 11289920813158069854226) (lf 76974940848136) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 14430134419) (lf 3547567)) (node (node (lf 84023517546404981246148614) (lf 7527091324072197799966) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076626847213796245654) (lf 127553281785876) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14832804045) (lf 3293515))) (node (node (node (lf 2617368583) (lf 6715326490739862650896) (lf 2617368583) (lf 2617368583)) (node (lf 1324114368627269638) (lf 112161863598126) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1581121) (lf 129756331606096) (lf 1581121) (lf 1581121)) (lf 1908967)) (node (node (lf 95118293082253) (lf 7084324427007554584600) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304812884133) (lf 8265042170506912530496) (lf 130304812884133) (lf 130304812884133)) (lf 15772246155) (lf 13798732086116386390102)) (node (node (lf 3422740499) (lf 9371729701549977747484) (lf 3422740499) (lf 3422740499)) (node (lf 93089501971846011145191444) (lf 127552476479496) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1098995421161226388) (lf 3490077)) (node (node (lf 118209782145159) (lf 117658348077086) (lf 118209782145159) (lf 118209782145159)) (node (lf 1515703) (lf 101166076067876) (lf 1515703) (lf 1515703)) (lf 17114587295) (lf 3440993))) (node (node (node (lf 1122313) (lf 7822203192758487072784) (lf 1122313) (lf 1122313)) (node (lf 12416508041) (lf 105565196386356) (lf 12416508041) (lf 12416508041)) (lf 125908377247941) (lf 7315742765)) (node (node (lf 25840603766799) (lf 98966247473176) (lf 25840603766799) (lf 25840603766799)) (node (lf 61026049777679) (lf 112163608428616) (lf 61026049777679) (lf 61026049777679)) (lf 130306155323533) (lf 2023669)) (node (node (lf 46732801187861) (lf 109961632350236) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702322458773) (lf 78074720927756) (lf 134702322458773) (lf 134702322458773)) (lf 999917328870719638) (lf 3309867)) (node (node (lf 84122774184073) (lf 98967589650476) (lf 84122774184073) (lf 84122774184073)) (node (lf 516139) (lf 108863999754296) (lf 516139) (lf 516139)) (lf 1925351) (lf 3244399))) (node (node (node (lf 110511187435657) (lf 105562780467216) (lf 110511187435657) (lf 110511187435657)) (node (lf 1044936280432214152) (lf 116560312827956) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 1035945575462789254) (lf 140203773452463)) (node (node (lf 1187857) (lf 109961363914776) (lf 1187857) (lf 1187857)) (node (lf 35737416622097) (lf 9371900864724097204300) (lf 35737416622097) (lf 35737416622097)) (lf 123709085556937) (lf 1720444884563509310)) (node (node (lf 117110136348821) (lf 94568603549726) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104730989123407855654) (lf 129751768203276) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1728715) (lf 3391803)) (node (node (lf 120956816359564) (lf 9371846803936382615596) (lf 120956816359564) (lf 120956816359564)) (node (lf 499765) (lf 1900648) (lf 499765) (lf 499765)) (lf 15638241445) (lf 3375485))))))
set_option maxRecDepth 524288 in
private def p27147 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d6a6e2c5bb1a0d343e2d58d0e8ce7168c33947ab90061eaa665c05b199535be0a285808a6b14d46b742418c2a09026e1c057072e35626e0c0910b0136fe02a84809a8319346a04dbd8c9e16022aac64d0cd9153e2aa854e9b7701642ad847e8f9319ec2eb87dd0ffa1f226dcc59f0a7936de027847c9b4f185c32387ef8d82369c3f747df8fe61f7a3bec80f0efa0f826dac5e30d0536ce31084a308f9150e369839e8a7f14fc2bb85429b631b4c2b14daf8b4207fa6d6c5db0d050dc62bf857d0ab909061b882409b5700ac6d5435386a60d241f746678c8e199a67dccfb01e91d663ac879a9b57138c233454f8a9e16026d4c6c30bc9369e3fe87c90bad1fb63fd87ec9a7b186c69e4da58c9a1a0a30fc61f0d05368e39d87449b430a441f7437b8c360dec1204d9f8c3a09026cec2d7047d366e21d8d998b7e085a1d0c3a10eb51d663dc87589b2f15f42724d958c8a12c22b2c49d1a69158e2b1857b0ac9338602d8ce08fb3145c2b043a18f0a1f6431a439f873e0fa41d04d93803e04746ad47278fe61c9a6c8c009000a07026c7c00503851cd63f187349b1b015423e436b845206041b3c36b07ca0d9a6c5c5991b1316d42e94d87835616f42b04d8582e6168429e4d8389fe35e235fc5d70d7e1f243fe87ee9b030fe420189da83932f8c0ea8b9c838b072400681c49aff106c2d68d169afb2e745f181d1175135ee0a081829af316642e94673801e02d463d46718ce6176c3384d778b26029c68e8665055e35d640387658fd21d926b9c1ff028231ea170c28305c135c630582349adf14c42c04d6d811a03326b5c3e31ad316e410c4d67886610dc1294d6588620e626b1c1410385358600d82a7043d357e0a081889abb023407b4d5b811a03426a7c16b1a9d356631682529aaf03dc145808d059535562cc859b08d51e0e1f087910f05354e1c08d5190261dde3fc87769a9f16841004cf78c1633dc0b5846a9a9b0b14166828b019d352e1e8844c9a9316e42e94d47811a033a6a2c5190d2d350e04680f49a831c0c3404d3f8516004269ec373048134ee216844c8fd71f8c3f54d3986420fba3eac02f03091e9e31485e48e431a14390474f84d20b0a391c74f0ffa1c8a3b5c7d50fe61daa3d1c7b90f4d1e663cc87a29a6f003400780f48a5314a440287ad8ff21eb269ac02508d134ce1f08787101e1df2400c41908851c6e400871b1a631ef42e34d2f87ee1112696c3f90de51e663fd87989a57012c0424d298d060a241f7468d8d1a1602693cd270222040c5c44d2796be042c5b64d2582820612691c1ab01af16f410d40d381a6001c06b475388661d4a68bcd170b8d34862cf845509cd347e2108193041533f620c8cfc9a3b100c33286f69a370fe42c485a91a33172468bc447031b1f0c3e2878c830f061c004818c9a2b00bc2324d138ca61302688c09109aa0342684c0591a11343e2e48d0d8e02342e40687ba99430c1c65047378ff21cda684c55b1999341e21c87088a6717f4231452f8a5e14cc2c04d058b3e13aa681c62108fd3406190839a99ff00bc0c44cfd87f2111a67dc00f038533e62e0850a99ef00c40084cf58a2e1602270c60309c211aa679ccef0fa533c6305803108cd33be3fe874e99db127c675c62108f933a605280a71261335e04a80f48e970894008471f8e96172438f87c68e87335c3a14ce78cea0bca672c64d0d01338e12986290c5a1c22670c62f08f9337e0a081c099bb13fc2e94cdb8b3a313266cc4110895335e40787ba99ab05f40b5801099a7059c0bb8010889716842254cd18b3e14ea667c16f002133363158480998333042e44ccb8c5e1202664c62f04a5331e2cd84ff09cd1cc63f187308fb71fcc3ed4cc58b36139a3d8c80f0f61330e39d87bc8ec7200c3b14cc198ca1ef23d9c7c50f651e5e2d1840b04051d463cb87b90ea132fe2048c98997b19142594c4f8b46313a65dc289191d1e4e2f584530c6e1e4c3fe87d2997319343374cb78616327a65ac7730ff22012659c6250d0132c614482ee995f0a243358227058932b62f085e30d0132ae2ec85db0d0132a66248808994f026c32d8c98994b06042308542994720343ff4ca18812113264fc3cf089932761e28c569937031c1014c9985120b2264bc4bd0b0131e620b8c78992b31fc2224c938f121cee401873a8e5f31fc221471d8f1a045c38e872e9923103414483050446323c26f82c4991f088c20682c2991b03c410c477190061dc2645c5130a9932260a786990a79321e02c847c990b0c84641c289081a0fba640c59703ed31fe632878898fb103c0b8820098f7080c0ff840f031131e618e838098ef0ef40f64c758b2e1bd2639c17903dd1d4e0d482168d0f181c23446858ff61d4a07dc6850bbe1a1a07cc0f9001603ea638c81708861e3e38f878e98df0ef4636c06b18d706b40f64767901e1d9a634c1410021319e28b853c98cb200c4004c63809203d2630c78718bf203c3a14c5d902a1d263e28748901b203c4064c5b81360b2262cc44d07ca0e6a1e1c3c318af101c2264c55881a0b12629c44718a320344078786989f032c626c4110405312e20c83f705f6111c051878d03f2312638e873e988f028c0fc81170e76200c395444b82e60802224c44b07ae1122622c58b07ee07da621c5ad0836082a2e6c08303dd172e2e685670b95) (ReplayFast.packedGroup 6 0x38660c08e189e1706d40dd80108edf16ac2c5876e9e130d7c2b84f07886616f40de821695b316a42d58ad89e0b12cc256862109013c0e2c58eec9e0310cc0d482129dff16f40d582149dfb16f40d582169df710cc0dc82129df3162c7768ef79986171a77ac58b1dda3bce66185c89de3031c1024eef8afe15f42b043db841a0ac63a185c6855b0ac41ed82ac9ddb100405181f89dd7026c06c81349dd3193c2604ee7861a04da157c3f505f60aba740c3e707c609147404ee58bc61aca2b8c60904691316122827485eb15c4262852a85e30bd41f582f09dc705cc6d74ec7881e3b1a68ec58719823472157c283055d3b86121839e9dbf05cc29d4edd8486375c1774edb835e07b276cc5ff04693b5e2ce8c7c9dab314437f4ed3818207fa090c30d02420bca768c28305fa1f0a767c51f029932de2168cb69d9b0c2c2264eb39d662012765c4290b661c02764c42d061e1132763c17103f939de0a78e76993b10b464e4ebd88021634351874110163af2762c1451d871a442914ce781b2339a760c14f03f93afe0608796993b0c3c64e4ebd8cca164c37c4ebb8b26347275cc6a30685333e03e83d503da04bc0f7814100a2039c6674eb780fa3ad61e481ee9d671eb42964eb1849e3592757c41d0dfd381e2158e069d5b0ffc35186f49d571ecc2a64ea980b207b2753c5030b36174a751c0bb1d453a9611183609d4702bc0084ea18626088c13a4e9f86420d9274ec4bd09d63a6e2738e998c0611a274bc6b5031e0e7a74ac24907313a4e2218e9198fe1bda6a8cd510dfd3a3e0bc853c9d1b167466d8201004e02cc0b1801086870ffc1a186f49d171ddc3a34e898c0e119a743c59d040139fe2088e7e9d0b16dc2e94e838a360532740c0eb05d91ebe3a087ae9cff16747284e7d880a165c32d86f69cf7088c1b14e798a2e157a73bc69906c939d605f81fc9ce718ec2754e7182f20d92725c5dd1c9539be3c285c29cdb016466f4def8c4a37ba735c42b07761132734c5b90ea5399e6ba82aa9cab10dc72a4e6588521bfc62e820c996b05540fb4343996a0d0a731c3ed0589398628b85389cbf026c0fd4e5d82fe080272dc665141d3966187842d05e5395e35e86fe8b1b0fec2c680a902be07ea72ac0ed1ad1394e07682f28f671ecc40a47a18c5636da267c8070f42133a728c0bf0405393e161828d0cd9393601787f49c97178c3364c5788560ebc62b4e49831e1ad41ce4e4784860bb2722c59d0405390e02c847a9c8317dc00d480f83be358a251c4a3101d31a60288c689c7f187411f4e3d82860cb2707c0531c1d38ee0a281829c7301546e34e37804e1fa40c54db58bc236d2714c60b1c5138d62de82189c670fbc347c68f065938c601584649c5f17b400d4e2d8c1600c42354d138122344a715c655052938a60188468894b17f42528dd898f300bc63c4dd9805637622fac3390be9389e02c8cea9c43188471045f58bea0882712c4bb0cb1388e190839c9c43127c6c6401b80360a8410f476b864210c41ce45d586061dac2ea4e1f8aea158270ec1a50299386e2bd85d29c331abc29f4e1780460b1a70ac409089a0fac1644db3809e36ca709c3a303d138460b884ef881e168c10044e989d215e42774e0f85d6383631482529c1705046e78d629c1310cc1ce4e0787721132702c5c70ede1ef2701c32106c138061948d449bff0a442f24dfd829a00426fdc53708d537e62ef866c811f195404782949bef13142b94df58d5e14e26f9c5a319ed37c621a83ee9bdf32b436e4ded8e7631126f5c3e70405090602182409bd3189c2404de78b3214ea6f2c43b1bc716fc10c4de18b3613926efc16d02991c5638a80e29b3f00946bbc5fd08cd33de2058200995f10bc1094ca58646053244dc879033a226a64dc32702991c9e2d181fe8e2b1c9c38a479d8b3e1e5629d857f09cd18ee2be85d28c731e743ca45d58c76175431c4c8d8b72085263cc5370d0d311e027847a901f013c68148038b7e086a3fec4bd01311f5e62f820a8f471e8c3eb47fb8c2611c43cc84fa8ff31d646cf47f58c06119a3f9ca9911fe0e9c53647e9815a00423f1c4331ad11f7e2ce840f04051f3e2ce81fe8e631cc400147cd8fbe19ea3e5c58b0b8d1f162008c468f87100c6bb47b9806233da3dbc59f19491ed62d18c9a8f530e9463c47a5886e32323c8c305195d1d063c887408f0b1f143e147298f0a1ca23b6c7b90ed91c663dc87188f371ee43cd47a18fd21e82396c7e90e591dce3fc87728edf200c3b7475f90061d7a2b9c80f0ae514563f185148ebb1f8c3ae479f8fc61fd225cc7f309711e763f987a4863f1ff418f47178ffa1c5a389c7fb0e25175e3e785d68f031f342eb477f8f96175a2b9c7b50ae51dbe3db85728a2b1ea428a44b98f3a12e23b6c79f09710f863c083e08ebf1dfc1f0431f8eda0c7a3aec76f063d0a1e3af82868e2f1d7414340038e2e000a38ac71500051c4e38980028e331c640014ddd8bc619ba6edc59d1a91367e0238d9e9ac317cc6b04ca1885a328263ac40518e936ee3158dba9993016c6644dd989ba119a6ebc3ed07d60e6a6eac2430389374e28b855c9ba306840084dcf81ca0042166c34f07dd0b1e16383e70599373602784809b97003c0664dc9809e371e313847c9b57180c6d54c858862321239fc73f07c21f143c0475b8f0a)) (q (ReplayFast.packedGroup 6 0x2d266ae8212964f19b46a6410f964e2d840878b9096432c9c59081051691418602581c0a0bf007c0424f858b423e1282ec00701e5416e0248d5ca0b3148c2c050578e9220547b150558b6210a472b819d202d0d2e1a583ee989331247a15053881a08bc0bd8360a0a30c84366839aa09f191413d504d8096071a825c7770705412600f82c298bb0a241768cb101b219d462e8f2ca08f08c47315045885e11327f4c5bf1fd1410e2168311078518de2418636a08301346ac4e0d809a383281fc02106cd317662e8eca9d2b06e474a444f889e14aa81ec0c5058540ee3699039837a0e7281bc5b31a3d40d62c984cb0ded40ce20b83a9088940c681781c699c716fc21d8ce2a05f0c8c0a08360a05b0fe437a502b835607a2814c6af02f20d9a813c6ad04560d9a812cfe51005408e114836085970fac165502187ee200a80fc04900a2079a80ecf95102d406e0d784750ac540667b1901798ba082a724cf631c92082a80ac5770afe13b2809c73b060240463c48446a00f10748034ce79d96339c796500f99523d0a806c58318f9402e14683eea013103411886ad06c53ebe2d98faea00f1ffc40590059eb63e526e8c1a71ba13f160658fc4a0073f94640500184621ab41b34fff83423a0a7fec65b0d32398a7fdc5171b093fe618d877c9fef10941064ff598ca1bda7f9c32319053fbe2cb84051fde07da7edc0f11fb53fc6117817506cd3bc60bd8ef09fdf32a463a4fed843202347d54feb8b7e1d4a7f4c3ef0432024c7d54fe782d205ec0084fe59926111a7d2c59f1f493f8e63084469fc331841064fdf897a3eaa6f1cdc303d9338e67180531bc536b62ec8dac9fbb0fb41f383629fb703bc0084fd982ca00427ebc4b109b612ba7eac3211fa11be62c786f89fa70c9434b4fd184860e6a7e7c6450de13f3611183669b8b1b2c6e24fcb860a0b127e4c32300213e1e2cf84551f0e14e27e3c4030b2e3dfc65486f69f8b168c1024fc3848a03c41784e5d8b46103c72e87b504021e943398fc182d2004214ac4bb097a0a527dfc02b09653ee61008fb904053ef66ff83ee9f7701542574fb9804e03426adc2030402009c6ad4fb7992611223e1c3010f853ed674583829a4f349c5b58bd5020a2e1a7d9c10f16d53ec619283ee9f5f037c1064f7b9ef60da27d0c40d1f413eb67178d1e9f57085c10c805101ed110663084409f5300ac2354fa7801e071a6e6c4b31b9a12aa7d2c45509c93e8e11782c69f430b141a3c34707dd3e7e2df843b0e113e7633f85e49f370bfc67e4f698b423da27ccc28d1c493e5e20b8c949f2b1e3c2224f938b6208327c8c67d1c491f0e1fc8ebb0f86202c1ef878f088d3e3e21983ee9f1b063c0f44f8b881e39727c4c19d0b62082a7c3c57f09c93e16206817f019608127c1c1790a7d3e06115827e9eff165c7764f7d88aa14fa128c5e50da209441cd4f7b87da0b2a7bcc34b05951b4636386d10bc938261908e089e5f103c1004f2381061da6111827e8ad7042c3b442f58ad60bd2789c3f91e2519ce00386729e131abc7844c8b8b52322a76fc2ff1e4500ee01d8f2e9cf7145c76f4e658b66399265ac3fd196936762068e7a807f00fc6ce4f6f860a3dba78cc4011e313d8e2d98f629caf108c72b4f43880a3d0a71fc0471c7d3a061868e809d5b163c756480f8096203a728c4111ca139762d08e5c9eef10bc6b44f758816112a160c60505813cfe1a78f3e9bf7181c6fd4d9f8952367a6b8c0311ae13dc62148c5f101a3dc27b9c42f1df93dc62d98f6304161ad40c785609edf10e433f824719613c662ca8f189edb16542228c931e313dae6788dab05853da61008203011a33527b3c17d04093c26190817f1e113d962d987ff1016317c406878f041a3b2c16d8cfc9ec710a437f4e77880a165c39d8c6503ee39dc63a4f618b1e055c20281f69ebf090c6b24e578b5e395a7aec5911dd93d6e2d98c5f101a082c1ba86fe900716544014f598b56171a746c4111d193d5e05f8ec69eab03047714f538326310a7a8c433064206a41d98f4f8d9a0e727a6c5a90f953d2e207844a82c3021c00c81609e9316c40ca820a9e8f171c685cd0b0dfd391e2188e469d1f1abc7474e63881a398a7a2c40d0796088c731ce631cf53d0e2cb81f89e8300bc29a8e989b53168c1014803814a07e2364c6c91b510e1621d8802858300a4160823487070e141ee83829acf359c10b4f3f82861a3a6fdc02f1bf53cf6025814103be071a79dc64d0c4e1a0279cc00508f93cde22a84b29e6b014407e4f33803a17dc10f4f319e6220740ab882e9e63057c0ac88188e430ed41e681c480cb120c032423b8e4208ea797c48908e13cb62d9820c8c73001407e44538c72114a720c597080a1bda717cc6108891fee0ab8a428ed3122c3fd43039c5e1da4181473199e209e20b0c73102c1358633485e48ea300742fb87511c81129e3018025094e35823a8c75108a53cae1e081b10da60e7230fc64d0c3d3ca62fc8cb89e4f19146754f2590c2220c791c2fb10ad3c261da83649a8300b478446258c4a3502790c02f1af51e9e32687a69e3f08bc1614d6189b6119a679ccf31ac11da667787689e3b16b41ed4f1b8836111278cc0a903f13c5e12183bd04f93c5630186010a713c4e2c48c950ded3c462de86d3037a1582787c5a1012a1602786c58b1969) (ReplayFast.packedGroup 6 0x3e7c21d8dbb042d462e1f187089fb3009c7ec5189986e30f42478b54a30f2ffc3098beea30b180c2314fa98c063ea236bc4350dae446258fc10702062c7a8c1c19d06a11d0e3a1820a82132e1c0848bd486a316b4158820a868f0d441a34df1864237c28c0c1df042d45fe0ca8ba89f673ecc5b6810d16753ece0888113163d2cce5ea8fb3166545f61d181ec9a9b01440298d4c90a7216c17d8852a2f7103c8bccfc907dd45de027813697a30b6c16b8bd0a0ff0fe483f902c9b5303046d4517598ca3aea41cd17512fa0bfc41c517585f60c0441d51738b5a106c8b8c5c90e8608328b7ce2f041945b62128f1ca2d715dc0a643db8b5a106c1ed4fa780163e9a8b4c5a11ca1433e006800503151a9e35390ce9dcf01f4773516799a607ba869c31d07fa055481b90d3067d459665186f69dcb3b943365163863a44ca8b0c1ad049e0e7a8afc173040939ee2d08e7aa2bb1684101505d809241740424dd7877e090c6eb8e46a2b701440e1515980ae094a8abcd71046a181427240f381e6420a813c3cb204d40f6112903ca29b03140b781fc87270e4c8a6515596d62ccc0808b869c57001c7155153800e001407a40f3801e00340795151895e14328a7c235005a07ba8a6c1470d271a4c1964e8b863a1084745514b87aa07b28a4c6010d6544fe2d1816f227d43b60d190ec98e331c472b514787f20e947568c7f98fe2002738c6af1ce145160ce8d52a28706bc02481ec9f8b10447e250e3881210b418390e29ecf168420880c51ecd3ebe2138faea1cb10c48725141805a0b0a89fc0c703fd44f61939130a27706a40f4513987f21bda89bc6c50a3a157289ad0c520bd3f7e2be8fde957310842148ab8a2670a0c1fd875ea2630efc7af512f800e003c0c450198862090c21485b31ebe40641cd512d87563edc65a511d844a4472220c3a5088144ae33a9114a1bf089c1614c819b7215fc8904bbf977e437c64051218b3e13b489084eaa2530b0c32686050cd9159e2b381f6a24f003c00680f6a24b1b2c3ec51238d9a1c22890c4550a1943561fe815521aa32d288fc6db0fb1447606482c2a2371a5428f832ca17710a485d511986520e6a88bc305048610c462e4341863a0d0288ac3050486444e2188cb0a1571074855511189420212290c5210d2d443e29d853d0d56119a886c59721fd442e19583eea213003c00480cea20f003c0674ce798be203467351058d46163c0ac83428dfb19d437e4d4b885a10241828d4aa04b0fdc81250f1990231d40a790f0a20743746548eaca20316f43ec4817880a205a87fc3ab20ea32d287ec22500ee09fa40bc811102e43ee19d8f94a1f3007c0674c9f885e327a87bc1971aa543d6193839c8f531af43d4471d8e3a1122874c3bf073541de13b90e904f90cd6219907685530cd415450f38c8a09f2877d0ef1c8d43c634c8c66a1df0fb47af508ba1161cf219dc405067543b61938f5ea1d70b8c18c4b218a36146419642e785ce2c8262cc243061610bc62c50e9804615c26a9c4230d7a354c72b50e787220bb26a2c6a71a89439662f880d1c920fb467350e38512329c408874519cd0cee39d8c6519020cec63a50e18d561a9c7ce50df867a31d286ec3fd0b22057c0fb50db882e1112653c4050b2e1cec6328ca699cf10a46734f8988423e22653cf43194e1bda86cc1a10659435e39d81f6a1ab1cf43b9833e9d1706742d883811d16082a869c7730e8d434602480f6a19f1aac2f250cd8afa139a084c10916653e7633e8f9ca19700140c250c986ca00b41b150c785e60bbc0298d42a18b002c00280d0a18716cc214820a9eb710a47ad4f2d88523cb2860c4610302334285fc59f09da15fc2a050bd99be080285dc44518c240da766c407085a3b3285cc47309611bce14780b50ff90a7614e86f28bff17fc2fd8366a16f19d406c82f0a16b145c859c45519a13ac60dc8eb0a163180433750af82f608ce1198366a15b015c17850aba03a1c026bacd750de542a6745837ca14f01246a150a58c0a19ba851c3210d5a1aa412850a18a2e427e2cf84550a7142762ef866ea0cf2034833842118be2034796837901b21df414082f2a13706e40d98010a133203c13a509788423fe21bcc4230b663d8c1bc820aa12b009c0148366a047009c8114cf58b3e33d2849c43b1fd938ae00280f69643024c715410f9642043c080810916ed3bc62d1840f1de1424628f8580a11f103c0bd9022a11b0fd4223508b8e6e0762339cf8b081e168c70887b50ce63f04797503b886640ea0bfc6af0b4205fa724c5b308523922156cebb1aea0ab2724cc5f101a3922304c3610c120d9274ac4331d293e3e1908f8e82ff05fc63342ad814e1994156508984ee09fc0268252852b0a541f7508780420612842c41d088d420e02881c0a1030a0c154507f98fe111a83ecc7f18e940e61909038a0f710bc10c50798b3e139283bc5bd037a086a83acc9308893f2e1448fcaa0e3164483850738b220fdc838c15703ed41be0d68eb0a0db1034117903ca09310341179048a0331ad40c79018a0d715f40598098a0d3101440150678cea3b2a832c40519013f4e28e86c50d523f4a831c6e71f3d357621485b3202e3b2a62ec42918b9353619083989893026c6244bdb842e014410c4b91881a05ec06281fc96c31ffc4068e5685bf2f245c382df17b5))) (q (q (ReplayFast.packedGroup 6 0x436a1d0c7a10abd09061d08240a17727843328a72a0230ea485d4c9399264692699c04f07aa2e8a221cd3308853ebe89987889b1f45d43c44c618b2e411a248c49115d12e8e095905e9733008402581df01092c9620d83f70b1607e439d8b2520212dfe1d5926096fb3e6c6308fae8e970b24162808d0e950d861f683e706c10c0e150830296f302c48ca47e981721fa259acba3166a073c5cc46058c0a1e9a56fc0091b1d13369098ade899313cc57444c7899213345be84c716f1133626584cd1859132661f8b7f099230c2951c3b30ed54a862a48beea53f0c04846529d863e1df2729c2891ca54a6e0768f00a533162493152978b1210742d59262831b162c7ac818d251137b66f687bca52b0fcc1d58444a5270ed47244e53886e394a948c6d324bd4a3e1fc8d7ea51b0f6c6bf82db1a194a2e2de9220a5130fdc90d4bd181b22f42943c311193d4a1618382c2a4fb10ac93e5283875e3402940c409196d2f465e882dea4ff02fc161522f8b5648ba93ec3af1c4549ee1858b929d9b0f1c76652798816381a93bc71b0ded307660e866ca4eb03b419a527387723282938d2370a4149be11a827ea44303b49105165a2ca3b2a936cc4f0a1549ae3368fcaa4d31064223526788020a940fc4b93881611320eac1d5172549960768de4a4c70fe468b524d8b164932930cf4918c23c6a92fc3bf1dc149766308cfca4b716248f752598b160fdc90152578b120fe49015255882e346a929c19506a149460c68444a49f15d42a047c58b161f12926c5c519861482925c59f0a813e0e21981a91c451ebe3578f828a5b43743d7852ca4930d0c40583dd1f29491e2d180c1040948ee203923aa48b10ec77e4ed38b463b4a7a7c321086a3d3a921c489167d490621d8faa8e5f0ffc3978eaca47f01fc0f7523d992607da91dc321075e0d9291cc3f920650e6619083af08560e627e6c3cb1f9948de66185caa46b036410452338f7a48c66328eac8ad710d42b5522f89ee1722916c18f188548ae35a8e358b563aba69dc6e51f3d32fe1838cbe983b313c3374c0b8b6a157a5bac42f1c691f9e60e8c0b054e2dd2394c3c51a75038e3f3872901c548a621b8efca44f15d410052258b761602911cbe917de122459e47438b5a10843a15221886e0862752c321081a3a92654cca91e31487e2038321075e39da90ec31304460b1a90dc41d0889486620292178e76319481a8f42a42b1a640a78feea01f026c8078e409f7f007c7df410797ae2cf40838b8a8be72ffc5fa848b17dd087e2f9821ea42713cc57b4c95880a32547204ae5893a311a54acae515d62a5482a89ac8fe30024002838d038d1f3636086470f9a1fc2908c2c10271483e6a086f08be338a427f8e2c88a7131c2f8845309f9008e0118276843f0a8c10f520d8c0e47aa905c3bf1c1d359e1c68d66a41319944475207881607f2873c3ed21cd48160ab908b20e1480e20d85ad1a3148063c687850f9547fe2dc842f042d47f62068c8320161a0a5d0c04901090cf619e8ba0a3f73f946224ed5883a16bc76a91a49cdf39bc75751f98afe15e429c51f7942a199457e51f58b6a39e2444d1f5111213cc44751f589f213dc56f51f3920a232405488ac9a1716ac68551f18b3e14e2865c00d219547be0c9842106a147b62ce8204a3d716646334f7b881a088c7bd4f15800e001403c91669b7b3c546de866ca3d341946d1cda3041543de18e90f6a3cf10dc2df8de523cb085c0d08fdaa3c706342e551e18c4211e28efc58b1061477675686a31d65476e1fe81f6a1db109c7a350518f1e112262cc3b718b115ae1da9050808301042b54fff877a43b27c8c1671ffd3c361488f909e13103c784452187fa3c32195c32b0a41382e0288e0a86d3103c7f38fc906d1476622e8ddf0021472e2118a26a08f0fdc8e545fb8bf6411a8ebc6d30ab93d9620c8f649a1b16ac68685c6a3ab107420c84171461474e5a8849116ad474620186f4a39f10040fc51cd836236c27fac3f91fe940a61e69028a39741d40fc4e1d82ca38728e4c5ab0b5a16a44e5516d81be45b28e3c5ad1a6132a66548eba9e93106c7a4518f80ae358a8aac73b1e86026c20682c907da39da62dce771e860fb462d4d2f883634ba7fbc0df1fed2c8e08781070206042c5914b1d8226044458e4b5f8016001406647438e861722592c5ad0e721cec62f87bd041a042c2e44b1fa2aa2c7c592810d16bd3ea6015846689c7138c7d441098212463c5928113171119661498658a38b16ac68c51c38afe15e429e51c1880207da737ce6f1029342e68585c8a37f0bfc18089d6a37b0fa41f18362a37705c40f751b9801e002406851b7828a06128dac41d1a1d46ce84a8d469a77101c69d409381260fba8d8c53709cd377e28d8ddea35f12546164f6d88023db28d6cfe7040146ae04d91a987ee07e28d3c5870b0a2b128d2c3f92109387628f8e1c90fb161c2c2888c90a7214c43e4d518bfa11a21c3c4231aa20e1a82cc85910c60bec4424fb3885610b46644f478b563d1a599cfb316650c8e191832520b1468e2078fc91fce0d928d0c5a309c9467e1fc8f1aa33b370c2ae519b884a0d428ccc4171a2d465e3168dc31acd465605e80109bbf0c8c6ef4e1d864638728c9c5ad056208228c8c41b088d408e81180cea31f0424083810b1675463635883629b77) (ReplayFast.packedGroup 6 0x4d462da87d8a69f334c00884610a753a6e89f8e9aa69b11e423d85d9000a119a5c1c41119b602cc10080c5170514a63518528a69714246ed53499b0e157c3678d8ca68f00940278084a68b196c90e503b87524be2807c3212075312622a8c490d323e1c8fc865b201e34829a1c6990dee196c7c353418e7641a299fc59d0ba54cf617f902499bb166c66e533b80fe079a99cc3a303dd4cde03f81eaa66b020c0f653338b7a39e2998c4071a714cbe52480df1381423e19083b1211e3a540084443883a0a0c1fa844296d710c412182ef16d60fb41d19018971f317c4068b8ea65b13446b78cfea6073ae483accc326053b762188edc9fdf0fcc0aa907503e531262cf8fef18ea053c4048c490f2915b675691dd101215b43c292ac9f2f0fe47cb902c9bd71fa46f58098a657058c3f45329860a391a731c5b92136085a2fdc63f044631542fd8e63051a1aa42f24f5f89b6461237ec42b06163d7c770824307da1ad437e82eea46f06a478081e501ca03a466943df87be0a7c14d8fe59fca07e28aed2371ec13ae62c3922e94d30fd48e24961851e02624a1c01103060624059915c91f70c7475c48dd81da0bc2453d0c315d50dee1bd88dd114e057c47d48dd82aa05644b0437b928623740ab8a688087010c1bd4e9b8b36174c2be8f5501823a6c85b532783fa07fc1f193258aea085a991c3f323894c863658f9ea63f140409c531d8b3a36228c0d1bd23020d9a98dc40f1b5111061f984409ccf100c75d86651ccd4c662d68fe29d2f203462f85b31d2e082a660c58919823ab298bc40d1be14c562c48e90a627317c40690c31d2f3a5c7b1531183a62cf2913c6a7227b168466a8c66845f08bc7e4439581e203bc008909b2279008e011827c87230e541c883ee8e2704ec01e87128e2b00f404387148d8f489c10b420f99c209f2049c05101e603dc107809286531b1c194839ca61f145c788507989fe41e2957c215042615d4957530d801200140e3419f82760dd40e8819ea6034c04290530b82be4a9a971c3f71a2d447e2dd911ea5830e9491e50a3876a428a93dc42d24f52dfe1f98b7e899b13242664d33894234ca873c3e921cd43de1d390f6a23f06c488f52ab87824b8a941c5bd25811b6600486d89f3310ac9414e618b3239827a7c3b51e9d135e26b92aa8cd319a47cc4dc98942372272ece111cb909462188250999f0c3466750a38862428a8d6c40f2359434e1d390d29b7716fc6dd45fb8bf217ea738c3cd1ce14c260b98fc4a58f106c94f4d999b324b1c6f253079fda3b8a982c51b0a75494692885c69f2b0e8c7ca430382220c0a7facff50f1149fe21c83ee97a3104493f4b6b96d63c6a5c7cf2d05b63b2a5c2c31d22890b7e5e882df171e0b645c24fe18b2a411a220c41b08823e22082c3f7083616b492c8447020a3f828fdc3f723f5471620e91c4a6070ff440153018e764bfe3de8f4ca5ef1a6497b52b98b2e0fdc22392b920fd3f561d88fd4a5731a643c492b906cd42de2818e72978f053c86b4b6b8f0e317c40690b696d316e475342a7978e2dc41538b6905462daa882d2e107ba441297ec31d22094bee2c4902ca0fb41f422252f987ee41d483950b79e5a42dc76552f7829e47aa97ac5ab0e014bce05181f2a5e3162483f52ef901a1df416a8700a5db16248e84ff78b5a3fda39fc73f0b194bae1e3844ca5d314146bc52e79a221602739c59b1ce52efe39d8c6506762efa324c3a5155516461ea8590850f192414352e5877e3f3a970d2e11d594b8e0d88542a1ff0ff487f52e190161e3c94a52df893a1572892c5bb22494b7627f8ddaa09f020c8274bc7854e2f1c1508bd8854f0a9c1528bbc9d170e947454b6380ee089413a4b299fb63792591c6211b7d221e4438b1d89f22252087c10f16462c74594810d16c5482605380a512651e9e904885685e70bcc3d382ec819f002c00280ce9c5f38bc10552db8f5e33c481452d986420ecc1b252d78b2a02948234fe388360bfc7f18ff6a5ab10dc6b452d3883a106455d9265145d4b4627c85caa59f10dc0768212a59b050410052418b7e4902965c587083619947484b83886e2e0a964c2fb10014b1e0728c689eef102c2ce8e451eee0802962c21917b63da2961c5a9255949ee1e8927aa583147c0da85608db3003c00691a28dab1b6436a85e4a3ff162c7ac4f77a3fe4acc7bb4e9187f23a44223501387ee028c80991cea57f16ac95ec5850e371c6c756460585120bb464c860505854aee1e681e881c7038c33d523d87ee48f494450f18e76319487852b9829e1cec8324f218a7a3c8429c52b78602469295ac4551531443620e8c8987e644325c1c5b91ad231a410b47eda0ba2e0a3a6c73b18ca419464486f48b2301f40f7452d883a3d1a15fc59102be14b215ac2b5057e0fba2fac5f50d121d343f686c080f301e40368010a56702340138c68a5630864957c3e304053ede2038ec88e67177c1da83210bc21764128468d86023edc776464d80aa11ea1b7c64d0c4e179218fc68d0a5e1aca09fc13f06de0c7c399819ea55b16142e34161a0ca05847a1454b8a2616a42a54dd38b6a374a1adc1a3035a2de2014c029057a0d6c2b852ab8c9e024426052a988fa177c2604d01876a340293bc5890b5649da953c51323bb163c8ee52a5804a1192909c30b0e2146563c79175874a)) (q (ReplayFast.packedGroup 6 0x509627b94249be310d436d8411172237c4711828b037e06dc0085425947e04144dc542387961bc2a10c3a524a147368e68ce12555401620e87bb200a1f1a8d6c6991b39403e1da900e989b158c70f8475235a3132a0fc73518993a267448e7a9c3f15dc70f4e899d123fea7bcc577189935861f68f788cd719ac6b0540ba8160042a0ec41d25293d0628684e71e8213aaa0dc4f715ed506636f86e706c9472e20e84272395501e059940691c7504c47683a511c52bae27c8aeaa82f3ab448754158a3a1582a09c3a90756296a9fbd3f714f915b60ac856ca8230cb480552a9a5521602a07c5d90d65503628b86a72722117c8f8540b9a7e1ff2a04ceb915ed501e0628f0aa80b15e404c503d85120c1481e4cb199c238e4658424d88ee09343185403877e09d29ffc51d0d2d40f6208903ca0db0a241828c8f098a41b49ff52a383624a8a262c3c9060a088c03584c482171ffc404880b18be1e143c7810aa8031b4c0d8925ea2eb0fcc8ba53db835e4f6a39ac0b30e694ffe05980108f9b185c97d91390d121f329fec4110aee147c6268201018a0622888c04f22214fee27b8af88fb73ab458546678c8e199c30b87da9eb716b48da85c90f761ef43e38c650f1e20347b192fb2272467c34485ef1eb6369a52ecac51d5a29729fcc4f712011fbe34d87eea7ef2ab497e8b0aa7eb0a2418282c2a7e70fe48e253f18b821c429f7c3eb17b634fa9f6c5bd086e086410b81b51fb54fae27b8ac2a7d331949f3cead15914f9627b89b4a7c70e943518f969d1f145c2cf8e8ea7c3179407d8668a7bf004480d86e71db54f760278562a7b7069400853d9834a058c0f452bb97224aea9ebcd3f07dd3b6e00880791db54aee0b88e1d1d8e02cc00881af25754f567b985bd085e085c0da8b75085e2f6c20880f71fda001c4a19206a7a702cc04c857918994bf61d392fca35b02cc8d653a780aa004238fc5ad0e3e3fda9d0c00d000a0622899c243077a44627f2d3a705d91d8e1fb8fe485531d8c1f9841905060aa48994735818a0042001c7350005414e28d93a08d231a440a485228ed70ed43b54fc18762088c1908f8f06c23a54829828b1f8146561f99194a7a30fe419d8f1aa79f41a46618eb8a0d710dc1448411229a1b1c9b18fdb1ba241ac10c46c78342058c363504ba096204a9e6c3fd03f137762ee8ddca797166c2e78580a793196c80a528788124a1a9e3c3e31fd94f1603c914a99374d8c2bd816319354f0e20d89bea78306a4366925ea29b10448a653bf89e213aa9dec7db0ccd328e6518eac8e530c1c39453bb8eda175a65bc40b196d4ee62d18797227e33dc05a81631ba24d8a62dc73b18b50ade2d689be85670acc15b83eea76f1a0c7cf53b587524b5a55bc41d082e2ada3f5c5ef0d4b1a943f58780a7671a243f74b838b3a2e0a3edc7db0efd4ec6145909a9927324c8394e638822398a6e5cdcb03854ebe18893a8a75b12ac3158dcca75738c468a87ce8de73f6c37950518f7a1f1c19d9050a6871074809531989ee34727d6c09b029e1a6432d8f7a822b046c16d8114964b0ea47d647c9a6861bd2088c403085216242e48d0f0f761ef44068c651ec6474437b86890c2e17bc32f87c8820b0fe498c4103964a0414081811122e549f665387bca31f0c8473b4f99a4fa463c7cc51e5886e479496a4e638b3a391410080270866398c0468d68a75310ac1db8b92a0030f3480053a7828e071e02b81c686f310a462f880d06f21df29d2c321076240629d1c5970e721ffc9338e40a74305ac859539387c6392222cc4591e091e562cf8b7908c21e529bbc62b27251b5636a9376a73f1ce43dd87ff1e8640d42e4413380fa04ca9cecc432737063c89253998da649f29cbc6af21414e56357923aa7271204684805507094e4636786c50bc94e3e34c92d8a71b373c10c538b8a2e16fc2b053898356449299ec41926794dd621785bd26ea2dd29c3c0771ffe01ac0085385835a4dfa9c1c5bd1e16086a7facff525294e062bd851b02ee3f6c10c537f816a031c008537d88aa14048fc84e6a6f7112c1f18efc9b7736ec2ae524987f2162492492fa821716b42c483f908361724223810b04194d5e1ea85cca6673b4c06085a3227e058c9ab5327874a3e5a80fc08d03ce407c00f8010a2d705c470e8ec70fd206bc03381e69f170f540f74f0fa2d63bfc0b781631b9d05f62de8f8b0a2e16840be8c67040214ec0ff86ab07c6117418f821701223c2a0bec5bd0a2e05ac0be8dc11e1e3c2c0088475266537062de85170b4208549588dc11e1539d62088e74a2d706ac77e8eff264e0fa41f180e9040245ac3f45379866e2f8a9bbcf0b22014dd69598216a07310ec36d9038a6e73fb43cb5371835605c495d4c7f9d760bec63f4ca58a3e06d40b48ca4a6df10440fe536ba6d64db603e81e4a6d7068c0d687e8a55f373c9575369a3ee1bda9abc20307c6373c10992b1034e4d5c6e84dcf81d2373a9b3cf0126be373a9b2c173089644fc77183e5016a3e446e8801107c6407c1095363886e3f6c1094e978782090c74b5361a6be10cc2d08213043206cc2be87e91bd64d629afc0e91df54d769a98de4a6b716242e3535999aa36ba9abc57d1bd54d4e0749352a6ab426c79e5325885e4c9467b4dbb9bca38e46dd535381ca335476952f798ca1cec83292f718e9) (ReplayFast.packedGroup 6 0x17243dd8c5f1115250ea0d89c10b121c7a445cd1f145521f69c8869320151f36042804b27b9116e66486e50c4645642b14391812610242de842f1ee6085c5ed9407036a481c4a1802d07220a249424391a7aa024a1a4c4f9157908c69568cc31ec1024e0498acc845f12ac01284b0840f0c841da8e768127024c44a41038a2e157402c87d881270d24049822f07221f342c4820712da0fdc08189b910061cec4e787bd245d081e2e0820707223f4c35785170b7644943658dc50aba506c7ce8059248608c422d8c852052337c29f4391840e1abc28b840d0b823a3c6dc87b702da21f438885bb224a157402c8d3f19be0e442b547cd8692024c2c493d3284a1c2492b891c8127081c11785c101261c4421b85bd0a2e37947f98fdb1582117470c4093840e08bc2e08711201e16f43578517081a4e2489286cb1bca10ec7cf855d0c4e024c7f68da51ac23dea1a6c41d082e2692117d0350b16040c4e0834d206a162c103822f1612222c3de87c10f8e1cec396878f20e6242462a84f90f993156589890915d246941e682f90c8a3c8a117c207201e103421b82891f6237946e286411fe603c407782e31f3a383c1178fdb18aa41245b6c5f904f1222e7ac8b1286df105c20c8a2a869b4fc41038de5069a403c81a836f16da222a1a6c6cb1f3e10ec20681ab104e158c80d862701ee47f46d2808d1ac23dec1a68d5696db0fdc6cd818f16da48141d48aaa96db3e6c469488b9f36290a1b7c6cb1f3e222c1038fd3206a162c3c4873b2352311404d814f16da0f340d5900103d63bbc41385631c3e12841b784ea96db0fdc48490711611222e81a83f7040e403c44591d516da1ef43e3873b0f1e408422382ff147d2db6103900f1116475481a858b16da4094a048af896db0bfc51f922f14a9222e81a85c106923794a0d850b1c56449c6a3924516da06140528b9b15ea055c48047cd886e0a2470e83cd0356348c7ed80d902ea07ac02f904905f20462384c2ff12791c1e27b8964840f1f3443f83490f9a20c4433922b23be081c3838843083643fc41293f108360fcc88f912510ea063c1d28e2e840f0d243e6883110ce1c24915851723be081c788927f10ea4b5c20b83a511163f842658f12a4570d243e688671062440c44847cd8f9a2b3240bc2ff24d11f3638483490f9a13c427b88172456162c0818995136a440c96b89bca457251448d896507e6162408587c91d5a25a240bc96d14f6162c27b84f12556145c9b78b131892162c20e90ff1202205c9158d868f9b0d243e6896d0b164f4e08189c0a5af428490a90b48f9b29ec38490350b16151496b85ab083a343c99185c905fe1eec3de87c7101a31943c78e3522ea1f3296bc58b2556145c788936f155a105c99383a50d324b5c8508af8a6df145c7889389155624249a4c41721fd4aae8818b08a06b0d244b647098e1221fc1a48709255620c443391df2692210c20d90ff206a45d441291cd10e940d61f987890e7640d48d453498e124aac433834926921e248ba883110ce21d488186d3037a440444853499062219c1f991df0e7646a443388310e7640d686e8c65112243c481a859f11154aae1a487092556477c2d685c90f76317c62187c70f1e1ef439d934927a220c29a4c18f105e0fdc6228f1b029e0e8c0e881e910394aae1a4870910ce20c48ef927f9086440c44885171e2221d420b917521fe1e34412878527121724936c5ab112d37c62c581028e132c746f885c10e12490e28b850d0e2216ec36591250aba01646e38dc51ef303e45c44df1869237c42e0850d17e93cc688086cf281939be2d58e6e9be313e44af8a6722062b8a6ddc06b03d52bb60d585bd26911c262e085bd15da170428687090e212c7658e8ae88e133c1c922870917e934a627b871e9a0f1ef43e3878f27a133e622e84ae989b00943fa4aed8a2e1c44560c6cb1b75143e2e0850e94db29b4560848724852b065f88495167129b65f28beb091e2cda43ec6cb0e21209e3659410816f502c05b80108fe73cc4419882702aa21a2384c4f914da2bb43f98ac1220a23fa383c5ad10851906144927e86a71044008873502de08121a4c34927e20d4c0d892ab04924ff21a9c34925760d249f886cb248a16ec208943120364ff40d28735189e453469f93db27a603e421c8d070cfa0d3c171866d19310d269f8942f06924fc42dd86cb189a50c21a4d3f106920d4c2e08c4f0a1650c4383817b1be2337c23a804b095a12c4320846a8e0f050467f8189004232f21a9d42d0aee0d2420881fd189e33e443e93f10d96063c2dd855d00b21cd40a3943108e60d4c384841506a2210a1a9c707201634a21a7c5d928690d269f886cb1f3e06ec0da843b0b7610442e0936f28623de493683530c4e33fc24d91fd069e0d24378536fa80e4dbaa1ac5dd0bb60cb4694543380a2337aa18c5c1189e143e287888917e950be89286cb0b76145c2ae80590b4205fc7b38411285a05ac4a1542d882208028b8c5ad22e1507e06f8a42a7fb1b2c2dd8e1f0ac2147ca0f4cf9989e33e49fe4b89a65e2e229fed41b17e937c61da8df099f3313c67c4c4d8ac231349fe5411a856158a941cdb528221a0a1a9c6cb250610ec32284b3004234fc0c4835307de0d3c3784f79a80e3de42ae542b9f3e38e41c2542985fe235aa13c095098138b613d8e2d095d)))) (q (q (q (ReplayFast.packedGroup 6 0xe46c88b1083616b446888a10b0e39bc2e491730f761ef43e38c5f0e761e3c1058c4523524a2409d803d033e006404f800291ab28cc070c589159a1064070834f11aa16ac2e487bb0f8e1e3c82e8a29171e4112514c5ab0b921f1c3c792950f7a31945144bcd881a4a241d18c5a9453265c4c09139205a024c11183cb06263ff246acacd01c21a2c1a78419139e16b42e487bb0f7a1f1c62f873b18ca1e3c105905d119e25ec5079295150a024c05f93452271233e1fb8c4503a23c6a070c34f11de16242a280e111691a2e5668bcd0b5a106c34585890b921eec3de87c718be31943c7820b031e235c7a9929524ae0fe489c86f505f2196c34c88cf14523d3c50f48cfa52a34744678f4f1445233e4678f4513a11a2e5e68acd0a8a1a2c6ab8589083616b42e487bd0f8e31943c7905d252a495c1fc91390dea0be432d869911aa281a6abc58901c11a2e5668bcd0d1616b42c385c90f8e1e3c20d87bb18be3d4c105818f0d9645cc555843524ae0fe48cf82d30f060e8c5fdc31b07391a2e2c3854501c3106c2d685c90f76317c10587c70f1e1ef4632917301c2495c1fc86f5233e0b4c3c1868b066604fa5e6c34f1381233620c88cc851b0a2c14684c093cb063c7a748c39d76279242dc5ad134d212e09b8bfb1c1a2f322b7c84b10b6230c43144cf9a3a3aec332856f099d287617d88c88e7f0a0c39f48d59e8a29ba1a7c34f15ed230e2d58d1c869f0d3c56690d31186234c4e987c31d7621744058ca50f1e3c1c1b788ce91870d3c56690d3118623542e587bd0f8e31943c78ebb1f36215246ac419194a172c3de87c718ca1e3c75d929513bd230e20c88c3119b0bec3329314869f2b348698587012645a46528f07069e47546ab88cd23c6233e94a92391439233646a88cd27c6233a6abcf07194a161c1a193f70b5617243e3878f252a48e452b434f8126104405f81fd1e0e329421d8d9b1bca366499081b5005a00bc1a792831aae177c093866d098d43f62068c5aa1a72924484896d0832161c1fb90ff23c642d620c844507522aac8078a7aa0ef48e4555507385f2316a49bd239126d417620c82fb21193b068398b0891cf0fdc86d46a58d121a921a1c5bd0686370407480e51ed24d641f180b91e16085a1a1cca51e0e0d0c47383a511bd0d0e63f88e711be241c46186a3063a104405f8ec10685406e1fa92c898ff0fe463f4dc18b4216f46e080b9256132962de8ca5203602e40568dcf20933c2c10a501b8b7a32940bd92af1e16373c80d473f88020c7439f417b881e05ec0fe50458b124fca820c9f505fa28da81ac5890b91408e5618ed113e9406e10c83eb280a4ac2800c6eb20ed19667e986ad0bc912fe25f86589f6727e47688ac69ef73b7c18089d49ef30ffc6c04f6b8dce158a795c3f924a13c8e37385608db706f436d938a9cfb1ef462dcc6518b5393e012846a98b739f462d46938d264f5a38cccc923390b166788f6b058903ce079889481bb037406d8718867b0ce419e4e33879e09f23c8c289223a0a243c882451f3a442c05b4e19868e0b0a707c1d31771365e2ba8d969a9f353c39a4d598a2e370c6ac80849bf30a2c04c4dc3804a008429d4d598096013c73c4b899b86157a43ec4f714dd143e6c880cf0a1d14de4e180df1495143e88381c0872307bc6fd84ae8653390437b821b87fe2522029c053009209f2079c0f31a96024a0e4c1c9167903ce28780930b8203cc7b980f9062219141e8808304fe089c13e876921fa1c3420480fb043611d46648fb30da606c479592e5065207ac19386b30a6e02dc2858cbc843712bc258850b09ba19a426d93910592158c80d81a51a7d03ce04983110a1e102410d8e6b01260e4403d806f08120c441e880f30c8a150c13b8223044e03e489385bd085e34fc43e8abd0ac12c9e27891708723102418883d101e6191413e80531cd6150a10dc50f0c8a024c18883d1072210242e08e6b171201bc03d821b2082095c12985430de217842ec85df164e02dc8178141216a1aca10dc0930e1a143c2e08391171201ec0378409062239ac32283d104ee08741118227043627044848a7b162625b48698aaa843710242de842f043606d443e8d3f1c661bc2693c5d91bf12e2620483111cd619141e8827d1992191418884af0962142c26e8b1e8f97317c3dd87ca81e71134735842f01e5149e5ce8c050a4e2fa23e6c3ed0516408a287c09307a2328428746978d1e1a4c378450f81261a5c2878e0f06220f44204904520b9143e28780931ee617042868b1d1711143e34b850f01260c442048d270dd21b9431f826d1ab203243e64d59858e0b0c33583ed27fd349e34b850f01260c441e8870d0b82349c0648085009e0134025856304ee1b3c362822727c1349e188850d1a4d1a5e28780931ab21a5c707cf7301f11a5e18883d10e1a102470786e90dca190c31f93e10a3a1a5c1f4844c9c1f0c441e8840904fa014c2268e6b085e03cc2a14d5981260c442e0850d0211355e72782c69a47193c33649438446222e7ee8c8e8a8733246ac85628723313ca0d83910b12024c821888b078e102495d8e6b089a10bc4a1854298ab063c9cc4ac18dca12ba445c3110125150e469888b13150e46627809324f60e420dfc24f037e150a55ed11b07dd0e461c885c12836142c7bc49a580221cd404c488b8b5a) (ReplayFast.packedGroup 6 0x1cec3998a5512f60c3c65a8c5715092c965878587147a2702587c00316192a9672b8950947b10a4929476b8b522c3a049c0931e991cce212925287bf107430483f9200e0de41ef8e408c131e1c9d1908c837f107420b8aa4836f1b4c218840f076a1ccc1908fd30ed606fc6d085e5036e428c30490af00220d8c147834a9243106c592484d87ee162c2d6841b0b8e494451e8350899f0fd4592400395ee000c1ac84ce837b06f4948439992420b941cc44cf80063d6c267800301e6283a37ec82d196a21321dbc5ab159d0d3e1db86fc80070d3c2de922100052f3639d8bcc869f24241a780f30b82355c7b284f70a1619c45fc8f7b8cca26026abc34f01e63d946ab85870b5a13dc2e487c70f1e283c9638acc9aaf1c346ab4f65869e0d641a78f5b81e617042858f5a9aaf0d3c6ab8f6509ee211a7b2cd57069e03cc7b28983099e21227b2c34f01e6161c2d585c90f7a31944254d57869e0d646ab8b129a9f1ef46328d4e9aaf16b42c385c90f76317c406800321863d8c0c786b524be355a7adc6711ea71e9c5fc4f459a3a286a785c2431dc20e6c0c7923521cd34e62188d38869f0d3c4e0442d81ce03ac008434f8b0e0d3c2d685870b8e10b400187bb18be3c2c6214f2b877e0c34121808121e510b62168acc9e17063c948442d800649ec2164d578f76317c68f8aaa99cf1eec3de8c5f0e76347c5e6442d800625b418789c1080a32a4386842d0b5a355c50d8e2f19ce419c1f689f107763922717c4050b0e4e7a6abc70d21c62c4a5bac7bb0f7a317c39d8d1f196a296a467c09b119d15be21391628007000c57b44c98812045e18a8e6a8007000c08b870d1625045e08b84030cca49da08bc11709ee132407988548993045c27880030992242450783151aae10bc2de8b7517b6085c07281b50ade3c2a6abc3150812161c735834e8adf3a8c03a8138822f355c08b84cf814e0b6e2c384ce822f045c16d80f300061c342b74d57822e0b6c07989d2822f0b6c00181171aae3b4438680f31435355e08b82fd8e1a227208bc0f30b0e16ac2e487bd18ca355c38f884b0b7a283c2c385c90f821cb417e80a7022d355e75d8856909f34744274d4f9d76216238ccebb13050b6e00187190816353c16d898b085e16f45ba80e5042e32949628f0b036a02e49038cff17260c540938671098d1c6600183171a9e1c6446b893d22ba293a6a7c003062e353a5c9c3d11725353e001870d05b6353c4e080fb1aad1c666a7800305b6270421785bd042e2dd40728f0b00ea3c1c28b871907a243ca6abc42f0b7a085c5ba80e51e1601d47838bdb1aae465c664845b0e320dc425783d1078615dc18f86f097ab16ac4e1484b9d76260216dc84b14910b5e5ea82db05ad386618b8e6a9a9f17046a7484b9096000c38685cb0f7a31943dd8c5f068638645558315206e35821a1c5870686244a70cc5cb0f762e3c5eb4e0d9cee247a6f6c56d1379212e78389c100060c5c4254d999d76283a425c00308561b4c1dd85872336063c1ce83e51cd5086e202821a8d6325548f788ae85af036416b8bd48caf195c26042338d62060411942d785ae212a6b0cebb1191355e5eb8bcf05b2300a6a7c50717e9328618b83c2979b255478c89f297132e242ae4117822e036483d4bbfa41220dc0548858946329ec938896c8caf195c1f7498f946247bc4c74a4189ee20a251ec1d11bd928a69f5887e8a6f14dc44b49a59a7e2692512c4111f81287e2cf937c93cb0eac7f745fb879617ea4c4c3ab2209261682080ff1ef525f62088d4e86b3506c44a434b86b20d2a49bc40d1ac124d62189132924310ac998491588aa41e21a6c41b0699239e0798b0c91b312749a348d585124ca2468c4311fa91cce2188732919f3284144842d060e102470c48b1880a2efa18fc607063d228620290f08fdf0fdc83e468b883638ba330c3f72519197620c841d10c5038620b92d28007000c26680e115ed05fe2c48f2a81c3242456680e1000627042c38a4907f205fc5898f65202240b455586990da64b920bfc3f9083616b42c3865d12da1984892817f031e29ec1d58e2e8cc3106c1a78b0925c20d444f28a7a8cbb16b490c82310e8a4e74584434f93820d0e8f78aaa81c3038457b419fa7f6225a0bec58b07ee4942070c00309ee2b3407080f310ba233442a40e180062b340708ca51e0e05f40cf8aab14f64bf4584419f8b0e0d0c46940e18b0e24244b68a4907ee106490c90ff0f1242d204fc3a911cd024e20292170f79000e1a785450d16038446a85890006027c04985ad083617243dd87bd0f8e317c632878f1a3e4a540cf91b51cde185c330865d143d19862c48e6f236a185c2d685c90f76317c68f87bd18ca15140bf8661147a44e481686470d3e1fba330c5891cde46d430b85ad0b921eec62f8d1f0f7a31942a2865da27240b432e86612765067e20d85890b5a17243e3878f252a1eec62f8d1f0f7a31945208a31144a0c8468e902d233e275c34c83a31b39024e2c48989131e10742d585c91a3a1ef43e3897d18ca1e3c04980bf22724a5432d921d1309027e46c8f5b1161000e2c48003013e16b420d85c90f761ef43e38c5f0e7631943c7820b252a233c49c8935126e347481683b5064246b4490409f8b1226244c78915083a16ac68e904521fe17244be82f9130a1ef43e3878f1799)) (q (ReplayFast.packedGroup 6 0xa361468580a00f068c4784e07862a381a7feceff1c3a373a7eccdd10aee15d410b821507d203a46e78fd902993d9678081a926be0ecc7b24fef82c211f2741c32702ce3a0a7f3c4b31ae209fa659c5bd209115be2b7881091e301f463b48dd9e0a0164256476387821d8a148c0ed061a090c4788dd711ba0a446594fd59a121bc27e0c1a703423e8e5bc8e669f1f01f40f34f69875231c2576caed1dfd0c961f6832505e53d96072807d02ca07927adc07d077a48da711c30d1c45269605f8dcf255e069c4d24f458822453405f81fd1cce058c2164f2582de07fa638c41d18e11d8e0d881ec8b2b16543b14f0b835607b2113c643044e09fa757cee302e64daa2fdc3cd062601f42fd4eaba59e03b40d081a71d46399a5b1c30904863ffc46a83bd16c53a4e2c98e929d1710d489145fb8bf61da249ac067002108b61e086cd22c201f41868dd704863ffc13a89351dba039c116801096c703ac0738b63002139ae32285069ccf01f4186812e82cb05940ba80109c470ef48774e0b811a03f25b0cb611d753826733833723b9355e17c81389a9f03540984a1d943a23d265ac43104860efc3689118977f166429e49439d460b1a15fc6a3057d1d36202874c86c3088c6478943242a0d825bac3e7051e3ee2592c6bd1d1528c620c83a5063a3ebc80d444385f60e9418e8442944b407475749119f122442478c30d1c8d236e1d288a2913f0efc785481b88fa36348bb4819914a23c40af88da82c3189c67082f0814f058405380a5113d058640c80a9103504ee09d816093370e8c8cf498f88221902467c8cf19691e6e2df843b1b362f6c8184783881e10ec2df8b251b362f6c6f28fa7261a3f248bd8fe705ce50647cf417b9b364d7c6f281b30fd205ec6e746fd8b1244e22ebd1b9218a070a2b4c6cd1f3e15ac3148321086a47f20ebc5ab08461af40eb85691e8d152e0498af68a571a6414541d79cae065c37e403b8a26339c3de87ab0a561efc39b87bb0f6243b435a86b91c46175c0c7879b0a9600ec0eb475d884e43b43c186b70d721d72467c15521150d2e0cb819513350c469af936101ca3da49ac8cd507ca02e43f4909b1d05045e39c873d022e15ca145c40d08660ed41908e9f21920d8c805900906961b4418840938006024c5868587119e339a049c5870006024c3c6878519ce2c32049c0030126263c5188d4f0b0e2c342d485c70f7e1cdc1458a25022a41da512cb750b0e16a42e387c720ee289451183ab177e11225bad07716ea33f2145c4111b3602fc592818f03fa0a2c0a781d9075629ea6a7ca31131e000c6ab8d4f0b82142c1ac8bf49aaf1e1c62f8b0d1e9227026a7c0bf0822161c58685a90b8e1eec3de8c5f18ca3d246ab8d4f1319355e2c385a90b8e1eec62f8f4908324a5483b8249132d353e1848c990cb644e2673c5a90b8d315e4c28f24977f1e3c5248b7588320bfc94a8a2510d52c9620880bf164928c64b68a3100062dd44678f4c9727090c2b54b9188763f941c241c788760a247f9830901da32141c281c705d928c64c7809300062c342c385a90b8e1f1c3c787bd18ca4bec34c8b9112da161c2d485c70f7a48645184b91a0ee4c5c1da82231fb908b61168f9c96eb2834654896a964b366c6f2930d1c1607f24c7cacd0e1a024a4bcd4130f82112486d830113e5213e1478d38905b0c0450d47cda2ea2ab23e0c3f507e6278a145c0bf08222e440fe935f02d234fc7c74249817e0c4c1d88223191e0d841458fe700d2092475047ad87da0f9c1b2475d8eba1e021a1c43f0e210c469d88e088127024c17ac43f27e1045e3d682f4822b40f41ca88d481274fc408b800301262c342d48115062213dc7a24311822a000c58685a90b0e353c2e34115822a0d0c217831117250d0e9d78343139d0456001889d09ee04545df87c112f224cc2d48d1c8f832c347a685c58f7a1cec7a14115913a13dc2c388e70b5217143de873b20d225ba049c117022a024a37ec6bd1d55045644a811509ee16ac68e8a0e8d6308ac368411580062c342c385ab0b8e1eec4068e57275e2aaa049c117012616ac2c385c70f7a319408a84f724323aec4164115822e2c3c2c385ab0b8e1eec4068e57012604549e78d1d12590f5e2e393410f7904562c385c70f7a1cec4278d1d0dfa487c4164093961e045427b80931069045658785ab0b0e170c3dd880d1cae04545554329901a086e72b8aaa822b102408a83071cd504564c783d7279e04541dd8409085e0c84804900b0da219b470481b903660c447c787cd1f4634fa08ac587127a0eec2d585c30f821cb43de8c650f762034204842f084e43b4380821b06521ad437a865b0d324b9418886b112c6026c0318114931f10242d585870b861ef441a924d0776463c43546b185920b1c1f6828b044a426c1ce43d780062c342c38a3d123a4f3c423411796262b341eb8003022e161c55584230d622c3208bc1170b56161c2e388cf8f7a31946cc46b18d7a3d1a264c3172751045e205811687af0f5c58784c9159e161c2d485c70f7a1cec217897b196a3c645428a1b080e0c5497544c9961e2b342d485870b8e1eec4068e57155625b42c385a90b8e1ef439d8f190992283a1ebc003164a2c6c56d91c918ae273c2c385c70f7a1cec92987330d62339c5ba83d7131e233c0fc4c57a392273c2c385c70f7a) (ReplayFast.packedGroup 6 0x255c1e68e110a56230c7d9888491874dc456c8e11079a14ac9b88b0d02e23cbc2ba87531152103c2258e11234e28a42e148a98f761ef44068c651cae230c54447fba04621fa3cdcd6112011b5636a81570f3500ee21385891a1a19dc87686b70d321a7c74f814f00751e6e5668909080e152c589896d0f2a19cc586879b03ae2aaa3d9c79500051e6e21783af1a9a3bea3cac5a319ee4dd4101478395a6375c56b47819cae239236ac6d502ae1d76566842f19411bee7838aca85773e9415d8d208dab055c36a45158f021dfc28a84b91c091b5658986d50b563be444a46d596262b34507840701e61eca09ec427050610042c58f4d1a1a43b493b87bb0f7a1f1c33b86bd0cc61df439d875d027a07da32ac4f91de90b86230845f0da908e673a8e51229a058c2bc89a4837303a40728f9119a61e546e7415782ae29ea0bac73b18ca1bea0abc157047206e40ba87830f360b8432a893a8f07152c46b417582ea000a0dcc15704724c6c0dc893b05c205d432acf6523aa1952341ca551cae28ba32ac3cd0b162c342d48f4d05161ef417c873b18ca1bf432d926722aa27520dcc23902ae06e498d893a8373055c11c878305ea06e43fd88c6837316fc35788a91e9e15ac1da8e8b144206e43148b790d060dac32a8c15213522a645488c79e9a29123fdc7fb0f791e0e0ab8783127e16f436593211446231c3fdc73b188a1fec46947839e0e1e0c454c7c70f1e22a2463c7891153234c04f8a2a8f0747fc52547679e32231a2b4c07302710d862d5896e82af08e417a815705c3366c6f280e51ba201c421d85bf17b605ee0b28eb482af055c0bd80030ad210341e582e082f7055c0bd8c4f12d905ee06183cb06c1055e0ab800302f6152c3b388a882f705ec3c14157a636055c6528419181e4a64671c5a912ed32960ab8ca512d9303e17d893082af055c6828ce3181d34162d48b0c99c71abc1fb858b083210fc6718a1d1d2247ec2238d190cb6053c3c484f123861cec8d58d0499c71abc2c584190516171c0be82fb0f7a0e8c1d4873b06d627c48d48f4f040e06cc84d809b07ce30566e787fc981f0fdc2c58419087e303c50e8d16981f10641188c0f0515055e2df900f0d964c845118b09121210640ab92f923f60ea417d89f0981f0bec50a4a2399ea4e5c0818dc706e128860d98dde927f0ec481c48ff87ea0bec840476783e21d9a1b0c31306c1132e1fb858b0b2a3a442658d1891c31abc0b6c51b02da36e23d9c58b161a242467381d70f7a081c55547ab879a01f4639479b98fa3b1c05c80ad1fb105d67fe81751ffa06ac03881e68ecf162c1fc8419087e152c50e84470f121cec8f991a88df7499c37e46d98b562842361c6bd1cae1ecc64546a59b3606846f292450b7e168c9b29241089f02542c085230bc2178c36193b6866b162c9a14239866a08e4510844f0d4a0f34295840d11ce24f451784170db20be462d92fe8db30fe42c485a91a2d1a9620683cd08660c847c1900920161b42227c86113aa16243e18a3f1c2224f4809841d082e29547a88a2e866b0cd447386a5089e219a352c33511ce106411c83cd081a14ac3528835044640a495c889905f239f496146bf8f7a41cc68b46a585fe0cd447385a908324a62295c1711d8e3cbc06280b30aea374410a90d103c9113e2c4841905fe16a49314335912a29ec11c82f5079a0cd470881711d8e37941bbcd9303dd0cd61fc88170f121cec5078f0312d90b86111879a8517162c9714285a55a2c2211cc23907f2162414288e11052235c80794291f3610645868d1b0f121e342788a4109f231943c2890511fe4b0c3e4890c850b08e42c4854b0516218451183b5201e0a1458685691e9e15ac2d48ce713aa06cc02b87bd1df21eac632893d0dfa4bec784840f0b46423c9bf865b0d32293c1bb8e9e85170fe42c48419051621ac8078b0d0b52339c3de8d1718ca3b7c29592fa851710642c482ff1f364bc498a87870f1a20343b3878519ce1a9458688e7201e0cd42de89e1150a0364745867505c10a162a584c30b120ed4190900f161a339c3de873b0f56319437e92fb0cb61a642f7828b050a10744eb8f7f1d2a24fc784840f1de2168c36c91a314a23a7c9bf8377897a144c0a7844f09d90a162d483f90b12345c8df83011e8e343435c86b70c8e4ef211cc909155629ec21f8ee7161a239c18c8c5705ea1bec67186cb149248e420b83a91e2616247cb85ef1dce1e241fc83cb181e305411c83770d121d7c14286be9dcf16a420b83f90b120ea49284dd78b3e2282352c5ef0b561c0471a92ad0cf219dc3524391a59e03b403e8ee71cce06845bc85070c8a0e4437846d780fa38cc12980e9034e32ba0a3c24308620efc36686d71bae3b8476e90e91f3a039c07581470c860044039827c9c670f3c71982750c86453a7fccff91c910d0603e81a903ca058c0b79366853b0c741fd8789053a1dc41a050778b3e4d3a14ec7870f121df4632829c9bfb01c40f18dfc9d6736942ec8cb89b83068c87a46f987fe1a8c2c786f90a263aca50fc4551a4212ec27490b1143d1be635186f89aeb4d4c6e042ab9aea0aaa834c3e50299419e00480050395412635392e4a083104c1f75037a3a62d52818c02f08cd407602c81c29b5b36d46d686b28c73001c31c501b862619c2749c3f907563a4a3eac1410fa9))) (q (q (ReplayFast.packedGroup 6 0x8ac7ce87031a890d961e1871085e703b41908a211d620e6400842338b3e11840c0823306ca1b242a0851905e5035e32880d687870f1c7db436b82da000c2a588230b122c342d4879a82db08a4357832f007617041e183cb06d605b21e1c3c3065e0c2c01d43c387861e920b6c71102da2ca23d2c32f007608a42e087a50e22238459447a58d5e1eda364c4610302425485f4229845229021e1c32f007610dc1e146ad891a30e21f6cb5b165e15245a941bb9b42428a06bc0ed086e035c0dd81b527060e665bc866e86cb0fb41f390c884530cbc01d85c104520c841da8eb10ce60d9438885bf1bca15ac1758e8a86cb0ed41908437080e3684851923b219234941cc821284530f2c197803b1d3e49942e082290c8a28a2114ce9f065e00ec3548d9b1bca03bc11482e326424c34634836704ca0cae0e4890884530cbc01d86a91bca03bc2df87a51cba366c21b8e7d045239d45948c691f920d9c1b2825707ce0bbc381832b1f3908a6197803b0b7e39746cd8e7d24ca379413f827d04520bac9f68f9f0b4a1b247488f0c8d531ab435486df0f953a7e197803b1d2b170476687109d2317047eb8a298a1a28a273ec3cb204e3e040108d24917b22f472b88ca8f031e0447b4e75845240fa706c4010b1607da6ffc4f11a422c72368cccb0da20bc2520c54b12111e6e2e487bd18ca1e6a411ca4127f2208a5c8c3ed06422e42656d2c31e9a25a262dc13709be04ba61acc350a922ed2514cb1d17e9288e1f68fe485c3145c2cf922509760b823e5cf9d1f3d1b461768cad1956189c6ff46bf86120a242068f1e8b4b01642d2466f851e1ff2328c517218117ee2ee85d90db900ee01d890883ab075459742498ca219ba01dc0b9149217ec1248157149202e435f870d06420f1c203854500764e547848f990b121ad467390ed1c1a1ef201dc70d064210ac2a583c7080e15142c48ce70f7a39dc01d891d06420f1c804842b080e3f1480586d11f3100ee4e289cf19ce1ef463289810076474235fc24902ae02e438683c59346075c4e74249817216a45248157078a1f2c477841904921afc4564a1d8c8a09fa124c8ef083222dc2c4810510520d440ce824915551f2e50e87cb0bf610642c48ce70f8e1e3c67e891d05f22b6250ec7cb0b121ccc67389190f7a101439d8c6503ee07e437b8fad0de91f2e627854a878b02e45248157078a17ec50e83c5127e23d22fdc5890e650f162c48dc719ce1f1c3c78cfd135102e605c8b0c875f3bdc78c40b98bf60ebc62d8a490f960f1405c85890b5a101c4b685c71452288c3de4a29884a16b42e38a0f0f7a1cec3dd8c5f080228a40fb40b99c3a05c476380ad01721fa49ed806703c91f2e0ab8a4918b60ebc73a896d084a16b474787cb041939d60798c7d1c22160c33885c106b2142c38f8f52875f17ec62d8e7500063afc38685890b5a171c3dd87bd075e2aac8f78908875f101c2158321075e392473b896e9ceb29242c4916d112938f691f850100fe346c09b8dbba56607b262dc157138130562d5884713023be448e49038a96240a5c4ccc917112b6620683f90f7a1f1c7ca8c5a8d7f05f41d186be840b081405a937f27b636ea3b4cb8f252d19862d685c70f8e1e3c82e8425125a198450845fb8bf62c32311cf8d188517ee5248157159a17ec00189c10ed22b644738589079a106431182f912da38f460a84cc9c7b10342d68e7d0b912b660ab8a490bf62b343b489c100060f3456c413f827e1df256cc00308323a4473a86238c4625b23b4c9c1000645ac748462387ee47ec92c8447029e13343c3807f18be48b40f545fb82ae292456689c11d2a3f4c7488e3d1d423a7c67e82f9079a01f42fd8ad90ed2188c3354ea192da21344844e9f8b5a48044b64e9582ae292456689c10b123a448b583f90b5a10649ad8351251a1f1c0c7878f162624247a79033155538f62c48e3c9d2316b420c80f31dbe3a3c92e820c9d1f4cbc44a4e3d9c7a39d617d8a0e9c7b35fc1fa8a0e91ff026c47f47198e3226ea6efc0c3058d23ce2a588f29b8f26a417d89809b270fd47f14d4d831e053c1d1936c9a3701fc98f4ca5864239c2514c14f1451328691f84cc982b01f4322876895b301f475046bf87f210342c486bf26b51dee0bc83cd1d1e173496d43ad82e24dac763419b88360fe42d68589258635fc0bf83510f761ef40ce819b18ca0eb497d86fd0ef61a6c14d929c8cbf16242d693190852144c93b8f471e3a3814331865f0d6e1ae406d93ba82bb3e1c58e41538b16106c2d687bb0f7a317c39d8c43041a31148d4815d02a61c52159c171078a101c215832124f20acc701413b807a04ec0fb4a8982ca07ba514c3c50416063c9b64a23862a316a4eac2070f7926960ce8742927f1624947415782ae2922480c9e11d7629ca472c317193d0c46188935302d6084c82681308d27453420886c70ea62f6c84993ef0d2607f41f78f9f1b6a38f234ac6950659235e77c89de91a7357c9d08b4882af055c53d48c7a3a231d4491475da6aa416c65745a5a6ee37a47cf422b84564632295cf431c82026c9e441578a561c340ab43779df225b2191c5a50645055e0ab875d06ed1b5672b8a8e86ef055c36a83770a5622549438f73161a230e2d48ef9141d14ae0ab8acc86ef230c4b683c518fa38440b88ec70a5615d41bb907a9187) (ReplayFast.packedGroup 6 0x6ec0b880a114920f3405c81ef050e05c4207927904ca380a0ddc58906d60a7c0dd8377865e02845248425017216a41a885c7031e06743e38f4f0f1e4174545436b8e1a0a7a1aed2770cc60c9214fd3f101420a7c2158321080e0cbc52481c7079a02e42d4916d0b8e1eec3de8e491c32081c41b429f865e028405c8a49050f109414341bb8142292421281bb053e3d3c179c18f06a10a7e0dd829f065e028452481c7079a02e42d485c70cc21ef43dd8321124e27e49c98206853f0c8419781c7079a028405c84071ce20dac215840706421eec3de8e49040e24ca0ddc32f0142292405c842506a206744f8413f8daa2572050c35d1382071c05087ab014216b409f81c702f21abc81a819986b23df458e413f838e02841e681790f76317c31181c701421abc0bc813f17264e9491d8ada827f071c050877b161a1eec62f82f28143071c05083cd027e01f48dd41538f761ef44068c651d76267c4db8e57137504fe14f835d02a6071c05081bb130204fc5868199258627120ccc7c70f1e066420b89a283334a7c423413f86ba071c050817102a606ec14f89810b120f340cc813f06b20ddc3c4878d18ca1e142e485ab0e310dde2678846853f0d740a98ecd13510a6e42589b8840b2c341028a910842460a102d05511524b0c54641538142071c0a981bb040a2c342c4841b050f0d440ce8aaa837705c42078321086206ec96c420582a610fc2e081c7014205c40cc871082a73b34566413f9c3a05c42078ef10b46081209dc3b30759028609f8399027e24b40508589059e0cbc0e381cd050e106c20285ad0b8e0f6c1a887bd0e76054c09d4287827e02840e38857193a27d209fc13f078906661e68fd30d96371433f867d1f3a19642ff86f0827f16242d685c70f7a31943dd8c5f01420cbc0e381cd0806474437b8199106a25cc64e869b12b6106c6bf83db02fe310c0cd829b007a04fa0ccc4030b5a171c3de873b18ca1bdc9338d7f2382053c8e7829f23a21a643dd81c703323274566419991060f34203923b1cee425c43c40a186ee24b41bb83c50b5a16242e387bd0f76071c1e68df109de028458681990642487c2188e4913f106662d685c70f76317c7c489f081bb17bc19240a189de0f146f883770b12071c1e682cf0a8a0f7c4fb84070b5a171c3de8c650e7631d472084051e8639dc2f780a1013a0c6c06e89f313da10a47a38d0d0d36369a06ec5ad0b8e1eec21083511e3a1df40cc80dd050d13be1e283771be213ba1bbc3c50b5a0dda277c70d13e9133e180834d211912e61a6844687bf1b4c95143c586ba27021e1d3bb0edd0e661ae898086eb430c38a8f2c86d73d34961892e86d30674345436580a242b21b1c5ad17a90d7621b81c71d2a0f343548de501de03c40b283670f5a0d7413686f10e06095c13282ee86bb3a546f281c7079a03bc0788a88859b0d741664347a42609fa118c0830c8a07b47ea8fd6838f2424057c231065e00ec642832f007608c42a58e9f038e313c05741c788723fcc20681c70c8102be197803b04620c14057823101e60714473832f0076410c2068cbb013645fc2c48ce70f7a1cec1a391a91dce245a1a3cca71231071e20682890612030c04c86bf0592437c0e38010864b171c3dd8c5f085234347a38f2d2186191c30b86b70a8e1dfc702808909710ade48f88491dda260a118c0af065e08c42a582b7161e241445b88f511923584654819b0ffe22b44868c5f1e120bce7c48aaa856f08c42a580af065e00ec20383c7120a22dc46485ad1d92208c68e4231921208c4277816906ca3bc4207832f007616248f78aab08620c841da8da1214634e41b1828f0022093c3588d00846302bc197803b064a08c42c488b7119222b447a84030836182462f8c43031e0adc4898f4f11d624442d686cb180e48041ba8f1a856f106c30483df068e23aa118c325065e00ec11882b70b120bcc4bb895b0836494a179c589109a2b5c51e91ef15b62e4c54742b7865e00ec0578325046217044d489c91dce268c121856b0e2108c6192832f00760d94118895b05e60ada118c5890b5a151442682310f0634c21b2c0af13810d1e218832125250c9648480af0e1a101c19283470b120d944bd8b1b1e9a47bc3de820715750d962c48a3d16190d1e48e89c91e9a27541e24325815e1c341a385ad06ca25ec2c48231064a2c621b2c0af0e1a0d1c214858923de0d4462a8aaa868f162448e89cf0b5608c44e283258b3e228469842f38da6234215bc5ad109a106c55584cf126108a600189030ece22aa04cc28f01ce12f40588098838f03ac19241818b520ada0b6c5c11451035e69b915a815f0cbc01d822901ae05b41828003086e10341448fb1030203b40e38e5305da181431480bb015e0bcc6728fa085e70a2421b82ed0d5e36741228fc88303000c642840d05121abc21b82f301de03c41b28347058606047b383688303351c0c0930d0056085c2bd924e86cb03c407783651ece468a1b2c40d051246cc78f836485e70f2c0018c850d5e0bca1b2c40d051210dc17980ef01e245e2179c4370426288c6ce406980d2091402e40d781ae2902119d0d70f79035e197803b06d60c341e580d6845716ac3b540d7865e00ec114836b01ae03b435784370b8208cc1798365070a2e447d384370d5e03b4119822b11c20042115ce811f86)) (q (ReplayFast.packedGroup 6 0x55c9998f0f037a2abc526856b15f506f60a9811702ae4ccc5278aa705f60fcc1d284ef18fe2bfa0afc08b1e1e057c5068153022e055c4f58a111946395a0afc08b02a6045c0ab8f0f02be06f414cc29b155106f608b8f0f1489057e0a9811702ae4ccc289815f05f60a0c14d8a9d1c1231fa0afc153022e4ccc5258a3b16c228aa0a9c3c10681045e91092cf01da15d42be81a703421fa46f58f250021022e0458153022e1c34564411782be022c05081170532379208bc15f02a6045c5868a0b037a25a42c58c4b148506f6419885f20ba1e343c28f4c82bf022c0af8b0d022e054c44888c312e5054e0a9808b1bca02840de829983563dcc21d86cb2642209c2098d8705ce36b49728abc837b022c0a9815f9ee63794050841308764f046e286cb05ce2af46c341538116045c0a9815f161a16a496187bd0e76437438681bc82bf022c386895702a7054c58685a925861ef439d815f21ba0a6215bc0a113c1057e58692c30f7a319415b8b0d25861f1c3c7815f22ea022c9e0895082bf2c3496187c70f1e054c04580a112464a7c20b93c11281054e08b889325861ef4632873b0142054c86e886a82a73ab4417408b9612045c0a9808b2206057c05088670b560a6605088d6837b02844328ef913b5057e0af8f73159d057e05082bf0e761ef49618b0c8117054c2c2811707ee06f40ab90dd02be1ce439e873b101a1dcc3c487bd22ea4b0c58681ab06ee16ac20e923d1c6a47ec97a83a30d6a185c6c385110ae6192c1e28433073a0c6c3be808b05aa19ec3ee87e10e2e1e7c14c86c10d120d121e2c3f710ea0cd440b89d086ef055c86e873b0f12057c1fb8377102e292a1bbc43f0cba41648fd41bd82a6045c1bb81a9037a110c86e8739101a0f1471a444381420f7c19a89de837b028415f873b0f7a4b0c0de8b0c86ef0ddc881841d0b0a02841ef901313bd0dde05082bf0e761e243e6836b814229f215fd0dd10da3d744f1415382a6055c2c283610e35054e914896b0b0a48a411585c70f7a31943dd880d02a63c0407781a9270e31da0a9c0a11d5a252c72b8940822f045c3868153022e2b2493281571fd6290c5588a311429054e08b926502ae440c08b92650a82045c0a985851bca03946cd8dd100e2068421d85bf17b649940ab924516f20daa0a9c117248a25ac08b8de51b3606840c7843b1fd6499405092c30f761ec464586b51f3e0b9c6da832d2081045e1cc82bf02a6045c2218f73160e045c15f8b0b06ee2bd4553858b08461af472b8d0b243220421bbc11702a60afc2218377057d110e2218ac902ae2c2c26783a5154d133e77e83e903563bfc2c5923d029e3b3c0df81e68887055c56484cf162e2abc50984431499133e5858aa70843395c6289174857f045c4b44153822e0284914807d259e03b494d822b031e069c0d082bf0b16054c1878a77026e04bc278809b0b92330c9e64153845602840a98a77099e2abc57d8a1315a22adc21044cf9592162c05084cf083a16342e484f10262026c71b9339208d16363dd87bd101a1cec72b91a913da02a454f44cf942e2acc57f841708430e947b641538b1608ac5bc8131025e13c417c85c90f761f1c406878f02a60fdc8e284211501054e56a8153151910868ba932315650afe4a3897512a625c418e86bd1aa60e1c1d2823712b20c3c7194117822e055c14fd10312d906fe0388dce822f1614914807d01da08ac4b68117053e0afc18784cf026e43742788ef2822f25b496781a1034e48a4115929b01da01f42c280a11f46045c0df858d0842437439d878922ea2aa22c6d2c30b1a1ef420e8417179906fe2c281bf0b1a2c0c5388aa102be4b022c6c3f70b0a4b0c68b87bd05f21cec8d5812e8a833fac2a0870d12ad15060ab8541125a254449d856b874a31fa2a0c157127224ac14d894e8a33203472b8aa689df0e9463844cf9ee610860508a78857f144c15f8f73045602840ab807d259e03b494d830f031e04dc27884210d86295a210c0a113c6347453a4117822e2b3c26786fb0142108456189f523962a2c39f8a32899f48a4565442182ae48a453041178142297c0af85130b52108456189f5022e1632210c5c30f7a2b0c4fa873b0b19101e918878887bf028443343c58d6a0eb61e08ee086ef0ddc5844399835223c21bbc29f02ae3dcc9858b0c86d7338c75688090f0a170c278831702710ade7568156853f01f496780ed061e069c0d08b79025d0a6e17d9146850f16a456542058daa2c320ddcc0f127905c696780ed1f81054e72b8aca827b412c72b413b833a1b0a050c58902760cbc0508a49037605c405c85a902ae171c3e3878f20ba269a09dc1bb02e20cbc05080b90b5215140ab8a49038e081438685c7027a384409d8152827b247409e89ce840b1c340b8832f014202e42d48157038e171c3de8c65040a384414d4205865e028405c85a90b8e1ef439d817102ae305415b41bb82e20cbc0508157130105c60e381bb201a05c414f828706ed05c614f8287065e071c0dd8171081e02845248425017216a42a2916d06a2171c0ce87bd0f8e31943c7905d06d63d2c769813b04090dae437938f25d90a7e14f832f0142292421280b906a2063c0ce8f4f13d50a7e143832f038e06ec0b880a1149210941e680b90b5245b41a885c7031e1eec9b688590ed22142143c32f038e) (ReplayFast.packedGroup 6 0x1bfc4088c650f4e1bda14dcf731619028e076833d03722c34045819f26f6028c36c829b1265028e076833d03722c34045819f26f60afc4b780a305b62be219ec08b03722c342cf85bd0356145c2af87d91e6212ec2a74337863a0e946a9431b82e64d5a17ac1730b42361429d86ab1f510afe07688968537162c05088591412278c83a85c8842742fc6b888b083f731241a441b9811617040dc8f750e2106e60dc80ed06b2170428585a901424fc42c483d30ce225b42e48be117f21ef419d90ba8373022c9b293f112da16a40fd83b90352162c04580ed0b8206e40f481ed0426053c0ab91db0e761ef42e48083163909263158dbe84632c8479f8cd0843311542cf8f7d270214e20fdc0ed011602842e093f107a606e414d82190ae207ec22a82118106191413d8cc9095d07ee10c80ed27e210bc14d8fdf02ae170404583d3037225b42c5859f0142143458e82bf03f632bc0f48d6d236107ee1e981b90ae214345e186ab07fa3744108809b03f60cdc61442118b3e092427382110a5d08664b6829b02ae03b49f8842f01160f4c2c58219042e07a42bd814f23e2115458e82bf23b5086614d815701da4fc42178fdf0b82022c1e981b912da167c6e8821908aa14e42bd8fed0462448216acd09158108661fe858b0b3e02842e0850d163a455c5e182bf043208440468f41067a2ff210cc2190af636e48f8814f08be07ec04d8248857f162c2d48ef28537170404580ed27e20f4c0dc842f12da162c2d480a1042606846e88fdb0cde086404d857b053615c4374834701062c742e285c88537022c4b6858b0b5203b46dc91f1029e115458e830b193e0fc477981fa8493448412487fc84274d8c0b381e88373001c002817708c23c548b3850d003e1e720b8c3d503d1054e0bb84610a7d03b60768d9b1bca03946e88071087616fc5ed808b07aa459a076c0ed07322aaa090c4f1026d03b60458117161a03b40ab8b131cae20446328423063a36640ab83ff02a61d7c51f8283140103b607682f506da022c08b85c102422b3a08bceff01d2039466981ab2676057a076c117063a395c40987770d7a108c04585a9086e4b3c076807d031e069c1c08387074608dc8b3828f061a0bb208bce5710221cec0a980a102ae045c4ef89451e3229ca090d2cf034e01f40768437061e0f4c64f86d1026e04bc1f383911bde04820a9c08b02a62c340af85010371054e0a9808b1eb62aaa0a9c08b266602840b88f5b162625b472b881118ca31d434c815304260a661e9807d062e378c719421387a61bc431f83170dad06e677e8eff07d206e20afc51715d9054e045815302ae4ccc0af8aab0426162c14c895d027e15bc4934299883e0c741f983a5181e13bc4008faf1265084e566841f0b520fcca10415f8116054c515808b02a64ccc0af858b127907961f984ee82bf022c0a981571466057c21089d682bf0e948ea83fb0b5249420a9d221259e02642bd81a7034241da045c08b02a64914109815f03ca3fac58685a90e1a0d6414c8d1d14290a664468a03153e2b14180925484270a6404581531fd6079408b81571b3606846f28dcf02de10ec2df8bdb0fd2481c1098ac915560e9463f8a148533022c0a9815f03ca2bd2109c08b022e290c0f2c1e50116054c0af8feb248a1c341098b0d053216a42c2829b0ff60fe417f836f1a2d0a6e2d48a3b2632274a14cc15304261c347f581e502ae21fc42e8855053621d2109c1530e1a07940ab8feb248a084c5228acb05322832109c08b02a6366c0d08de51b9e05bc0f2815702be16a46609357099907960458153248a499458685a90b0a057c1ac85c30f7a319466081530116057c050890082bf4ccc0de86a482a72c240af8153257e055a0a9c1e502be054c9148b0d0b0a084c95f808b24522c342d580a110fa170c3dd87bd0f8e2034632878f1cae32dc0508d8105aa38d435a82be85ab297475d89da857f16ac050841d25ea494468b929f0cea0e8c17c8edd13b1084e28983df1d5a47743ff814f101a395c43a83c1227507960a9808b0b4606f40f28eff1dfa449c1f1820326fe01241ea8f0a83cb022c0a98b0d0a2606f40ab82ab037a44fc2d18727040202d41f18dd104262d2402483d503c906f689f81bd03421bcc6e841bd886e4d8c10b81630d8e15ec834415f82a6057c15f81bd1ee648a4563888513f23b4451c41bd82be054c0de8b0c857f054c05087c105aa2c3477e92291e0e10540ab82bf237e101c22342bf887e0afa16ac15f02a606f215fc86320b2451c43d41bd8b52067c660836a82bf054c04585a302be3bfc77e9229224e0f8c101937f07aa450a0afc5a3161a144c0af81bd02ae2b3c67b82ab829e47720ded3b9159d057e5868513045644fc2d18585014210fc3e081bd0ea6057c2be81571496106415f905910b21cbc1418ead0d4633048ee8337100e0aac27887650cb623fc27542bf81421f048df8d16837b16140de8ead1016465455641bd81421f0443689e314b60c048cc415f8ea606a464d415381163c3c0af8a0b160e022c0af8153022e055c99983fb161606f428c87fe837b16249b4415f81163c3c586815f0116054c0de82bf1516102c47242bf8b0a2c4c35e90ec837b022c0a981171456057c04581171466102c21786c714961b0c0c79325195e05bc6e7415f8116057c5058153022e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8644fd86a3264e47344f342198b0e16b427985c90f76317c62181b1831e06ea0cdc0a100ce277a0ccc0e302ea019c16d80a113ba16240cc807f015a280c35193270ec627a20ccc0a105b6019c4ee81350b5a05d425a92bd1405038e1fc8175026a16b403380e30336066450c419b80fe05cc91f81e7074608620ccc3f9026a16b40338199056e0d04071807f0b0e106c0d883c105e607b2071c17500ce04d40cc82b70b0e16b407189fd09e6172466087c714261e3c277917513dd038e0ba8067026a066415b858707f2106c2d6819b02e6038a0cdc0a10b5a161c0cd84f30b9210b43de41b1878a27b20cdc3c513f5066605083f9026a16b403382db02ea27745028341078a27a42778a02815b05cc73d85411b5e117405693da826b0d24033c13500ce066c1c2413580ce0e140cc808b0496363c82e9175026a06c436983ad0f8620ea09ac7c3107d019e1c281750a5e106c2d68ebb0cca4b2c1f48d1d0ffe3c4c17c84f118be0e8c621820d031e03640f6813500ce4caa2a0c1730a2e112c6d781e903ce0f9405680671bf914be0dd80a1011606641c28175132a06940d881af0fd23aec466880b0f1e45d466789868a5314a475d44b582e6145c17a8dae870b05d40cc84b51ff61a641c280a101160b6c4da841b14e6162483f9327060214bca008872896b0b6c57e80a105b6022c4da838514e63ab4085888e870b066416d817507ea0b6c2c48199070a2bf43519327155606c447843f582e639ec6d7802b015a3a249ed933a87d3106c25a419b8b5a0b6c05092cb1a3a0be427888890c8a0fa20ccc199052a106c0ba819b02e612d20cccb0d052a05d40cd817305b60fd4447830103310fd614a85ad02ea066c1fa82db014213bc551834114e5066e2968b0d161207340cd452f8602214a296c08b137e022c05084b68a330f1442244b7938a0f144cb44b59d7619943ff8f1318be0e8c31140e386a249440c78e12807b106c96185130f7615cc94683db1a1a14b41a884b5096e00f430b80e28a174b0c57e44ef87823aba272c5a926b5133e325867b0eda1f9216dcacd05b6283a221c789085b31944ef8ead1415101e58586a314f90b6e14a82db060224fa0ccc41b24ae4bc434c819883370f140cd43e987aa020c7f342db85b622521e2d23325850e7621c86cd1fa10cd626e853a85b705d47aa82db0b12022c42d80a115921c6c52f42db82ea36a41f383f11da6058c89f80c11eaa168c04582db0b5a106c2c4833501b210b4106917118be13c43c3844705f2346c09c80671d3a03f219ac7fd073a004427880671a320be409742db811605d47aa85891da6058c89f80c1078a0b6c05089bd132a1a8c19a907e878b10b4733439d8ffa24d4098439181421bd44e286a3132d0e1e56a910314c90afe2148425147105d60ba8acc83d7161c69441bb80fa452a0bac1bb03d6036405082950b5a106c106874518be1e1c15f841b07ee05d422342bfa7a2277a0d1c1a31d0505d62c58174837707ac06c80a103760afc2d6841b041a317c3c3894907e6111c498822d860220d20ddc2bf0b5a07ac06c841b041a1d2440a8c5f0f0e02844a483f322ea111c0dd8387045a2aaa1c3c41b088e06ec17c895112f63b2c33a8b6a83d72b340f5896d052a37c444a4385814229ba1c0c4f314cd08660c7868a83d7086456641ad878206b40f5437791421e221b5c6cd011d0da62838132868f022c4da4219852a16242d685c706d20d1c10c436981420cf44a44349811625fa1a3c3f70b16106c2d6817d06a2171c1d1818f0f7a1cec0fb814f26d90d061d28368867b0fdc2c587bb0f7a1f1c62f873b0f1e310c0fb8d4d1e350cd620c898a85b7371c4c642bf8116246a14ac08b1381092e04580a11329086620d85ad07e635fc1a89251031e0e940dd8e23155503c686e8ac881db028453d40d39ade062a047c3c122c210c46e080108117028c38680a3087616fc076808b01e24c1c076808f06b2023c07680d301e2028c2e0850b0ce20c6462b8c1f16ee1e9c6f280d912da33a43e28a0681e3028c04580f102e6479c771802b052903c604780ed06b21704285821901e2022c0778cd30146092c8f38025052b14fc147c6df21c23e7a125c0f1011603bc669808f014603b40f7906321d619c40698b331ea508666f280a2811f028c386808b01da028c2df843b04324e2404742199dc606f47f6408f814603b4045808f043213c458e8455275a34ec3708f291f0d0866047808b01da028c10c8f9f09e210ec58e8eb31fbe3e9210ccf9f0876438410c8b1c83534054668408f8352028c04780a1082603b46cd843b07263fa20d4c0a3011e4ddc050841301da028c21d85bf011617046cd859f034e06841c9829b1b420fbc2bf828f19a63744230853f0dc242c489084e5003e4542047c0ed01462c3404580a10b820b6c7cf841308763acc18c8c571b6a023c0d48385057e449c715832d1ada0f041cf9121049612ec82441a983524362047c3ef052a023c89042db81463e7c04590e102a6479a15fd42b0a1a30646108549175d0a6e2cf8581097a41da0dcc45f1f39028e0dc829b011606e458685bd03561f649bd833d01460afc16d84f727d61c1c19a8a0085b7162435a86d31cde342c2118a8a857f0cf404581b901da2c342c480a11ef216f40d587d90d6a028c2d58efd082a) (ReplayFast.packedGroup 6 0x45c4e0808b01da37946cd924508763fac19780e501d206846e88ea300e204e4070817d00662b24881817682fb0a1c2788d9b1ba216942e0850702fa3304564417d99a6459c22e8cf90dda14fa070c071027213c404580ed065e05dc2c580e1006605f420c82d70b9216a48818b0682fb162c0be87bd05ae1cec20b90dd145903862e080e10a0d05f62e485a9148903860bb808b01da0ff468280e1040a0cb208bc9c1011606fc061817703e203b41978d1b022e05f456641bf811606fc19780ed138106fe4e081bf159a0e6403f8177011603b41fe91d5040a0cb42d58b12840b05dc3de87c70e761e3c6228445029e0e8c91f41bf82ee07c40458117099a08ac0be839902ee162c0df87bb0b8506fe4068205159d05f604580ed02ee0e640be411795da3bfc08b851f037d05f68ea822b0c9205f211cd1cb1472107c548411795da3bf477f85bd022e08e42bb857f0a3e0f8c1f580e901a63a8c8a0432d82ee162c04585c909e204dc09c80e5013602ec6e8917d208d0c9616b85c883530cc40d442fd813613c409c42d787fa1ef487d87c6847306ac0f341fd85ae45c20d4c42725dd05de04585c102ee0c544b6807d1d7e02fc7a281390a0e0c5403e80bf025e3afc14183d31c2a07b4693805104a643ca0bbc08b12da01f411c80bf1eae3d1420881fd19b2053c0bb89a915a628dc53183c5035105de4b6808b017e39442c18cd91e8a3d5c03e817714f6106c5248b09056a1a8c2788d5720fd05de4b6808b1ca2160c66c8f57047201f44cb84b7138a2724351932702ed0ad62c4841b0b5a0fcc8b992030b920b4c3de87c70ebe31943c7902d06663c6a118c4f10f9106a62128ad702ee3ab440287730ffe0ffc351831d068a1df410e828106262f420bbc7631555054e2dd8517224a06940d7829a806705dc2308153006606a411882b4827b1af409e42f3800623ca175c58f11f50486005812085b70efc1ce42bf9eaa0fd2034c0eb00d1051e1868146856f0f4c91f42a988161eca14fc5dd19690a6620d82be852b102c3ca42838812381a033c29700cd02be0e680ae80770cbc01d40b9865e02e20a5c14b0d29024e2618092843307342a5421188324a32104c2eb0f2107de26c932c83370bec1544121801e37aa088c5031d3503b675581568117283c033c19b052a0844076808b0b5a019c08880ad1de904460338894815b13c4624835880cf0a54108806707a603b4045807f247e07b410c8167085202b46548b04815b140422a8a1f095a01645bc408b95d20a54056808b01da019c2d68ca90caa10042c5888f02222c341ae82fc8223167c2c588a10f7a221c2e440ad80ce03b47ba89630b12019c045829501da3dd441a84f9015a1c344bd408b80ce0a542d680ed0116028418b807d02220fc40dd8591031e053c108858b03ee1ce439d8c5f0f7a08242e480d90241084607680671eea25b20cdc70d00cd01e603c8c6b002104460ba8317079e01f470c8e330376164402b817702ce072c129845b0bb249ba076ca0f16120a542d6806701da0a6408880a107a61c340cd931904222c349ec829f15ed084620183c50cbe2a120cdc0670e1a0f4c2d683df1d5a1ffc406889d1ec61ad40cd889327b20a7c041864524f64d5c3b186f11bf63504108419b8b0a144c9538cc1029e066c141429fa27e1e5c05a8eda81db0a7c0764299822205b2141cdf3111d092e1968fbc846736ec0f742198b5a07bc0f6814f031e368c7064199837616440c7814f23d10446033870d022104d62d682330b8d044603381350332044405083d309920c5c03e8e330b220a6422d920f04fd04d608880670142170409a83d3062e01f40dd8591034a062c013802d027239ac13f413580ce04442c48135062e01f40dd818f034a06bc5bc812f01b2464a09ac13507f604442c4806701160c5c03e81bb034a06bc5bc8bd5027213c42e187bd18ca0e4209ac0a1026a04ee33890bb180104d6088806707a60284261831700fa38cc0dd85911c7a06940d7818b16f200bc0168ce116de2fa45e28bd724461d42088c0670e1a14b42d6813b026a04442c3806703323aec68e87ff101a092c58a8b191cae0862125cebb0ffe0fec0cd85131636294c21482830efa0c742648ab484331324555413b80ce1c34050808b132e04d4033813b14fd0666205817587a63b2209dc0a115062a1409d84c914b104d60508111011605d40cc813512e604d42d685871a3a066c289897683373aec3ff8df70a51066648e8ebd138905d64cb8949026b16b42c383ae8223019c0888ebf026a2c04050806702ea3afc57e80670e1a16b40338ebf03320ee49538cc1029e32820ccc0671d7e2aac09d8af882eb3afc539413580ce044475f83468223019c08881350e1a0fec2d6858912da440c2e387bd18ca1bd437b8b19162a1a84192413580ce1c3408885ad0b12028420185c70f7a319446386f715062a14192869f14fd044604580a1132e24744e4930b1389038e0a081ca80cf019c56640ad8b5a1c7c088406780ce04d405683f905b6280415b841b0b5a038c3dd87c718be1e3c621820d22ea3c6c223818f01b227c41d182f921de315a071c5870b9213dc42b40ad82ea019c05080e30332066c10c807f015a1d8c12589ed088645d2125c5870d464c9c5554219833606642c380e302ea04d403382db096a)) (q (ReplayFast.packedGroup 6 0x2ac52480c1018e03240798a49018210642c48351031e3d3c44d40c9818202ac524810510cd031e2d680a1011622ec6c9881c818302ac38680c1006600ec52f40c18e1a02ac0ab8589134e29248b68332815702ac0638219028e162c98085210e82202c19683ab109a43fc89683dd05f2435410e856d1c82196c15180c90132377c4c08a1901822852064c147018e15b4196858b21fe106498080c906de0b7452240c9865a051c063858b21fe1064426898a8183031c1d582190a2e0b22055c0c7065a0eac0858d9b031e02ac2c588ce8157030438680c7039a042c6f28d9b0876086419780ab161a239c9908f07036a104c1738abd07de1a3c0c0859f1e4102ae06085c1018e042c6f281b901de08646cd818f065a0eac2d48283051e3b9c9ad8aab0f7e1f1c36680ab2136380439b878f0cfe07640ed8449019220d40a78063045a3df449440c988c2032433581fc85070eac65687bf0e6e07640acc15912e506e606080c7021616fc21d832d04323f7c7f682190b8206048908dff0cb6172c3de8c650df906062b6897282170cb4063810b0b162134980912d11ce0d74423410b818e0cb4060818111ce24742d68349021506065bf891c818f242438680190116239c2d480c70b820cb41f981470b1606e49e0818107ae4aac14780ad0b921ef416b873b18ca105c8ed93cd0dee2a8c0a7809b05050ac620b82d68303022c47383c50b1616a444c8879082e06020dcc1470b16022c386801907e6239c2d480c10b8206e495580ad0b921ef4828873b18ca0bfc8ed93cd06121bd437b814f01361a64141c65b190106e604588e7078a162c2d4889910c210640c0c325015b02b458e4147818225b2099d3e51085031e07680c711ce0ac2063c32d1382030409980c7018220c2099cdf112d9031e6838f4c8183031c04381b90ada03049ae8b0881830cb40dc83ab018e021c0608345030204cc9e1817e8267031c04380c1068a060419681b916fe3b9c09989a3028e2632060c1b90ada0cb414189bd037215b419680c7010e168c0608b070d960eac2c483f30b5a106c78d868b1fea1e340c7865b0f0a3bbc9df85c885070cbc5bf84b6837303b4063c33f050616fc19683f3066208641d5856d16120d6410c85890e1a17046738ee70f7a1f1c5558c650f1e1b3405586f50dee112434c865b18ae38040dc80c686630a0c198890886b32c3428b8cf5097a0b2219fc8e705060cc419689090b1216a41f982190756339c7e280cb02fe1ef43e3814f07ba1dc4632878f067e1bdc224821d0cb60be416342b599b2022a141c283056a0d644e0435d860226021acc08b065a16b4484834987e60eac5bf868b27362c3215ac283065a0fcc19780f30822313c7b38b0d043216a41ac85890b921ef43e38c650f1e1bd434c82b5108e22dc40b8205131a02cc6c2898f06d6052a15ac3590b1217243e3878f22ea0ad48b980d9155623545244283869203cc196810b1bda0a0a085c35d02163ab4584435d811622644c4882886932c341a3c3c516110d1636585bb0a2e33d42ae84bb097a040c9138cd50c4e462c923433d87ce1ff2063c28f03fa031c19e816b16510cf69258f7d0afe14348d043338e1a21fa198c43b0b7e0cbc045906b0d250cb63868acc862b313c0454311878a2202184c93d204228fa17ec8990602285217ac00301e6022a170c08b117e3be445242dd8db6290a164c5bb19ea0b848fc8cd1029e1a6492442b792ce20d449e81eb12390ac60458908850f3afc0434283811622d2115cff123cd089e77690dd142d083639d93cc840b16848af41fda3f244820fac04b038506fe5e29379173905f6186889e82ef311c23d817580aa04ba0a9c2f51dc504ce1d5841902fd045e04c8da901823a049ac40ed80662422074ce3b0a7103966d483e31da6030418840c398be20347fc820d05ba3b2a055c5bf1d15021e520803380fa05dc019808b00320c5420483d3089a0fac04380c3059210542c58c5b0272036459340878116006418a840907a6113420a8c9f0e1a05dc2c583630066021c03f82b703da053c0c7820b0e8a317c39d87bb03ea0bf42e4408780660064045831508120f4c22684150b8205d414181770b16141c26681fd149100ce0458019062a102464f89c080332b3401985ad02ee162c04593f1010e030c00c80e509e20ac4184841b0b5a083406c813280334fc401980870986106c0bb83f70b5a162c03380ff003205dc019808b01d202ac2a280b9040903a6019817727e2021c04581530157106c5868f4d05ae2b6453d40878116021c18480ab09e21334074807f0c8a3dbc8798117048a12c424086cb1b8a438437840ab8116021c18485ad02ee162c2e091730b9203643dd87bd0f8e317c39d878f188646a46228d2f031e026c0a783a3266e0da2043c177010e0be420d85ad09962bda043c17701160394043817d083602ac07680b915b23d32055d10315c613cc57a408781ca13c407484cd00fe191487984b11996447c664401985f247ec22387870f12317c39d8c43041a46a40438019037e02aa102cb09220629ea0dfc7130e4905f603f80e509e2022c0748117844e287465e822508d503b61c08a6e81d3106c0bb83f70b5a162c1d1916f1dd6411a072c5ad02ee162c19e85c8806700cc189808a81c310347384033811600cc75589c08067) (ReplayFast.packedGroup 6 0xf406480190a42089c41540ada616243a055c219007a01844738228814700ec939808a80db00f400c895526162aca01ec06d007a02bc53d409d8ada2c2a036c03b007a086404e8117013a01b401e80c7283a1e343c2878918ca16ac1d5841d04321624789902d0b92196c34c84f102b9027601e809d0b5601b4a0e878d0f0a0a12049d03301250276079803c812702bc00c897910f5021e2d585c70f76203462f81cd01263cb48618ecb1ec6036c0c886170c8e1452036cacd24f600ea026c43102f900f6484803d009a021c18a806d0076022c8358061013a162420e93e51a161af4555409d814601b420e803b011641ac2c48289082234e44c984f70139028e03680610076022c835858908422aac20e803b01fe04cc04ed12b1a1d01b601d808b20d601b44d440878032013401d808b20d6270a026c315007a1624030804d20aa2aac026803b222e022a026c04d0b8200641a1404d811600ec00c8087009a2b3a043c061011600ec9408019158e2a4427b89a480db4a04045404d860e49e201ec0ed104a00ec045806120d64a040268087013a107401e883d189e32142c4883f0d7a04cc685403d810e00ec045806120d64a04026809d083a415401e858900da2aaa01ec061010e415401d808b20d64a04026809d0b5216240518c4f190a21cc43b83f90079028e2c491c718ca16a443483f90dee1bd401e80dc813b21944208c8520aa21ba043c03b01164a04026806120d600644368849189e32142c4887b033a067c3a1404d8076022c8358061009a02ac20e809d0b1201b42108aaa80db022c208820501663d9c0b980870b4200ec0d1808f06a61ad40d68d0b00da222204ec0610a320184210808b00760f1488b8876809b02ac01d808b20d60184188804d1081019e1d282ea80c3022c01988e68077292406380a301fe02742d5803b02ae018403392ad161216242e480ad12d9019e3de873b0a4225b2030c01901f600ec05c842f014603fc04e8219039a031c0ab832f0b460a54205806726e633dc10187b50af602d43ae816d039a024c10c848308aa300c59e8be923e219e403087930dd22ffa05cc03b02ae031c2d5809d26b61f1c3c7941d1599028e04e80c70b5600ec0ab80a312da162c08240a38146027410c8ebf1129028e04e80c70076055c051896d084e162c87f8acc8147027410c81cd018e00ec0ab8895189e2b3450785890ada0bec5348b0909e2039204ec90901160274943803a813b028c0a38909018e03fc01d81570116239c04e83f305fe02e43c4878d18ca1e1475c92d12586162406f904512d22594118895e813b03fc04588e712ae4c0c9858ac31592167c04e84f103f5051e0518179121200ec0ab80c70066477c2d58831028e3d620bcc8ef006621fa0a3c3f3084e1eec3de87c70e761e3c8ed844703521112051c0a3121200ec0a38b0d02ae3dd41a340a3818e028c01d815702f20c5447783f305fe02e43c48c651d5a241c2c486f50dee411434c865b09e213e47c388f882f3028c48480ff05ea2c34063803b02ae0ad40bc87c70f1e02e495f8ac882f33ae428540a381da028a072cd7501c9028e01d815701460f1444882b51049051e7b982a88147239c00c80a31049042e2c4801924da20dc082cef70a4103ce2b680191615019e21785a308161e5c67b87b511a500ee4e08a4900ce0414019803b01e504160338033007629ec03380c707fe25b42c4828704222b32079c90914f6162c1fe8155026903be01980191215038600c88491172266410c85210ada4c0439d89c713961ef496b92d11365037e21385a905fe0a2a026d055082208140b9886f0782068c39a81ad009a139498987ba819300642c5858512e9019e03389c0813b10142c484270b5617246878d0b0f7a19e433b86b70e7631943a681f918ea144404e86a1078502e61f9881680cf019c05081c7081a292405c80c91fee07ac3a28c5f0e7631943dd92c325a2037c82a80e101de39c43d78321256903be0e381eb1fee317c3dd92c30e8a1cec63292d101be4154050840d156204141038ad3056625ca070c0a1081a2a8c6528afc81bf071c0508019160a2c6457981791f0a1154859852b12f503260338a490172071c0508019113a415443c83210192038444c40c98032227482a88790642071c1d992c30f761f1c5c78e490f1e10ac67e888280cf29242c488951fee1d1463280670e3e13c40648a7b163a0ffc3e440c99fee317c3dd85ad0509031e00c8b12818700644b74087a612022a033c08714920bd410c80191fee07ac06f87450e92319440a8589161a2c1453989051cca3b2c1ff80670d6e1ae433b86f50dee1a849de408790c2223c04382f51126109406083d30b5a02ac82a886b10f20ffc1e2842b11323dd415b80c31c5d030600c93f08157006444e4087843220a200cc087015602840e380c1010e02ac0e380a10e1a00640798289081a10e47f985c1044613148368305191e3f2c8148d43218e135c176870504120c8c64140c1879a1aa411540ab815629ea043c0ab018e00cc01d8157132a031c019803b010e02ac52480c1083216b4064884d129216241fc873312422a0c55586cb068a10d453f92ad02fe24fc1ed83510f0a0e8c169818f17f60f82064c03311bd031e0558157018e02bc4ca80c7015e0322063c0ab02ae270452480c1020a))) (q (q (ReplayFast.packedGroup 6 0x203c72193ab0dca09ec78b8a6d112e087417c89ff055a2b82053c3c10862090c827808322620e6c6b882d481430f0403680a1009b3ffc02640a18066022c734870b0b3a01b45ba90c51a86391c17c83ff13862b6c20d84470f1231943ed4087878210c412180830c8a0bdc6f48e2c80db00cc76b8a7b00da00cc7348f77010e02ac38580a118ae029c0b98a3514a2079451640a3944e395c51c4087806601b47bb8e690a8a021c05180ad015e315c05381731616079455340af815a028c03680331eee39a462b9147155502b603680331eee02ac053817315a502ae019806d0a260aac053c59d0b721f3c9e38200814701b401980a19bb63a3466d80b3012600340d393c48127313c28440879b36068421d8de50b3a16e47f68fab1dc6113a036c06d007610fc049808719b220e418c898d02e61f3c04d8cd9108e3e6c5cb878903362602049c06d131600ec049806d1f3602763c48c651d5a2712049c06d108d021e00189cc80db01b401d843f19b2315c18c8bd6807b05cc3e783c1007901b61ff803b112a01b4043841b0b620d0404984470f1231947568a42812710fc62b8aab011731bc74640878b623f8a036c003148e00ec44a85b107fe3f8a030c72f138d0136636937e807b068c9c281e8807700cc3878acc8067000c58840198da63f42001c0030142071c01d87290181000e53d8003003200cc2d5808680670064019804d000600f401d80ed0126075c030928b1239018601e896a8033000c01d8019013a162c03085210e761ef42e385a724420d8a030c0ed000500ce026800300c2162407f806d011603fc03684290b5a00cc01e803b114616242e38d0d1e3a0ffc3dd90050cea03641bc88a505023962036c5ad00760b3c2c583fd026a171c0ad81510f761ef4036820c811700f48f7895080c301340018033007a01842c583fd026a05540774061803222bc92d8954809b000c03085ab009a021e2c585c70f7a1cec29080ec80db317c1ba404d8076000c00c804d0522036a026c03b0006013418780610b560eec87287bb26b50136001803b007a021c026927512d50136001806d00c200f4063941d0f0e246c4068e350d6a00ec2d58c5f0099021e001803b00320a4406d806d007a2dfc4ab406d800600cc0644061800600ec00c809d0b160ff4077852102aa1cec09a87bd0b8e341493a89c2800701b40518061000616ac043858b0b8e1eec3de880d0e76148404580e5014e2c346eb80aa814f006472b88bd1e06207a045c5ab0b16171c3de873b0a421f1c3c787bb101a00f400c80c306760634170878111cd021e00185ab00da028c0308525007a00ec045858907fe49dc2e3865b0f7a1efc39d8c650e6e1bd434c86a10d3a029c4738b0d0156145c850859f18ce47c4790814f1ae200bc0c1800f019a03240568087015e108c1d38f4703ba1ad40319101135902be492830b054d02b601e8834814f028c00185890b56171c3dd880d007a2a92049c03d12a1022e2d58061007a00ec00c83ff0b12171c3dd87bd0f8e2034632878f0dea1a64045894d027e22948f78b0d05e6246428b93ed08c247c2045c03d01ba486a001c06d0146018401e8019011602742c580e5015a2c34001851725ae167c3a687bd0b96242c575810a811701b4051806100320ffc045858b014e239c58680b50006145c47180af0b3e1d3434687890126232a053c01926023d3447682b111ed022e01e83ff003222bc4ae83ab0b1202e2030c08b00c23d343de833b07aa2f8a045c08b00c216a42c485c706521eea045c0610b52022c01e803b003225542c485c70f761f1c406878f22ea4a0409f40a380da00f406080a301be162c1fe83bb01c216ac2e387bd0e76319429093cd23b6026c0a780e524ee31d4053865b0d3203c477c8213118103c639d85211051038603680c10146037c2c580e5015a2c3400185170b3e3c443a691c701c1039601d80e511cd037e060806d007602742d585890b8e1eec1dd80f121ca037c06d930f161903c6060830b0075037e06080a307fe01b404e85890b56171c3de8c65019228f406d82190b3e1bd434c87bb0f6220342d5803b007a31641a786b5031e15342888f2081b700f448e40c9807a22b2051c0a30181030e4109175103d02be2c5801910564d2443d40ad803216a4980882b1df2232a04ec03d018501b601d8589013a01b42d585c70f761ef43e3880d0e761e3c05683fd01b614849e690dd1cae026c474808b24ee0cec32d9289197e2a32056c03d00da4afc4b9406d813a006406f806d015a02bc3a0880b27ee03ea036c0df00320184079806d070d027601e8589007602742d585c70f7a1f1c39d878f020a0ff429093cd23b6437404d80c90fe649dc19d8f7f0cb64a244628cbf103103262c4809d0076022c05180c90b1202742d585c70f7a1cec0788105807a25cc95f809c81931074064409d8032037c04e806126162c6204ec0df003202b405787411016027407dc019282d03ce06f803b01160184072c307081249f47a640df807a00644ba856d078a018445740dd8756236a06dc8e700c200f42c585c70f7a1cec29091db21ba1fcc77c88c4819344ac68640c7807a255a05cc03d0032255420b836124a101b61f9803d019216a40368417284102b600c9301015902d601e801912ba22144fc8ef900320eda057c8e700c2) (ReplayFast.packedGroup 6 0x79c1e6818a8307373c64641818af218ea0bfce1f1b1105f62cd90cd1d4d05e697b878882db0fdc20d868b04160e8c3a28bc703dd058e76b890882b3056453d415d883a28920adc5170a3e06220abc5b925d1054e08e82328297052c2c04151922a15f46c1410196822dc40808b8c828f176484e413f83aa2eca09dca1b0cca2c1209acf7b137104ce498866512cd045e0ca8197134504562548d348007124c001410b86e61a242fa86c100021fdc3ad8d3c820b3ddc02640038006114a07dc00315710106001804081e7000c27e40f1800613ea077c003152d03b600189b081cb000c55f40e1800623f206fc00315e1036e0018a6a8193100497940bf8b66106c1d481932022347c1ec90a880a701247dd4023a22a0c1405f80db01920f9418288d504860efc795864500a609f40118083072a037a06dc305017e445406d80c907ca090c21886e521d1036e05f9115060a03241f280db1a4e0b6c67240db817e445418280db11aa38e41638cf10be6131c56e40db817e0c1488a88d50486142409280e1044a036c16340e191aa44542848b631212049405f8305019210441f28289060a323c1df91311af6072206fc2431aca10c400c8cfa819f2d945cb8b9517360c0c5cf40bf819e04541df80bf060a23546a1805100a61b9492f40cf91aa0c1412180cf057a500c046811d21f1037620e8c60819f0c1488a88d504860a2421880cf01d63a8c19383ee819f023406791091a8e43e43a5822501b72db42aa40c9851244a464c404d8b3a31f402640c7862615a2061c13902620c3479a40c18bf2155205cc59d1e5d02d6019870b015502262d7841d0b2e18246548c5f101a430c7968f631d961ae42a385730112133a055c0ab161902be721847b188e433c0f340ada0ae430a055c0ad162629ec1cc80aa815b2c4c4b689c10b5e10740cc40ab955606c419b40a780aa37a2050d2a1180d027644a804d959a00f458680330b3a01840268eff03563bf4914912707c639146ad937f00aa3dac8a1404d807a2c34019859d1b12029c02685b519ba473403083f90e1602841ae8995013a12e2026c51700990286019803d161a16d40538cdd239a0184050844313c245d455540a180661c2c01e8b0d0b6a029c66e91cd069a44fc963878718be20340558f711e5a3d8c28f80d90d6a028400583d500cd02ae5568a7d080e0e9414e40a780c200f458680330b6a16746c48509015a029c05540ad80c200f45868ffb1dc639ec22e8d11063d02ae4bf87c31369029e507841b060242343c48c6514f61f0c7568af48143168c9bf8011067a080a047c4dd1c61022e81b808b187a124c617408b892e46ba03cc00315cd01b62088d3f0e6a0b0a030c03d161a313c8a680330b3a3624746800b001a0182033d3db00223b6c2b181ed08ee36da030d3df0a1100f6001803d1dae2c4201ec0330e1e00f40198061189e01b40de870b14be219c4ca841b13be29f495b90550f0e3a5c52b4061807a018409d803300da2e0c01e899519b602cc8a68e8d0e162a1482a8a590862093c0478c5d0d6a0be476a406194be00f6019870f007901362ce8173066a3b8a01ec03d00661c2c2ce806d0a8a01340de806102e63b8c03386e90dd607a40f7804b26fe414c28d8e430a7613742f98a9480cf36e429f857b09ba174a030c033009a313c03681bd007a1c2c0308067015601b40de8875063a0e948a2884280cf00cc385803d00da01340de8c4f014e0186567834d113a2ab441683a508820182026c3d5006600f42a2804d00ce4d2c0508079014e022c0a780ad015702ac55540ad8f4e02b2045c08b0f9d02b605683a503ca0bac17e40ad8df221da055cb2506ba0792053d3e706521ffa050c1731dc6022e86280a080f300cc01e870b15b6022c036807700f102863e781e92372072a045c06d03de05bc03cc08700f1019e019806d007a151418d8066810f16e48f2407987e6270c2d883411555019e9ab80830c8a05bc0b181ed00ce072c7ed92d480cf015c02c8e2c809b00cc746806b00663a340f6805700a2063c66c859d082208040a7806d051200f4385830505da0d9420a8675009a019c2d7870110261ddc3d48aaa80cf2aac0338b18809b00cc66c870b159e16bc38093e9102100f6019804d007a0c6c050404d806601b42a28079227e313c1e08e690b3a3ffc636804d00221f3c72284bd07ca02b203cc03300f24eac04583c100da10c4734870b0b3a15141218c6d1d1a11ec3388b75010e0be405380ab1ab603d417183e5097e0e6c14f82510dbe1b9430640ab8b5e0bdc33a80ab07e610746298700815702ac1ff89a722ca163c2c98ac4814f0f0463682430a1210c4132826703de07b4536816f1a8208d43788cab07260bdc80c8d43098e26aa043c59d16ea090c2188e4705de454c6ad8d4319560f943e78235213244c203cc033078201b403c80871c8a0f9405340878066167403683c100f22dd47348545218a350c04340aba3ee3ab43ff880d1d9626a203cce8d19b64534059800d00f1022e019806d011600f466c844b07ca029c050c50902a615ec6bc408b878200cc734859d00da151404580a10f9e39140b7816307ca41bc00880ab097a02b6218824322620e6c40786e51d8609ec9e59156815700cc0508e4507ca1f3c04583c100da10c4734870b0a8a090c89880a70736)) (q (ReplayFast.packedGroup 6 0xb5457b82b101f60c5c17c870b045616540acc3171599048e01985b9086635a40938d7902460ac4734821703e224241df815903921f5404586e50dd20af216acb6900650b4e1898a0e856325b401982b11bb50b462ed845f09810b2e18b831313ee199457b42c980b62cf215ec3b50642099c12e91bd21d10a7e2e8829f17fd08de11b82bd17d608c45f842bd892209045f2423797da2f9c11b8bf68467134429a42059846305c11b8c1a82270f5413f410d8a3614f2001c113000503c630c80f0820b16d48eb40e58dde043a01ec03d1619024604882bc810f021c06f803305f203fc62b810501ca2c34385810c81cb16e477e81ab1dfe38ac89383e307d608141e480e50316079c80f874e81cb166428b8e7901ca1602102cefd07d63bfc0d585b9228640ac0f68011056a020c04a8c8f052a057c069410d810e037c07f8c57006639a408282f9021a0f2416482ff040a08cc34142c9810e037c08683c9006639a4082895b151e2b6c72b881101fe315c17c90fc846743f4408410d806639a4043810d05fe29ec517842114a904360198e6901be021c115810512b628dc5478a7b15b60c7472b84050d7a2044409875f0eee0b4419d837e810f00cc96a808700ee0f541198b3d021a2dba161c2a7141d0af626a84c0856f0f5448440f181e20a1215ac08d1a864fb407b40f18f3203c2159cc470c9a04da158c0330b3a16e40968127256108463228210854b16d42cc851723d614ec30386eb0dbe073c96f82a4855b1d1462f90fd0f0e266a155c5b71d4d0aa656f8b5f1b950a962338c791b86073a151c7f905090a8627f8d20853b0a745ff429f97d212445fa40db804a036a14ecbef046e2fa214ac5771c3e1e8460542918b32443a147cadb15ae29ec4d48b85151d0a2e2da819f074205fa0cec19d00310a1e61a8c2a81e7120c07940f1890603c2142c48308e10a0e24a8ae8850313d4574425989262ba2128c48f15d1093e2468ae88483122c574423989122ba211bc48715d108c62428ae882fb11bc57440c78c2a090200cc50302f9005e21880188007005c001409d887e027205dc0bb018d08b61ea904e820b03fc082404d81fe0132115d1d5047108a62a98690822b17f408a4227800a1162112c59d0f9e008463d421d988e478404542198bfa40c20ebc1d71851084e282819f00fe4c746c2816f08d62372108c50500fe07b491f810f041b12cc6fd8fd484131b14a0a40a181422ea2103c59b058e17c427542058e12256a056c13b015a04d2031c6570b01016e0318ae8806300cc305803100b6338424c862f090207f66aa8d8883f718bc02d85b50901070e025904d0fc6070a0fcc47b1c8607b486541cf83de0caa09fcb35039e04fa0f5c1450292076a0eed0cb017d076e0f380be83b3135c2608095025d075e7078b5483ab27040ca8b0c83a308cc09c408b811612cc57441cf83a2074c59541c7898e2bda0d1c57f0a3e37e4008415d99e238a42688cf482ab1f9c0aa8b7305462dea0aac2a1054a303209ed30d1a55043e25881a315d103ee72a803281df29b457440ed88a22ba2072c095274d038648484671b22064206fc70f006503760a38ddd0db9035628b8dbc819f213c89740c3875210741fc8c8902b902960528af6817f0644484407987aa00cc09e826104be02fc2588557019e4cfc07f838d00ae03740e0800f19be3644259848300f2094c16782591b1233740618d8b026e138448480d505d20b947d0829702aa2e5c2ea8b9e819f01e412c825f04c202fc258813d01ba0e3402b81c11a6e00cc2ab8cdd1b121674287810f04aa362c66f8253059e0f2c06740dd871a098405f813d00f2015c12980dd1f7e4fb2067c7f3019d037612f838d0066015c03c82531caa09645998894817f097c13080bf19c2068a06dc467241a119205fcce1006604f405f85bd01b6067c2ae40db817e04f42de80db046e063c1d186b501ba0e0c3ba873b0ba616641e581f106f6419206ec38d00ae01e412980bf1caa036c0de83a3153621c406f859b1526029406e83d1150d037e09e85bd0ba502fe06d838d00ae06f409e8237031e0e8c05f86b50ab2037c070899d015a2a6a070c3a307061dd43bc873b0e92229c45985d30b323d844d740db871a015c0de813d046e036c37380be81bf03b406f80e101de16cc7da8d1e81b700cc6ed895e80f3097c0de813d04c20e3402b8237217218bc31681a3017e16f42ae85770b7a174c03c40bf831e0e8c0e081490aba169c2da80ed01be038407780fb1a3e1d1c3bb837d063a036c1e380bf01c904f6665813d037b1c2c019413d84c2097c25881bd071a08dc0c783a315de2a6409e8af2837b098412f81a283530fdc8168e410d32196c7e68d9d029e397c49b415d8fde4be4855815d192a1a2432386bb0fd501262ce87cf0402417c0248d6a82a714140a941a784c60bc204bc09707dd05860b08db682b3056448441a3a312068c0d38b5282b3061c0e44153835201fc0a9813682ab29ec0aa81588373417c70b410b8c36042a0dacbb7184e074c5a941b18c8a115425741ad87623a920d4c07f0a0a04e20d3c48b16ad068e24b86ac83431e2439d8ec0833f15dc70d419d9d3242da0cdc3e30595063620d818c83332f8c9888ba883232e7459e81cf175105b62d9816c831b0fe4801418999d6389c006800503da) (ReplayFast.packedGroup 6 0x16d41228305207a10442ce825727ea3f2c036851f09ae1602049c09303de00cc2da8053048a090c73f806108222e0c2ce87350a3e42f42b040938066041c5c18053048639fc03081c5048a0c1420882890312313c484813f032e024c32281b4831300cc0838053048a104473f826304ae1bc49fa8fcb0c0202cc065866d0bc606248a441b59a0606d20cbc2c51bf63f3a083c053048a104412f825504c24fd47e5897d09c6024e66580ee80bb3a1c01940538066082c02e85b500a607cc0bd8e7f00c210445c1859d04060804062819919be357c08186e503e101760198b8302f639fc03081c500a607cc484805d006639fc0308909170605ec6a58b0d032e06541a5899107562f8a02ec173165d014e01984110b3a0804019859d00a639fc18281f30822313c10180b30dde043c04582790f7201540834053806639fc030817b060a07cc2088b830b3a024c32284ff04f2080c05980530be21ee4298849900ba50cc8fa8227961a1b9c050405d806639fc0308b830b3a017417881c51a26089a029c03303e639fc1828645082216741018b8300a6041a113c5b50b01014e0298d42820f041c44a421382b61582049c0331cfe024a105c0331cfe018448441f3860a00cc2088e7f05122e0c2ce8203214e0bb421c803304162e0c73f84110b3a080c85382f10422082c0bd81f3161a37bc0504211809e37a2105c03302f607cc73f80610b3a16d4102802102b6157c8888d88840b00cc2088e8683e700cc73f806108222e0c2ce92cd20c107c6182827c836b158c0da8b0d07da08e414340ef895e03ba0f7ccdb006507960f2847f01dd079624084ae83af189c0bac47d00e2013c0ba41d3809604ba0e5c071242209e20d7c0710c42206a0d0cd51005701c4039802a833b001c002801f26b106269ac801f12fa03420c2c1ab1cf105ee6278022805b09d413e802d1db105e61c78dd282e72f8c0e98ba8812b02540468cc682df180c7274123824622520b6cd1508ce0b4429a416398ae0812074cd7701d214fa04eced7013903ce30880f30f4618da015c02b027105661448cb105d904ce02382a2815706d405581d7049e4c445a640978272138c0454063812e018a067c00f000e145c0ad8185081e033a098c23f0eb20a12096c071027104a600a806482470a0457b411f967a2fa411c8bee8223025404684ec81d7350c66b84ec815330b45aa8239186d028e2e8858080e301c40518b0c81331764168800b08f901c618b8acd037a00cc2da807101520c4c17c80eb267e3a9c09687df0222273c09d841b0131044620e8127013103ae1fc80a9037a00cc17c896d01d616640888377232104464e78179234903ae4b683f900e202a40de82f901d626f464989ce81d706848c840bd9b662f7a058c0591ac60722055cbb71772093c59740a3862e0be40388133159a3d241fc8c5f0f0e464204cca7b1d262bda038c909006602ac088816300e101fe5668b0d141e25b40448b1280e300cc2818ea70132365c03f80b1017a1eac0388123021e19146a840998066140c15587ab00e201fc271808b0bf20c4c37482670cb6047c04d81331d4e169c2cd8d89062e0f340f691bd1fba32e412e818f06b60bdc1159017062e08ac0f6818f0fae0c5c0f7814f06261ce43b08099141e0abc566409981320fe40f9893a8133028c565407f8066140c3d580710b3636240548313013101c601985030302166c094807f00e2139c74c8e72813339cc09880990c72067432284b1028e36fa04cc0330a0604c404c80eb02f504ce05489c082473adc1e48ea902c9044601980ab0b36140c1898181022201fc6c4822722ae19140878ccb0459044601985030b36362408880b502b1038e07787f502d902ae07180ab0066058c48483bd042223c40c78eb7029e01f41de8c730ec6390c80d8123026502ae019870b1212038c0ac83bd00fa00cc637900711e21d8c0e780ab09de1fa40b781731c8a119472183e507c603bc12e86e5073505ce108803282db310461d825116b10486377808a81c70adc019890901520c4c03e812102da14142e681ed01c6050483384ad021e072c2fe8dfb001601441098d4e82db0484484807d02da038e05481ed039e0164071416d921201f401981cf024207b40c783130ce206240b181730e1605b40994189862619c40a78317024604cc3d580b5159905b618982f902760b2c85d8aab03ca2c32090c121121104ce68a81f0824f396c57b412381520c4c17c82cb026a04cc1fc841b088e1e1c3c48c5f0e76159c105412180fa07b40c780a906260be40de8121059604d409d83f92186317c3c384b8824305b409380330a0a0c4c338807d03da06bc0e785b5061a06242ce82bf02de4eac9ed81210afe2e24091827b1a821bc42ad81f083130c4c019867102da1414054830d062e06f421e807d03da06940d785b5031216643d591670a2e104c0918697012f025c2c04189839e34540c481f183e22d620c4c18919923424907827a83e330c411c8c3a82db0c4c0198671037a01f40f6818f039e16d42a2830d1b16362498e819f0b062e241088d1503e2099c37286e902da302461f82b1057a2d1c5a2810b16b90af612c8c3085632d3c12c8c2482db01f40548313059604d4099816d027507c60e78d150115048e67686e50ab902a615882d515ee0b4c05480330246)))) (q (q (q (ReplayFast.packedGroup 6 0x2dc33a8d5d161502de3348e2505fa196c0c58880813b4cbc5c3408f80d6009408a92a51d3211a471481c704ea023c5ff86130bce18d45e28b6f19e63002049c23927b6154c111406b81be024c03e8083016e04541ea809d00d502de12385170a12134415e406b8126020c8e6806b00ee08e403e92a508d238a40e385d904ea023c2689091002202dc33783192111027605e806b00fa335c064809d018d03261ea8093010601dc11c81df01b6071c13a80a30a2e08a408a86870de1031e11c807d017a03e40358cd700ee0ad406c83d5037a024c0418295051607a4253815d0a12028c63c851701a604542348c910de2179c35a87a1018e096c0aa8bd3112a0b347328a1a818f2fc45e58bdf018e2e9205ec06b0126020c03b823900fa06ac77e8aed1dfe0a2c1f18517056a0574343826702de0f548154093810601ac03b823900fa024c05e80c91ee64fb40d58efd1dfe082414a83e3056a03dc13385090222032c36787a10cd6042c0b140cb81923bfc03e807727da01ac07b808303560a5404985090222196c77e83e3056a099c7b991cd0a86057c1ea902b017a13c437881850d3209dc44a82f901b2017c08c8acd0e56319469640c987aa06f405e809309e2020c8e6806b00ee08e403e805f01be032c0e38167047a0634148829d0f4236dc37885e10bb2099435980eb1c3a2e2c00880b70a6e088c25e8fef12c2154404d81e9029e0be408d872b12f6286c39d80c88523063411e806b0196020c04980bd01be06f411c81c702ce0f5427891cd00ee01f402f82910f4233846db86f10bc2176413286b301d6387400880b70446154480a81e90136053c0c2827705f2046c395872d0e761e2c8d2895b019227d2148c083017a0a720c6c23d0196020c05e829d047201f4035808301be071c0b383d500ee1e846708db70de217842ec86b31c3a0044111887f0aa207a40a7818504ee0be4421818d1061099611c81c709a6424400882230a3a15440a381e92292324469f8290847b037c03e809d809a027443f418584721bc4777835f01a5032e065809282cf08e428b82dd02ce0a6a085c23904ca09bc8158185035605bc36f85628197020c03e8508817b09cc05e826301960b3c6d986e51796301c2a283730c3608f43ab879f0d821a243748bf28197190c31f827101be098c136809300d601dc11c854503e21b9437480cb180e424400880a30a3a179416982e7097e37245e58bc102162fca173c07d18ae1474041866b0a110b4e5de8bc902162f72049c0830302024c169807d05cb048c5fa42cd86ba26a2148c43d059909f61168291000e4aa2111c1c7192d035611c80d483c70fdc8c8418b92b63f1c4fa403184fa00c413f40d5845a03520b7c1df03c608e403e802127da08548c091270315024e13a8093048e0b940b7808b03be071c69381e3033e08e42af808b266a36da0b7c6e502fe067c11c855d00b2067c11c86e51e4e1572049c0930dd2091c7c58275038e05bc13a8083053d024e04983d504ea071c1b382230ce1024e7c58239033e024c3728db30ab9024e1238275038e3e2c0b7829f1f160f540f48275038e091c0b784ab0ab61bc40498ee485cb00bc27042e380e2250a107c07d02260f54038820e815f02bc0c5823903d61582089c07d00e203bc6788112812b2fa45f7823117e900ce04a8032813b027401940a3814600ca14fc29f00650a96152803281b7036c0194295852a00ca170d1f500650a86150803285230a4401942dd9bce00ca082c10500650b6e731803283f707ec0194225844a00ca0e1c1c30065081e103803285170a2c01942d7998a00ca169cde100650b465df803285974c740194049809200ca0a9c153006505fe0bf803282a305440194183830600ca00cc019006507f60fe8032833f067c0194181830200ca0abc157006502e605c8032858b3a9c019404d809a00ca15fcb8300650af69e58032856f4bdc01942b19d0a00ca157d35100650aae66e8032854739cc01942899ba600ca143d2dd00650a167308032850317c401942759b1200ca133ce450065098673f803284bf3234019425d8f9e00ca12bcddb0065091e6c58032848b35ac019423f9a9200ca11cc5b5006508b62cc8032842716dc019420b8b7200ca101c50500650806281803283e7174c01941f18ba200ca0f2c5cf006507662ce8032838f166c01941b5806607346be81cf03ea2b7c28d829082f300cc281850500e203bc0718f5f1c9a36ac0048191039e04bc56f81792105065e60b82831695062632781d8814f029c09b416b9b7e332c178415b8c4233846c682f0829713a40e3410d8dbe0282083c0a11619032e6768370812717e430086f080db1cd40f74061806616d466f821280a700cc66d8053048e090c0368093020e043436e85e30bf61044065806104ae49aa086c033082216742db814b0c8101860198e7f00c2242412287351706090c0e28247082216740cc825504c21b8c7e581e509c605ac086410780662e0c02982431cfe018403681c5082207bc48484d71f96095412b819880db024c0298247048a0c1481e841105121b14083806d1932437c3358d2280db00cc81e8053048a01b408382431cfe01842088b830b3a135c7e58255217a00cc73f8061027f06644844107806616d473f8061082216742c0909102b61cd48f6406d8066) (ReplayFast.packedGroup 6 0x22544e080df159a02ac58687c3141e0ac41fc8b1316fa40445248aab036e014a055c023138213c406f8acd08360fe444a81d91e92317c158878716264a545be901114f629249d28aaa804713c412b889501be2b3457b896d20421cec3c480ab12124cf43e1809f1492283c0118aaa816b2424055c12309e20f54041864526ae043c10681ec80ff02ac484800b038e09d401e80df047e0ac458989c1159a25b41fb800b161a16bc44a8fe314924154555911700fd02ae00582e4812b50b4068825c8127045c55a81931391024610a8217086e38aa047c43301a6085a017d41f1379005600a821f0e4604a2016c02f028a31ec8db400b801600b46238bef001a0014034cbff04822fd2006c00b001a367c16a802d00d2203c25186e5020d01a6006800b022a367c034857b0dd236e2034c00d00160b146cf402d8016003411c802d058a4a92016c005048d002e0028071026e0034002802b025a00b4005810f1aee06840cf80710dde1ba40e88db912124acc055402d845a071c718400d800a025400281af000a08dc14f800b800a01c40f982390565001600580050402080c006802508ce06f4655400d801a00141018201012201c4097800b19e209e4905827e801b002c10082031b3e17f410c859100d1002e00680c7005a0244038808f04da002a047c203023e00360068004805b08043388203040200146938da519ca10e403880c10aaa180c0638ce102b10036048820303ad001601680b5011e024c100820319e20244038800d01aa00145078671054d001601280050012032c4848201040633c4171865b02f1035605a800d00e2080c016808f012608046788025000a03ec105827904fe359c129400d80e2080410180b519e202443fa800b858e0b0a002c0cb121208041018cf101be0244038800508ca1fd4163800b0a2e14c400681b5054e0e8c4fb8a1913020fe4930400d800a003403881831b9e074a005c20304020014232822d0016119c303853d03ca05b2065c2010406044a05ac08f012600b406340938122080c0ba408f812618b41018ce1040217640168113016a031c231903108ce0a24012808e818f080c14e40b58406024c670802d040218b42ec80b508c60a7205ac20319c208040898289016a03bc818846703b61fc40e740b5845a082c1008203024a085406a81c30012119c982409380e202d4049812505bd024e10085df012201c40979427005a032c2ec8203012618c407784632062119c07181db039e0e3c98640938402177c0488071025e509c01680b50bb22bdc101817701c6118c04980c71611032e1008203041d02d601680b5024a080c05b81250402080c0388730816b01c41788a48805b18fc01680b5024a098c03882df149102d61018091040201c40978e21016a03a448440b5839a0244038812f1c42190c1008203023e01a6231903108ce076c0e782a5019500b603882030c8603ac0ad80fb040200b40118069023e40c407040698402080c074402d812201c4101803b0c8603ac09780e702b601a407d80df040203b44848ccf0b2206ec1ea8165028200b405a841305d2090c11c9137049503b632181cd023e118c818846703b60a9456f40eb80e204940d3406980e20d9403440e98b22086408f409181d202440958203023e1bbc71381ed027d03a6048812b040602da048c2030402024409580af094a2ffa048cdd90bb60244718934d01c708e428b80a281b750b433840d5901e3cf401080d3886606cc9c640c9a2222e8c0048224818f03b460882d9186502ee56f8d2a8127065c611408f95be076a039c073011e349c6db808f189a0252047cd270126073c72680730116023c37284791c4e05fa039c0730a11024e03986ef0a12043c0458093230902de59e8bff05062fa2057cb3d04a22fba039c65b016e07c405780bb00e6032406386ef0226038c065c3bf2619031e72580b700e207940398189014602ec06380c90a4607c405781cf0a62047a064c0b700e607c405780d5230a047a039c0b70176031c338812b00fa049402581c3019201cc0d140c9816e049405d807d00e2031c0e1812b03e202bc0f2867101460414146864f20c219b412290de818f079400781491dd2028a05dc0b703e202bc05d807d094e2424063829d0dde35f2063c0b7017601f4253812b03e202bc038867104c20a7401081f10dde1ba4136888b01d2061a05dc0b703e202bc0f280711c96062405181eb0176148c05e80c70a6217e407740c7817a40c408f40bd9f1e02fa05dc0b703e202bc06a8563230a1b9407740af80e219c41308d271b6e11e423e818901aa001402c854f03ba07b40f383cd015d02de0388d27103602ec05b8236817700ac3fa40b78ce217e405d84670129026605b934d0a2e08e411685810132119c818800504f902de2998463254a11942ec8f39021d02a611c822d1ab1023e054808f16a208c45a94093848e4d3410e408f8152093c12c8c2a80cf01ac2368239038e0aac03385171b860b84049828880cf037c033806b08da023c03bc5630dca0a72033c067034a012c0ef807d059609749bf850880cf01ac236808f053a098c0f085450dca1ba4603806704e209b41698c1280cf08e403e806b08da023c14e86e50aba067c28481df0dd2149c0f081ab034a063c89b81bd016e01dc03340b7937a190c31f85e50526)) (q (ReplayFast.packedGroup 6 0x9400f890904722c3401480a117ea301437386e5004635f45f184ab045e115c0078187189e08d45e2833914f5003e001802904722c3400f80a10dca043c01286e7121235f41178bf5004601bc6028bff0bd2130c10582130ce6421c0078d370286367406682a30c4a0374601913101e6261418c809c8053007c11c8b0d01421b940344025803e08e458681e5000615ec0508bf50dbe1b94011909f00d1007e0f2801f004a1ba4087802900d100960018239041615ec168880f17ea008c84f80251679007e105801f04722b7c484802b1a4a079401480e5039100a6001820b047207141b680d70c8a2fbc5fa8b8b17fe00b4020825b17ad007e014801f005608e41058645038a0db4972839717de00b65e79187026500a611c820b005a203c00f81c5077e2b7c2ba8d730172017401481bf14f500b600f802b03ca3652015c0030472082c56f80bb023e3544057401f83ca000c1058239003e02ec59e8bf5004b093c5f7401f841608e42bd8025101e42cc00f4025800606c401181e517e9007e0018239041615d456f880f03ea00660078094802b2aac0418a7a801b000c0118bf48017002c37780af0006002c1ea800d004a021402580139ed6089a006c00b0dde0a72005c3d51212000c00582c91129002e623800307aa002c006801311b2013c001905f05ae000c82f80730295004e00586ef0132002c068400d8302002e00183bf07960f5437785090dce1bac00680150016004c2698eef00b202dc001826f03724442009c0030dde06f41ea83bf0dce0f2c28486eb001a004c00a800b030e338411c80c700323cec335824d016e09bc88880070146154404880f517160b7c2938161005e217a00cc0030dde0f541df86e707961424375800d002a002c0e384ed1a6602da005c0030a12071c11c88d909b613742688281040e066c84883050032016400540198006236411c847d0bb211a40038fab0382002e0058908802b000c28481c7047200542a88019003e13442c0401f8dde02da00cc0030dde0f541e585090dce1bac00680130032061c13788d904d234cc15385271415005600186ef07aa0f2c28486e70dd600340098019030e08e400a8f2280333d7c0a38db7016d0056001850907aa02fc46c8d332029004e00183d50a1208e437780d50026013c05b4013800614241ea83cb0dce1bac00686ef00060324284823901aa02da006c1c70472145c1578103044644f4790400b84721584157802d0321001603d806f0021000e006800300620b3c00f801500ea002c03f800500e203fc040813716762d0c59f8b23167203c4023804516623754596400d803e002c0098081001a0062001c633000600fc00cc005021d000e00f8003002700140388211014d000e00f8ccb0c6600c4001800b000a01c4178805501ce006424e802b002600da00cc01f199601c401882f10492301c0b5860f002a000c005801916622cdc2f586370fa21a14009804316590066018801f199601c4178816b0006047400c8d268063002c04080150006002c002807101fe04dc59d803100aa00d459c80f11686187c087403180ea001403881371c1604e2015c00500e2025a00fc00b0006007c0408012803f001413a8e1f0dce00c200ac01f00560054038800500be04e409b808d0006002c087808b00aa138c01bd1d9039500ae02f8003003e01c400281390016043c0458fbf1996180c0fe401f802a01fc48486ef02e5005602f8003002701c4002813702724acc0098247039e138c0904013800a067c038813702720144959800b1e0a138c03e81ce80070014038803f026e04e459e8003006e00e45d48bcf256601e40e74003800a023c05a803f167a30040018be9005601c409c8137011a01d4005807f01fe00545e2860b03fa007c9598f35038a2e74167836d0026090c032823b179d007e01f80bd1752001404780b5007e2cf4600800317d200ac30581fd00fe24240388005027204dc046807502e6095400f835500aa37a411a80fd2226024a05ac00517e9023e0388bd680eb03840de807500fe242400580df01f608ac0ab8acd12da2aac81d8b0880eb002c002935f011e3c1c03a80b481c3001412b40478c3a011c098403f8102002a00fc26b021d0026004801f044900c600580810c8a0014038808b0062043a00dc909001602ec14e826304e6006c372839e8037002c586829d04c609b413881c501262edc5da8bb117562eb4118817d003a17dc5dc803f0eaa33bc10f801b1e662eec5b3829709be44d201fc00b1c7e00fc16787ec81ab1374133825d081e08cc0fb408f8416023a019c03318c503460e3827481070cbc1b6854521ee0a3c22089ce80ff0f54068407d8dd60b42033d14b0106019a035c3f703c642144e7406780ce11b40358c4680cf01f403f850900ce2c3406a86e50141035603e807f0a12019c58680a107aa07a403e807f0a12019c0f881e5053a13442c082331d8901fe0e6807e81a7008c0e381f2815f02bc5ff40d180e2054c0054049800a1422010c04900422e645d0825e8197389c710825e8133022c04c810e818f17846438208818334f4608400d8c8a003205ac02b1e0901a60348bee80a7107457a93b5154d008e05a80df15ee014c4b68405112a200c39c8c5f004627042788acd1e922c3411c819f1ee202ae0de8b1280a7008c57b84f103b2) (ReplayFast.packedGroup 5 0x2e632873b1212000400683f7221a41c400582ab153a00ac029400b801a000c1fb907120ca053c7bf800b1afa072409e80a914ee007450540158006000427880d2801f25b405580311382003c06f90c318be1e1c2148405159a421430482f9002a283a018c0ab12da270406f8acd001a10142d98fe3121240442148597221a404c017ca7b14922aac6428a0e805b194c3404021804202dc065811e8057027c06187890b5e0adc58640298006175a00ec3cb003900960ec8d728047076406d4017877e005a004c19d0011007e06f804c803b165c0d4400d80062252000c0df041627040018213001a0a6411c8001007a2c341058e8f1f26317c3c3896d159a01ac17c801518ad0036109800d1625005662f87870e8a4f441568a7a801f063c033400d959a000c11c8b0d20aa0b3c000803d12da2aac0449117141d00060078001002a007400f81e500163cdc006401f847215d42bd8ae50dd614e200ec0150002003c0fd89090472082c2be85750af6007c6238ae509424eb46e685390a7637d42ef880f073e00741508151058242c415d8276803b000c11c820b0039007e00789090472082c0588198802b00040078909047215d42bd86211b66478424d84810a72016437681988003003c00a8001003e00540008023001e242411c8025039207e48658481199a18f4378402587960052011c00f121208e410580b902d2407400f83cb0331007e11c8c471b662b9425093ad284500060018015001e07ec48482390416000405c816906ae40740cc8c471b662b94250804f275a19cc1cf801d8046024c5d340018006005400781fb121208e4105800115be071402c901d1a12390c3908d251a0212040e483e30bbe2b94250902f035a4294154814a800300040c883570331000619781fb0472311c6d98ae509424eb46e68c070c1e1bac5ff8d7d17c60d7c5e285ed0c6e1f4c3e88cef0d0a0884000801d018100564848015004a061c00f86eb1af9007e00a800f0472016400f4025802a242401280290dd60722014c003004a01741f383e30aea07fca168015001e07ec11c820b1b66084485382f706324002012c015001e08e49d0801f89021784a0740158006003c4848239161a082c109801f004a4e848978481199a11ec07a85d90bbe18f43788c1d074607940068d970aca225408482f925ca0052012c00f121208e42ba857b00ba07fc1f280250322053462384a1009e4dfc0064025801e08e41058024803f003c48482390416061c00f8025838a34249728e42803f000c0fd8239041606446be8c4704222b94250800d0a4e09bc01982f105be293a007c1e5003e08e4586810d0006))) (q (q (ReplayFast.packedGroup 4 0xa241e58cfe802300040e2872107160e249d0853100c5001e02c8007040a05040364007801a000402c81d903e600540248499001e007c00386eb0022006c6b1802904b9006e00680010006007c0ec82850aa24b9c0124011801a007c1df8d90800f00040068003002a19c402c8d0903b207cc024849f003e242400781bd01be072437881411cda358c23985510b02335c0168011000e009c7dc8b1f02020f9418c813b203204d2008c00d0002000c0ec81f3003e004468884bf0d4e009200ac00d0002003c0ec81f3003e0aac06a8909002a006c05b8e27023d006e0068003003e0024695401580020034001805b03b207cc00f8b3d0012444403b801a801f003400f890901be2b3400780ab002a2bdc00e800d0f86283a00ec00d03de031416d82bf013602cc5558a4907f20ea417f8f690e3a2c3406c8cb2801f0034000800303b207cc00f828701aa0082005c0ab001a003c00a896d0016021c01d830105fe242400e8bf50092283c524910d192229ea00ec001001a021c48482ff0602107415580a515ee3f844f283a9005d002e4b6800f01be2b3400683f7210a1e2439d841d0f0e20348129065029e007400581710356086c586401d801a0fdc842878918ca390463a85ef0e763dfc20e8787101a40947838b0d0b5e3b5435b86670e01) (ReplayFast.packedGroup 3 0x7cc024800f037a001c0bd80f9001236c40ea8e8f17010026000800d03b207cc00a8049003e24240028008800f001c004c4a1077e0662003c6711b622c3405086b5180202b40ca8134800b0004001800d03b207cc00a8049001e007c06f80070942012c00480170282203c0368005020a049c33880cf0021005e001800d001e00540038009003e037c102805d04ba008c1f28029002e049c008c319130a2f62004c00d0006012c00f800903b2418466f8018800f00540038671024e3002003c001001a001c00f801503b207cc024800f082207bc102814100da015c008864504f60ae4879401182821bbc37380ef0022)) (q (ReplayFast.packedGroup 2 0xc006801f002a242400281d903e601242508191000e003c373801108ea3c8c28f806d0ce20f2c0309153004e049c080401181262ea2004c00b000a004c006800b000e007c484800f01be00244d389a107522f8a004c00b000a2ea40068007003e24240c98aaa800f0004001800d000a007c00a890903b2) (ReplayFast.packedGroup 0 0xd0002002c0ec801f03e600540248909000a002425081990002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27147 : (runProg 6 (evenMask 217) (s27147,get4 s27147 0) p27147).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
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
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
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
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h16 h39 h44 h56 h62 h64 h80 h84 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u17 := (R (R (R (R Z4633 u39 39) u56 56) u103 103) u120 120)
  have u81 := (R (R (R (R Z4634 u39 39) u56 56) u103 103) u120 120)
  have u33 := (R (R (R (R Z4635 u39 39) u56 56) u103 103) u120 120)
  have u97 := (R (R (R (R Z4636 u39 39) u56 56) u103 103) u120 120)
  have u13 := (R (R (R (R Z6321 u16 16) u44 44) u80 80) u108 108)
  have u77 := (R (R (R (R Z6322 u16 16) u44 44) u80 80) u108 108)
  have u125 := (R (R (R (R Z6324 u16 16) u44 44) u80 80) u108 108)
  have u128 := (R (R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80) u108 108)
  have good : Claims4 f s27147 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3874,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z720 u77 77) u80 80),(R (R Z5473 u39 39) u103 103),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u29 Z1508 29),(R (R (R (R Z7469 u16 16) u44 44) u80 80) u108 108),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2553 113)⟩,⟨⟨(R u84 Z186 84),Z4852,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1042,Z5637,Z1042,Z1042⟩,(R (R Z1817 u97 97) u103 103),(R (R Z2834 u103 103) u120 120)⟩,⟨⟨Z354,(R (R Z5021 u39 39) u103 103),Z354,Z354⟩,⟨Z1215,(R (R Z5803 u56 56) u120 120),Z1215,Z1215⟩,Z2069,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z505,(R (R Z5218 u56 56) u120 120),Z505,Z505⟩,⟨Z1383,(R (R Z7053 u16 16) u80 80),Z1383,Z1383⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3595⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4740,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z907 u17 17) u20 20),(R (R Z5513 u39 39) u103 103),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R u29 Z1565 29),Z7665,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2604 113)⟩,⟨⟨Z258,Z4907,Z258,Z258⟩,⟨Z1107,Z5674,Z1107,Z1107⟩,Z1851,(R u62 Z2964 62)⟩,⟨⟨Z383,Z5088,Z383,Z383⟩,⟨(R u93 Z1281 93),Z6719,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u109 Z2128 109),Z3351⟩,⟨⟨Z539,(R (R Z5250 u39 39) u103 103),Z539,Z539⟩,⟨Z1411,Z7240,Z1411,Z1411⟩,(R u109 Z2362 109),Z3675⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4773,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z960 u17 17) u20 20),Z5558,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R Z1627 u16 16),(R (R Z7818 u44 44) u108 108),(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u124 Z2668 124)⟩,⟨⟨Z288,Z4957,Z288,Z288⟩,⟨Z1140,(R (R Z5713 u56 56) u120 120),Z1140,Z1140⟩,(R (R Z1920 u97 97) u103 103),(R Z3023 u60 60)⟩,⟨⟨(R u65 Z434 65),Z5115,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1329,(R (R Z6788 u16 16) u80 80),Z1329,Z1329⟩,Z2187,Z3458⟩,⟨⟨Z559,(R (R (R (R Z5288 u39 39) u56 56) u103 103) u120 120),Z559,Z559⟩,⟨(R u124 Z1449 124),(R (R Z7402 u16 16) u80 80),(R u124 Z1449 124),(R u124 Z1449 124)⟩,Z2435,Z3761⟩⟩,⟨⟨⟨Z152,(R (R Z4822 u56 56) u120 120),Z152,Z152⟩,⟨(R u84 Z1024 84),Z5602,(R u84 Z1024 84),(R u84 Z1024 84)⟩,Z1756,(R u62 Z2751 62)⟩,⟨⟨Z317,(R (R Z4987 u56 56) u120 120),Z317,Z317⟩,⟨Z1172,Z5760,Z1172,Z1172⟩,Z1967,(R u124 Z3080 124)⟩,⟨⟨Z483,Z5150,Z483,Z483⟩,⟨Z1354,Z6889,Z1354,Z1354⟩,(R Z2238 u108 108),Z3527⟩,⟨⟨Z599,(R (R Z5439 u56 56) u120 120),Z599,Z599⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z7436 u16 16) u80 80),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u113 Z2512 113),Z3822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3878,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z746 u13 13) u16 16),Z5480,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1528 93),(R (R Z7481 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2557 113)⟩,⟨⟨(R u1 Z207 1),(R (R Z4864 u56 56) u120 120),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1070 93),Z5654,(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z1822,(R u49 Z2895 49)⟩,⟨⟨Z360,(R (R (R (R Z5032 u39 39) u56 56) u103 103) u120 120),Z360,Z360⟩,⟨Z1230,(R (R (R (R Z5819 u39 39) u56 56) u103 103) u120 120),Z1230,Z1230⟩,(R (R Z2079 u103 103) u120 120),(R Z3263 u125 125)⟩,⟨⟨Z509,Z5226,Z509,Z509⟩,⟨Z1389,(R (R Z7074 u16 16) u80 80),Z1389,Z1389⟩,(R u62 (R u45 Z2332 45) 62),Z3615⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4747 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z923 84),Z5523,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u29 Z1569 29),(R (R Z7705 u44 44) u108 108),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2614 113)⟩,⟨⟨Z267,(R (R Z4913 u39 39) u103 103),Z267,Z267⟩,⟨Z1116,(R (R Z5681 u39 39) u103 103),Z1116,Z1116⟩,Z1860,(R u124 Z2976 124)⟩,⟨⟨Z391,Z5092,Z391,Z391⟩,⟨(R u93 Z1293 93),Z6740,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R Z2157 u44 44),Z3390⟩,⟨⟨Z544,(R (R Z5264 u56 56) u120 120),Z544,Z544⟩,⟨Z1419,(R (R (R (R Z7300 u16 16) u44 44) u80 80) u108 108),Z1419,Z1419⟩,(R u45 Z2383 45),Z3703⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4783,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z970 84),(R (R (R (R Z5562 u39 39) u56 56) u103 103) u120 120),(R u84 Z970 84),(R u84 Z970 84)⟩,(R (R Z1631 u16 16) u64 64),(R u49 Z2688 49)⟩,⟨⟨Z292,(R (R Z4962 u56 56) u120 120),Z292,Z292⟩,⟨Z1145,(R (R Z5725 u39 39) u103 103),Z1145,Z1145⟩,Z1937,(R u124 Z3030 124)⟩,⟨⟨(R u65 Z447 65),(R (R Z5123 u56 56) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1336,Z6821,Z1336,Z1336⟩,Z2209,Z3465⟩,⟨⟨Z563,(R (R Z5299 u56 56) u120 120),Z563,Z563⟩,⟨(R u84 Z1453 84),(R (R Z7411 u16 16) u80 80),(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R (R Z2459 u16 16) u64 64),Z3767⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4831,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z1029 84),Z5610,(R u84 Z1029 84),(R u84 Z1029 84)⟩,(R Z1762 u97 97),Z2770⟩,⟨⟨Z331,Z4995,Z331,Z331⟩,⟨Z1191,(R (R (R (R Z5764 u39 39) u56 56) u103 103) u120 120),Z1191,Z1191⟩,Z1973,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨Z491,(R (R Z5165 u39 39) u103 103),Z491,Z491⟩,⟨Z1358,(R (R Z6932 u16 16) u80 80),Z1358,Z1358⟩,(R u45 Z2298 45),Z3546⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5445,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1489 93),(R (R (R (R Z7446 u16 16) u44 44) u80 80) u108 108),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2524 49),Z3830⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3882,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z768,(R (R Z5487 u39 39) u103 103),Z768,Z768⟩,⟨(R u93 Z1534 93),(R (R Z7590 u44 44) u108 108),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2576 49)⟩,⟨⟨(R u65 Z227 65),(R (R Z4876 u39 39) u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1083 93),Z5662,(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z1830,(R u113 Z2933 113)⟩,⟨⟨Z369,(R (R Z5043 u56 56) u120 120),Z369,Z369⟩,⟨(R u84 Z1238 84),(R (R (R (R Z5828 u39 39) u56 56) u103 103) u120 120),(R u84 Z1238 84),(R u84 Z1238 84)⟩,Z2083,(R u128 (R (R Z3314 u120 120) u126 126) 128)⟩,⟨⟨Z513,Z5235,Z513,Z513⟩,⟨Z1400,Z7110,Z1400,Z1400⟩,(R u45 Z2336 45),Z3620⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4760 u39 39) u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z927,Z5531,Z927,Z927⟩,⟨(R u93 Z1590 93),(R (R Z7749 u44 44) u108 108),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2626⟩,⟨⟨Z277,Z4923,Z277,Z277⟩,⟨Z1121,(R (R Z5689 u56 56) u120 120),Z1121,Z1121⟩,(R Z1869 u108 108),Z2992⟩,⟨⟨(R Z401 u80 80),(R (R Z5098 u56 56) u120 120),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1310,(R (R Z6780 u16 16) u80 80),Z1310,Z1310⟩,Z2171,Z3417⟩,⟨⟨Z548,Z5272,Z548,Z548⟩,⟨(R u84 Z1441 84),(R (R Z7336 u44 44) u108 108),(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u45 Z2395 45),Z3716⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4802,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z980,Z5571,Z980,Z980⟩,Z1723,(R u113 Z2714 113)⟩,⟨⟨Z296,Z4970,Z296,Z296⟩,⟨Z1149,Z5732,Z1149,Z1149⟩,Z1951,(R u124 Z3034 124)⟩,⟨⟨Z465,(R (R Z5130 u39 39) u103 103),Z465,Z465⟩,⟨Z1344,(R (R Z6841 u44 44) u108 108),Z1344,Z1344⟩,Z2230,Z3495⟩,⟨⟨Z568,Z5419,Z568,Z568⟩,⟨(R u124 (R u84 Z1457 84) 124),(R (R Z7419 u16 16) u80 80),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,(R u128 Z2475 128),Z3793⟩⟩,⟨⟨⟨Z178,Z4839,Z178,Z178⟩,⟨(R u84 Z1034 84),Z5619,(R u84 Z1034 84),(R u84 Z1034 84)⟩,(R (R Z1788 u33 33) u39 39),(R (R Z2784 u120 120) u126 126)⟩,⟨⟨Z343,Z5005,Z343,Z343⟩,⟨Z1197,Z5782,Z1197,Z1197⟩,Z2030,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨Z497,Z5172,Z497,Z497⟩,⟨Z1368,(R (R Z6941 u16 16) u80 80),Z1368,Z1368⟩,(R u45 Z2306 45),Z3564⟩,⟨⟨Z671,(R (R Z5450 u56 56) u120 120),Z671,Z671⟩,⟨Z1500,(R (R Z7455 u16 16) u80 80),Z1500,Z1500⟩,(R u49 Z2528 49),Z3853⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4733,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z774 u77 77) u80 80),(R (R Z5495 u56 56) u120 120),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u29 Z1555 29),Z7652,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2587 49)⟩,⟨⟨(R Z244 u77 77),(R (R Z4885 u56 56) u120 120),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1096,(R (R Z5668 u56 56) u120 120),Z1096,Z1096⟩,Z1845,Z2946⟩,⟨⟨(R Z378 u16 16),Z5062,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1251 u120 120),(R (R Z5849 u56 56) u120 120),(R Z1251 u120 120),(R Z1251 u120 120)⟩,(R u109 Z2115 109),Z3325⟩,⟨⟨Z524,Z5246,Z524,Z524⟩,⟨Z1407,(R (R Z7191 u16 16) u80 80),Z1407,Z1407⟩,(R u109 Z2356 109),Z3642⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4769,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z954,Z5541,Z954,Z954⟩,⟨(R u93 Z1594 93),(R (R Z7776 u44 44) u108 108),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,⟨⟨Z284,Z4936,Z284,Z284⟩,⟨Z1133,Z5701,Z1133,Z1133⟩,(R (R Z1894 u33 33) u39 39),Z3016⟩,⟨⟨(R Z405 u80 80),Z5106,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1322,(R (R Z6784 u16 16) u80 80),Z1322,Z1322⟩,(R Z2183 u108 108),Z3451⟩,⟨⟨Z555,(R (R Z5281 u56 56) u120 120),Z555,Z555⟩,⟨Z1445,(R (R Z7370 u44 44) u108 108),Z1445,Z1445⟩,(R u109 Z2412 109),Z3756⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4812,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1020 84),(R (R Z5594 u56 56) u120 120),(R u84 Z1020 84),(R u84 Z1020 84)⟩,Z1751,(R Z2731 u125 125)⟩,⟨⟨Z300,Z4978,Z300,Z300⟩,⟨Z1155,Z5742,Z1155,Z1155⟩,Z1961,Z3042⟩,⟨⟨Z475,Z5141,Z475,Z475⟩,⟨Z1350,(R (R Z6864 u44 44) u108 108),Z1350,Z1350⟩,Z2234,Z3505⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z5431,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u29 Z1469 29),(R (R Z7429 u16 16) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u113 Z2506 113),Z3800⟩⟩,⟨⟨⟨Z182,(R (R Z4845 u56 56) u120 120),Z182,Z182⟩,⟨(R u84 Z1038 84),(R (R Z5626 u39 39) u103 103),(R u84 Z1038 84),(R u84 Z1038 84)⟩,(R (R Z1812 u97 97) u103 103),Z2805⟩,⟨⟨(R Z350 u103 103),(R (R Z5013 u39 39) u103 103),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1201,(R (R Z5795 u39 39) u103 103),Z1201,Z1201⟩,Z2048,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨Z501,Z5182,Z501,Z501⟩,⟨Z1376,(R (R Z6994 u44 44) u108 108),Z1376,Z1376⟩,(R u109 Z2315 109),Z3578⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z5463,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z7463 u16 16) u80 80),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u113 Z2549 113),Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3875,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z721 u77 77) u80 80),Z5474,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R (R (R Z7470 u16 16) u44 44) u80 80) u108 108),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u113 Z2554 113)⟩,⟨⟨(R u84 Z187 84),(R (R Z4855 u56 56) u120 120),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u29 Z1044 29),(R (R Z5639 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z1818,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z356,Z5023,Z356,Z356⟩,⟨(R (R Z1224 u20 20) u56 56),Z5806,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,Z2071,(R u128 Z3242 128)⟩,⟨⟨Z506,Z5221,Z506,Z506⟩,⟨Z1384,(R (R Z7061 u44 44) u108 108),Z1384,Z1384⟩,Z2329,Z3596⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4742,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z920 84),(R (R Z5517 u56 56) u120 120),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1566 29),(R (R Z7667 u44 44) u108 108),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2605 113)⟩,⟨⟨Z261,Z4909,Z261,Z261⟩,⟨Z1108,(R (R Z5676 u56 56) u120 120),Z1108,Z1108⟩,Z1854,(R u62 Z2965 62)⟩,⟨⟨Z385,Z5089,Z385,Z385⟩,⟨(R u93 Z1286 93),Z6723,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R Z2133 u97 97),Z3352⟩,⟨⟨Z541,(R (R Z5254 u56 56) u120 120),Z541,Z541⟩,⟨Z1413,(R (R Z7296 u16 16) u80 80),Z1413,Z1413⟩,(R u109 Z2364 109),Z3689⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4776 u39 39) u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z967 84),(R (R Z5559 u39 39) u103 103),(R u84 Z967 84),(R u84 Z967 84)⟩,(R Z1628 u64 64),(R u124 (R u84 Z2669 84) 124)⟩,⟨⟨Z289,(R (R Z4958 u39 39) u103 103),Z289,Z289⟩,⟨Z1142,(R (R Z5717 u39 39) u103 103),Z1142,Z1142⟩,Z1924,(R u124 Z3026 124)⟩,⟨⟨(R u65 Z440 65),Z5117,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1330,(R (R Z6789 u16 16) u80 80),Z1330,Z1330⟩,(R Z2188 u108 108),Z3460⟩,⟨⟨Z560,(R (R Z5291 u39 39) u103 103),Z560,Z560⟩,⟨(R u84 Z1450 84),(R (R Z7403 u16 16) u80 80),(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R (R Z2456 u44 44) u64 64),Z3762⟩⟩,⟨⟨⟨Z159,Z4825,Z159,Z159⟩,⟨(R u84 Z1025 84),(R (R Z5604 u56 56) u120 120),(R u84 Z1025 84),(R u84 Z1025 84)⟩,(R Z1759 u97 97),(R u62 Z2752 62)⟩,⟨⟨(R Z323 u39 39),Z4990,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1184,(R (R Z5761 u39 39) u103 103),Z1184,Z1184⟩,Z1969,(R u124 Z3082 124)⟩,⟨⟨Z486,(R (R Z5153 u56 56) u120 120),Z486,Z486⟩,⟨Z1355,Z6893,Z1355,Z1355⟩,(R Z2239 u108 108),Z3528⟩,⟨⟨Z605,Z5442,Z605,Z605⟩,⟨(R u93 Z1484 93),(R (R (R (R Z7437 u16 16) u44 44) u80 80) u108 108),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2515 113),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3879,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z747 u13 13) u16 16),(R (R Z5481 u39 39) u103 103),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1529 93),Z7503,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2558 113)⟩,⟨⟨(R u1 Z213 1),(R (R Z4868 u39 39) u103 103),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u93 Z1076 93),(R (R Z5655 u39 39) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z1824,(R u49 Z2902 49)⟩,⟨⟨Z363,(R (R Z5035 u39 39) u103 103),Z363,Z363⟩,⟨(R u84 Z1232 84),(R (R Z5822 u39 39) u103 103),(R u84 Z1232 84),(R u84 Z1232 84)⟩,(R (R Z2080 u103 103) u120 120),(R u128 (R u124 Z3296 124) 128)⟩,⟨⟨Z510,(R (R Z5227 u39 39) u103 103),Z510,Z510⟩,⟨Z1392,(R (R (R (R Z7075 u16 16) u44 44) u80 80) u108 108),Z1392,Z1392⟩,(R u45 Z2333 45),Z3617⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4750,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z924 84),(R (R Z5524 u39 39) u103 103),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1580 93),(R (R Z7734 u44 44) u108 108),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2615 113)⟩,⟨⟨Z270,Z4915,Z270,Z270⟩,⟨Z1117,(R (R (R (R Z5683 u39 39) u56 56) u103 103) u120 120),Z1117,Z1117⟩,(R Z1865 u108 108),(R u124 Z2986 124)⟩,⟨⟨Z392,Z5093,Z392,Z392⟩,⟨(R u93 Z1299 93),(R (R Z6757 u44 44) u108 108),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R Z2158 u44 44),Z3393⟩,⟨⟨Z545,Z5268,Z545,Z545⟩,⟨Z1425,(R (R Z7313 u44 44) u108 108),Z1425,Z1425⟩,(R u45 Z2385 45),Z3708⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4799,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z971 84),(R (R Z5565 u39 39) u103 103),(R u84 Z971 84),(R u84 Z971 84)⟩,(R (R Z1632 u16 16) u64 64),(R u49 Z2693 49)⟩,⟨⟨Z293,Z4965,Z293,Z293⟩,⟨Z1146,(R (R Z5726 u39 39) u103 103),Z1146,Z1146⟩,Z1940,(R u124 Z3031 124)⟩,⟨⟨(R u65 Z452 65),Z5126,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1341,(R (R Z6822 u44 44) u108 108),Z1341,Z1341⟩,(R Z2211 u44 44),Z3467⟩,⟨⟨Z564,Z5302,Z564,Z564⟩,⟨(R u124 (R u84 Z1454 84) 124),(R (R Z7414 u16 16) u80 80),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3769⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z4834 u56 56) u120 120),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z1030 84),Z5612,(R u84 Z1030 84),(R u84 Z1030 84)⟩,(R Z1763 u97 97),Z2779⟩,⟨⟨Z332,(R (R Z4998 u56 56) u120 120),Z332,Z332⟩,⟨Z1193,(R (R Z5767 u39 39) u103 103),Z1193,Z1193⟩,Z1974,(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨Z492,(R (R Z5166 u39 39) u103 103),Z492,Z492⟩,⟨Z1359,(R (R Z6934 u16 16) u80 80),Z1359,Z1359⟩,(R u45 Z2299 45),Z3547⟩,⟨⟨(R Z615 u108 108),(R (R Z5446 u39 39) u103 103),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1490 93),(R (R Z7447 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2525 49),Z3847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3883,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z771 u77 77) u80 80),Z5488,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R Z1552 u126 126),(R (R Z7636 u44 44) u108 108),(R Z1552 u126 126),(R Z1552 u126 126)⟩,(R u49 Z2578 49)⟩,⟨⟨(R u65 Z232 65),(R (R Z4877 u39 39) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1088 93),Z5663,(R u93 Z1088 93),(R u93 Z1088 93)⟩,Z1831,(R u113 Z2934 113)⟩,⟨⟨Z372,(R (R Z5053 u56 56) u120 120),Z372,Z372⟩,⟨(R u84 Z1239 84),(R (R (R (R Z5834 u39 39) u56 56) u103 103) u120 120),(R u84 Z1239 84),(R u84 Z1239 84)⟩,(R u45 Z2084 45),Z3317⟩,⟨⟨Z518,Z5238,Z518,Z518⟩,⟨Z1402,(R (R Z7181 u44 44) u108 108),Z1402,Z1402⟩,(R u62 (R u45 Z2337 45) 62),Z3633⟩⟩,⟨⟨⟨Z87,Z4761,Z87,Z87⟩,⟨Z929,(R (R Z5534 u39 39) u103 103),Z929,Z929⟩,⟨(R u93 Z1591 93),(R (R Z7750 u44 44) u108 108),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2628⟩,⟨⟨Z281,Z4927,Z281,Z281⟩,⟨Z1122,Z5692,Z1122,Z1122⟩,(R Z1870 u108 108),(R Z2997 u126 126)⟩,⟨⟨Z402,Z5101,Z402,Z402⟩,⟨Z1311,(R (R Z6781 u16 16) u80 80),Z1311,Z1311⟩,Z2179,Z3424⟩,⟨⟨Z550,Z5276,Z550,Z550⟩,⟨Z1442,(R (R Z7346 u44 44) u108 108),Z1442,Z1442⟩,(R u45 Z2398 45),Z3722⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4804,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z988 u81 81),(R (R Z5573 u56 56) u120 120),(R Z988 u81 81),(R Z988 u81 81)⟩,(R Z1735 u33 33),(R u113 Z2719 113)⟩,⟨⟨Z297,(R (R Z4971 u39 39) u103 103),Z297,Z297⟩,⟨Z1151,(R (R Z5734 u56 56) u120 120),Z1151,Z1151⟩,Z1953,(R u124 Z3035 124)⟩,⟨⟨Z466,Z5131,Z466,Z466⟩,⟨Z1345,(R (R Z6849 u44 44) u108 108),Z1345,Z1345⟩,Z2231,Z3498⟩,⟨⟨Z573,(R (R Z5423 u39 39) u103 103),Z573,Z573⟩,⟨(R u124 Z1458 124),(R (R Z7425 u16 16) u80 80),(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R (R Z2483 u80 80) u108 108),Z3794⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4840,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1035 84),(R (R Z5621 u56 56) u120 120),(R u84 Z1035 84),(R u84 Z1035 84)⟩,Z1799,(R (R Z2786 u120 120) u126 126)⟩,⟨⟨Z347,Z5006,Z347,Z347⟩,⟨Z1198,(R (R Z5785 u56 56) u120 120),Z1198,Z1198⟩,Z2041,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨⟨Z498,(R (R Z5174 u56 56) u120 120),Z498,Z498⟩,⟨Z1369,Z6950,Z1369,Z1369⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3566⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z5453,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z7458 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2529 49),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4736,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z776 u77 77),(R (R Z5505 u56 56) u120 120),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u29 Z1556 29),(R (R Z7653 u44 44) u108 108),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2590 49)⟩,⟨⟨Z247,(R (R Z4890 u56 56) u120 120),Z247,Z247⟩,⟨Z1099,Z5671,Z1099,Z1099⟩,Z1847,(R u62 Z2952 62)⟩,⟨⟨(R Z379 u16 16),(R (R Z5065 u39 39) u103 103),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1254,(R (R Z5859 u56 56) u120 120),Z1254,Z1254⟩,(R u109 Z2116 109),Z3331⟩,⟨⟨Z525,Z5247,Z525,Z525⟩,⟨Z1408,(R (R Z7194 u16 16) u80 80),Z1408,Z1408⟩,(R u109 Z2357 109),Z3649⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4770,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z957 u17 17) u20 20),(R (R Z5551 u39 39) u103 103),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R u93 Z1595 93),(R (R Z7777 u44 44) u108 108),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,⟨⟨Z285,Z4953,Z285,Z285⟩,⟨Z1137,(R (R Z5704 u56 56) u120 120),Z1137,Z1137⟩,(R u109 Z1905 109),Z3017⟩,⟨⟨(R u1 Z408 1),(R (R Z5107 u39 39) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1323,(R (R Z6785 u16 16) u80 80),Z1323,Z1323⟩,(R Z2184 u108 108),Z3452⟩,⟨⟨Z556,Z5284,Z556,Z556⟩,⟨(R u124 Z1446 124),(R (R Z7378 u44 44) u108 108),(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u109 Z2420 109),Z3758⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4817,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1021 84),Z5597,(R u84 Z1021 84),(R u84 Z1021 84)⟩,Z1752,Z2734⟩,⟨⟨Z302,Z4980,Z302,Z302⟩,⟨Z1158,(R (R Z5749 u56 56) u120 120),Z1158,Z1158⟩,Z1962,Z3044⟩,⟨⟨Z476,(R (R Z5144 u56 56) u120 120),Z476,Z476⟩,⟨Z1351,(R (R Z6867 u44 44) u108 108),Z1351,Z1351⟩,Z2235,Z3506⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z5432,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u29 Z1470 29),(R (R Z7430 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2507 113),Z3813⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4848,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1039 84),(R (R (R (R Z5628 u39 39) u56 56) u103 103) u120 120),(R u84 Z1039 84),(R u84 Z1039 84)⟩,(R (R Z1813 u97 97) u103 103),(R (R Z2810 u39 39) u56 56)⟩,⟨⟨(R Z351 u103 103),Z5014,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1203,Z5796,Z1203,Z1203⟩,(R (R Z2055 u39 39) u56 56),Z3211⟩,⟨⟨Z502,(R (R Z5189 u56 56) u120 120),Z502,Z502⟩,⟨Z1380,Z7004,Z1380,Z1380⟩,(R u109 Z2318 109),Z3582⟩,⟨⟨(R Z696 u13 13),Z5466,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u29 Z1505 29),(R (R Z7464 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2550 113),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3876,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z722 u77 77),Z5475,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R (R (R Z7471 u16 16) u44 44) u80 80) u108 108),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u113 Z2555 113)⟩,⟨⟨Z189,Z4858,Z189,Z189⟩,⟨(R u29 Z1057 29),(R (R Z5649 u56 56) u120 120),(R u29 Z1057 29),(R u29 Z1057 29)⟩,Z1819,(R (R Z2837 u103 103) u120 120)⟩,⟨⟨Z357,(R (R Z5025 u56 56) u120 120),Z357,Z357⟩,⟨(R u84 Z1228 84),(R (R Z5813 u56 56) u120 120),(R u84 Z1228 84),(R u84 Z1228 84)⟩,Z2074,(R u128 Z3245 128)⟩,⟨⟨Z507,Z5222,Z507,Z507⟩,⟨Z1385,(R (R Z7069 u16 16) u80 80),Z1385,Z1385⟩,(R u45 Z2330 45),Z3613⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4743 u39 39) u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z921 84),Z5520,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1567 29),Z7692,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2612 113)⟩,⟨⟨Z262,Z4910,Z262,Z262⟩,⟨Z1111,Z5679,Z1111,Z1111⟩,Z1856,(R Z2970 u60 60)⟩,⟨⟨Z386,Z5090,Z386,Z386⟩,⟨(R u93 Z1287 93),(R (R Z6733 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2136,Z3372⟩,⟨⟨Z542,Z5257,Z542,Z542⟩,⟨Z1414,(R (R Z7298 u16 16) u80 80),Z1414,Z1414⟩,(R Z2381 u126 126),Z3691⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4777,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z968 84),(R (R Z5560 u39 39) u103 103),(R u84 Z968 84),(R u84 Z968 84)⟩,(R (R Z1629 u16 16) u64 64),(R u124 (R u84 Z2674 84) 124)⟩,⟨⟨Z290,Z4959,Z290,Z290⟩,⟨Z1143,Z5718,Z1143,Z1143⟩,Z1925,(R u124 Z3028 124)⟩,⟨⟨(R u65 Z441 65),(R (R Z5119 u39 39) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1332,Z6801,Z1332,Z1332⟩,Z2189,Z3462⟩,⟨⟨Z561,(R (R Z5294 u56 56) u120 120),Z561,Z561⟩,⟨Z1451,(R (R (R (R Z7404 u16 16) u44 44) u80 80) u108 108),Z1451,Z1451⟩,(R (R Z2457 u16 16) u44 44),Z3763⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4827,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1027 84),Z5607,(R u84 Z1027 84),(R u84 Z1027 84)⟩,(R Z1760 u97 97),(R u62 Z2754 62)⟩,⟨⟨Z328,Z4991,Z328,Z328⟩,⟨Z1186,(R (R Z5762 u39 39) u103 103),Z1186,Z1186⟩,Z1971,(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨Z488,(R (R Z5157 u39 39) u103 103),Z488,Z488⟩,⟨Z1356,(R (R Z6902 u16 16) u80 80),Z1356,Z1356⟩,(R Z2240 u108 108),Z3531⟩,⟨⟨(R Z612 u80 80),Z5443,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1485 93),(R (R Z7444 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z748 u13 13) u16 16),(R (R Z5482 u39 39) u103 103),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1531 93),Z7534,(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2574⟩,⟨⟨(R u65 Z221 65),Z4869,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1077 93),Z5656,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z1825,(R u113 Z2927 113)⟩,⟨⟨Z365,(R (R Z5038 u56 56) u120 120),Z365,Z365⟩,⟨(R u84 Z1233 84),(R (R (R (R Z5824 u39 39) u56 56) u103 103) u120 120),(R u84 Z1233 84),(R u84 Z1233 84)⟩,(R (R Z2081 u103 103) u120 120),(R u128 (R u124 Z3297 124) 128)⟩,⟨⟨Z511,(R (R Z5231 u56 56) u120 120),Z511,Z511⟩,⟨Z1394,(R (R Z7077 u16 16) u80 80),Z1394,Z1394⟩,(R u45 Z2334 45),Z3618⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4753,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z925 84),Z5525,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 Z1581 93),(R (R Z7741 u44 44) u108 108),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2616 113)⟩,⟨⟨Z275,(R (R Z4917 u56 56) u120 120),Z275,Z275⟩,⟨Z1118,(R (R Z5686 u39 39) u103 103),Z1118,Z1118⟩,(R Z1866 u108 108),(R u124 Z2987 124)⟩,⟨⟨Z395,(R (R Z5094 u39 39) u103 103),Z395,Z395⟩,⟨(R Z1304 u81 81),(R (R Z6764 u16 16) u80 80),(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R Z2159 u44 44),Z3395⟩,⟨⟨Z546,(R (R Z5269 u39 39) u103 103),Z546,Z546⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z7325 u44 44) u108 108),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,(R u45 Z2386 45),Z3710⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4800,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z972 84),Z5566,(R u84 Z972 84),(R u84 Z972 84)⟩,(R Z1653 u80 80),(R u113 Z2708 113)⟩,⟨⟨Z294,Z4966,Z294,Z294⟩,⟨Z1147,(R (R (R (R Z5728 u39 39) u56 56) u103 103) u120 120),Z1147,Z1147⟩,Z1943,(R u124 Z3032 124)⟩,⟨⟨(R Z455 u77 77),Z5127,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1342,(R (R Z6832 u44 44) u108 108),Z1342,Z1342⟩,(R Z2212 u44 44),Z3488⟩,⟨⟨Z565,(R (R Z5303 u56 56) u120 120),Z565,Z565⟩,⟨(R u124 Z1455 124),(R (R Z7415 u16 16) u80 80),(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3771⟩⟩,⟨⟨⟨Z176,Z4837,Z176,Z176⟩,⟨(R u84 Z1031 84),(R (R Z5613 u56 56) u120 120),(R u84 Z1031 84),(R u84 Z1031 84)⟩,Z1765,(R (R Z2781 u120 120) u126 126)⟩,⟨⟨Z334,Z5001,Z334,Z334⟩,⟨Z1195,(R (R Z5770 u56 56) u120 120),Z1195,Z1195⟩,Z1975,(R u124 Z3093 124)⟩,⟨⟨Z495,(R (R (R (R Z5168 u39 39) u56 56) u103 103) u120 120),Z495,Z495⟩,⟨Z1360,(R (R Z6938 u16 16) u80 80),Z1360,Z1360⟩,(R u45 Z2302 45),Z3555⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5447,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1493 93),(R (R Z7453 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2526 49),Z3850⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3885,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z772 u77 77) u80 80),(R (R Z5490 u56 56) u120 120),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1553,Z7641,Z1553,Z1553⟩,(R u49 Z2579 49)⟩,⟨⟨(R u65 Z233 65),(R (R (R (R Z4879 u39 39) u56 56) u103 103) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1091 u81 81),(R (R Z5664 u39 39) u103 103),(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z1834,(R u113 Z2939 113)⟩,⟨⟨(R Z375 u16 16),Z5059,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1241,(R (R Z5839 u56 56) u120 120),Z1241,Z1241⟩,(R Z2107 u33 33),Z3321⟩,⟨⟨Z519,(R (R Z5239 u39 39) u103 103),Z519,Z519⟩,⟨Z1403,(R (R Z7188 u16 16) u80 80),Z1403,Z1403⟩,(R u45 Z2338 45),Z3635⟩⟩,⟨⟨⟨Z88,(R (R Z4764 u56 56) u120 120),Z88,Z88⟩,⟨(R Z934 u81 81),Z5535,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u93 Z1592 93),(R (R Z7752 u44 44) u108 108),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,⟨⟨Z282,(R (R Z4929 u39 39) u103 103),Z282,Z282⟩,⟨Z1128,(R (R Z5694 u56 56) u120 120),Z1128,Z1128⟩,(R u45 Z1879 45),Z2999⟩,⟨⟨(R Z403 u80 80),Z5102,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1315,(R (R Z6782 u16 16) u80 80),Z1315,Z1315⟩,Z2180,Z3427⟩,⟨⟨Z551,(R (R Z5277 u39 39) u103 103),Z551,Z551⟩,⟨(R u124 Z1443 124),(R (R Z7355 u44 44) u108 108),(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u109 Z2409 109),Z3733⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4805 u39 39) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1017 84),(R (R Z5583 u56 56) u120 120),(R u84 Z1017 84),(R u84 Z1017 84)⟩,Z1749,(R u113 Z2720 113)⟩,⟨⟨Z298,Z4972,Z298,Z298⟩,⟨Z1152,Z5737,Z1152,Z1152⟩,Z1954,Z3037⟩,⟨⟨Z471,Z5137,Z471,Z471⟩,⟨Z1347,(R (R Z6856 u44 44) u108 108),Z1347,Z1347⟩,Z2232,Z3500⟩,⟨⟨Z579,(R (R Z5427 u56 56) u120 120),Z579,Z579⟩,⟨(R u124 (R u84 Z1459 84) 124),(R (R Z7426 u16 16) u80 80),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,(R u49 Z2490 49),Z3795⟩⟩,⟨⟨⟨Z180,(R (R Z4841 u39 39) u103 103),Z180,Z180⟩,⟨(R u84 Z1036 84),Z5624,(R u84 Z1036 84),(R u84 Z1036 84)⟩,Z1800,Z2787⟩,⟨⟨(R Z348 u103 103),(R (R Z5008 u56 56) u120 120),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1199,(R (R Z5789 u39 39) u103 103),Z1199,Z1199⟩,Z2043,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨Z499,Z5177,Z499,Z499⟩,⟨Z1370,Z6973,Z1370,Z1370⟩,(R u109 Z2313 109),Z3574⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R (R Z5456 u39 39) u103 103),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u29 Z1502 29),(R (R (R (R Z7461 u16 16) u44 44) u80 80) u108 108),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2531 49),Z3855⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4738,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z883,Z5509,Z883,Z883⟩,⟨(R u29 Z1557 29),Z7655,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u49 Z2591 49)⟩,⟨⟨Z249,(R (R Z4900 u56 56) u120 120),Z249,Z249⟩,⟨Z1102,(R (R Z5672 u39 39) u103 103),Z1102,Z1102⟩,Z1848,(R u62 Z2953 62)⟩,⟨⟨Z380,(R (R Z5069 u56 56) u120 120),Z380,Z380⟩,⟨(R u29 Z1255 29),Z6713,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 Z2121 109),Z3337⟩,⟨⟨Z531,Z5248,Z531,Z531⟩,⟨Z1409,(R (R (R (R Z7195 u16 16) u44 44) u80 80) u108 108),Z1409,Z1409⟩,(R u109 Z2359 109),Z3665⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4771,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z958 u17 17) u20 20),Z5552,(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨Z1604,(R (R Z7797 u44 44) u108 108),Z1604,Z1604⟩,(R u124 Z2662 124)⟩,⟨⟨Z286,Z4954,Z286,Z286⟩,⟨Z1138,(R (R Z5709 u39 39) u103 103),Z1138,Z1138⟩,(R u109 Z1906 109),Z3018⟩,⟨⟨(R u1 Z414 1),(R (R Z5111 u56 56) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1327,(R (R (R (R Z6786 u16 16) u44 44) u80 80) u108 108),Z1327,Z1327⟩,(R Z2185 u108 108),Z3454⟩,⟨⟨Z557,(R (R Z5285 u39 39) u103 103),Z557,Z557⟩,⟨(R u84 Z1447 84),(R (R Z7399 u16 16) u80 80),(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u109 Z2421 109),Z3759⟩⟩,⟨⟨⟨Z139,(R (R Z4818 u39 39) u103 103),Z139,Z139⟩,⟨(R u84 Z1022 84),Z5599,(R u84 Z1022 84),(R u84 Z1022 84)⟩,Z1753,(R u62 Z2742 62)⟩,⟨⟨Z305,Z4981,Z305,Z305⟩,⟨Z1164,(R (R Z5753 u39 39) u103 103),Z1164,Z1164⟩,Z1963,Z3051⟩,⟨⟨Z477,Z5147,Z477,Z477⟩,⟨Z1352,Z6875,Z1352,Z1352⟩,(R Z2236 u108 108),Z3519⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z5434,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u29 Z1473 29),(R (R Z7431 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2508 113),Z3820⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4850,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1040 84),(R (R Z5631 u39 39) u103 103),(R u84 Z1040 84),(R u84 Z1040 84)⟩,(R (R Z1814 u97 97) u103 103),Z2828⟩,⟨⟨(R Z352 u103 103),Z5016,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1204,(R (R Z5798 u56 56) u120 120),Z1204,Z1204⟩,(R Z2056 u56 56),(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z503,Z5208,Z503,Z503⟩,⟨Z1381,(R (R Z7009 u44 44) u108 108),Z1381,Z1381⟩,(R u109 Z2319 109),Z3589⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z5467,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u29 Z1506 29),(R (R Z7465 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2551 113),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3877,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z724,(R (R Z5477 u56 56) u120 120),Z724,Z724⟩,⟨(R u93 Z1527 93),(R (R (R (R Z7472 u16 16) u44 44) u80 80) u108 108),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2556 113)⟩,⟨⟨(R u1 Z195 1),(R (R Z4860 u39 39) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1065 u17 17),Z5653,(R Z1065 u17 17),(R Z1065 u17 17)⟩,Z1821,(R (R Z2838 u103 103) u120 120)⟩,⟨⟨Z359,(R (R Z5029 u39 39) u103 103),Z359,Z359⟩,⟨Z1229,(R (R Z5817 u39 39) u103 103),Z1229,Z1229⟩,(R (R Z2077 u103 103) u120 120),(R u128 Z3246 128)⟩,⟨⟨Z508,Z5223,Z508,Z508⟩,⟨Z1386,(R (R Z7070 u16 16) u80 80),Z1386,Z1386⟩,(R u45 Z2331 45),Z3614⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4744,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z922 84),Z5521,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 Z1568 29),(R (R Z7698 u44 44) u108 108),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2613 113)⟩,⟨⟨Z263,Z4911,Z263,Z263⟩,⟨Z1114,(R (R Z5680 u39 39) u103 103),Z1114,Z1114⟩,Z1857,(R u124 Z2975 124)⟩,⟨⟨Z389,Z5091,Z389,Z389⟩,⟨(R u93 Z1292 93),Z6736,(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2156,Z3385⟩,⟨⟨Z543,(R (R Z5260 u39 39) u103 103),Z543,Z543⟩,⟨Z1416,(R (R Z7299 u16 16) u80 80),Z1416,Z1416⟩,Z2382,Z3694⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4780 u56 56) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z969 84),(R (R Z5561 u39 39) u103 103),(R u84 Z969 84),(R u84 Z969 84)⟩,(R (R Z1630 u16 16) u64 64),(R u49 Z2682 49)⟩,⟨⟨Z291,Z4960,Z291,Z291⟩,⟨Z1144,Z5724,Z1144,Z1144⟩,Z1936,(R u124 Z3029 124)⟩,⟨⟨(R u65 Z446 65),Z5120,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1335,Z6813,Z1335,Z1335⟩,Z2205,Z3463⟩,⟨⟨Z562,Z5297,Z562,Z562⟩,⟨(R u124 Z1452 124),(R (R Z7406 u16 16) u80 80),(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3764⟩⟩,⟨⟨⟨Z172,(R (R Z4830 u39 39) u103 103),Z172,Z172⟩,⟨(R u84 Z1028 84),(R (R Z5609 u39 39) u103 103),(R u84 Z1028 84),(R u84 Z1028 84)⟩,(R Z1761 u97 97),(R Z2757 u56 56)⟩,⟨⟨Z329,(R (R Z4994 u39 39) u103 103),Z329,Z329⟩,⟨Z1190,(R (R Z5763 u39 39) u103 103),Z1190,Z1190⟩,Z1972,(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨Z489,(R (R Z5161 u56 56) u120 120),Z489,Z489⟩,⟨Z1357,(R (R Z6925 u44 44) u108 108),Z1357,Z1357⟩,(R u45 Z2297 45),Z3536⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5444,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1486 93),(R (R Z7445 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,Z2522,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3881,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z767,(R (R (R (R Z5484 u39 39) u56 56) u103 103) u120 120),Z767,Z767⟩,⟨(R u93 Z1532 93),Z7567,(R u93 Z1532 93),(R u93 Z1532 93)⟩,Z2575⟩,⟨⟨(R u65 Z226 65),(R (R Z4872 u56 56) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1082 93),(R (R Z5659 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z1828,(R u113 Z2928 113)⟩,⟨⟨Z366,Z5041,Z366,Z366⟩,⟨Z1235,(R (R Z5827 u39 39) u103 103),Z1235,Z1235⟩,(R Z2082 u120 120),(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨Z512,Z5234,Z512,Z512⟩,⟨Z1396,(R (R Z7078 u16 16) u80 80),Z1396,Z1396⟩,(R u62 (R u45 Z2335 45) 62),Z3619⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4755,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z926,(R (R Z5528 u56 56) u120 120),Z926,Z926⟩,⟨(R u93 Z1582 93),(R (R Z7748 u44 44) u108 108),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2617 113)⟩,⟨⟨Z276,Z4920,Z276,Z276⟩,⟨Z1119,Z5687,Z1119,Z1119⟩,(R Z1868 u108 108),(R u124 Z2988 124)⟩,⟨⟨(R Z400 u80 80),Z5095,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1307,(R (R Z6772 u44 44) u108 108),Z1307,Z1307⟩,Z2170,Z3397⟩,⟨⟨Z547,Z5270,Z547,Z547⟩,⟨Z1440,Z7335,Z1440,Z1440⟩,(R u45 Z2394 45),Z3715⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4801,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z979,(R (R Z5568 u56 56) u120 120),Z979,Z979⟩,Z1712,(R u113 Z2713 113)⟩,⟨⟨Z295,Z4967,Z295,Z295⟩,⟨Z1148,(R (R Z5731 u39 39) u103 103),Z1148,Z1148⟩,Z1948,(R u124 Z3033 124)⟩,⟨⟨Z459,Z5129,Z459,Z459⟩,⟨Z1343,Z6834,Z1343,Z1343⟩,Z2229,Z3489⟩,⟨⟨Z567,(R (R Z5309 u56 56) u120 120),Z567,Z567⟩,⟨(R u84 Z1456 84),(R (R (R (R Z7416 u16 16) u44 44) u80 80) u108 108),(R u84 Z1456 84),(R u84 Z1456 84)⟩,(R u128 Z2469 128),Z3773⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4838,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1032 84),(R (R Z5617 u39 39) u103 103),(R u84 Z1032 84),(R u84 Z1032 84)⟩,Z1773,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨Z340,(R (R Z5004 u39 39) u103 103),Z340,Z340⟩,⟨Z1196,(R (R Z5775 u56 56) u120 120),Z1196,Z1196⟩,Z1976,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨Z496,(R (R Z5171 u39 39) u103 103),Z496,Z496⟩,⟨Z1363,(R (R (R (R Z6939 u16 16) u44 44) u80 80) u108 108),Z1363,Z1363⟩,(R u45 Z2303 45),Z3559⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5448,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R (R (R Z7454 u16 16) u44 44) u80 80) u108 108),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R u49 Z2527 49),Z3852⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3886,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z773 u77 77) u80 80),Z5493,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u29 Z1554 29),(R (R Z7645 u44 44) u108 108),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2586 49)⟩,⟨⟨(R u65 Z239 65),(R (R Z4882 u39 39) u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1095,Z5667,Z1095,Z1095⟩,Z1837,(R Z2942 u125 125)⟩,⟨⟨(R Z377 u16 16),Z5061,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u84 Z1244 84),Z5842,(R u84 Z1244 84),(R u84 Z1244 84)⟩,(R u109 Z2110 109),Z3323⟩,⟨⟨Z522,(R (R Z5243 u56 56) u120 120),Z522,Z522⟩,⟨Z1406,(R (R Z7190 u16 16) u80 80),Z1406,Z1406⟩,(R u62 (R u45 Z2339 45) 62),Z3639⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4767,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z936,(R (R Z5538 u56 56) u120 120),Z936,Z936⟩,⟨(R u93 Z1593 93),(R (R Z7769 u44 44) u108 108),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R (R Z2652 u20 20) u60 60)⟩,⟨⟨Z283,(R (R Z4933 u56 56) u120 120),Z283,Z283⟩,⟨Z1132,Z5697,Z1132,Z1132⟩,(R u45 Z1880 45),Z3011⟩,⟨⟨(R Z404 u80 80),Z5103,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1321,(R (R Z6783 u16 16) u80 80),Z1321,Z1321⟩,Z2182,Z3434⟩,⟨⟨Z554,Z5279,Z554,Z554⟩,⟨(R u84 Z1444 84),(R (R Z7363 u44 44) u108 108),(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u109 Z2411 109),Z3735⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4809 u56 56) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1018 84),(R (R Z5590 u39 39) u103 103),(R u84 Z1018 84),(R u84 Z1018 84)⟩,Z1750,(R u113 Z2726 113)⟩,⟨⟨Z299,(R (R Z4975 u56 56) u120 120),Z299,Z299⟩,⟨Z1154,(R (R Z5739 u56 56) u120 120),Z1154,Z1154⟩,Z1960,Z3038⟩,⟨⟨Z472,(R (R Z5140 u39 39) u103 103),Z472,Z472⟩,⟨Z1349,(R (R Z6863 u44 44) u108 108),Z1349,Z1349⟩,Z2233,Z3503⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z5430,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u29 Z1468 29),(R (R (R (R Z7427 u16 16) u44 44) u80 80) u108 108),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3799⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4842,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1037 84),(R (R Z5625 u39 39) u103 103),(R u84 Z1037 84),(R u84 Z1037 84)⟩,Z1811,Z2802⟩,⟨⟨(R Z349 u103 103),Z5011,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1200,(R (R (R (R Z5792 u39 39) u56 56) u103 103) u120 120),Z1200,Z1200⟩,Z2045,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨Z500,(R (R Z5179 u56 56) u120 120),Z500,Z500⟩,⟨Z1375,Z6974,Z1375,Z1375⟩,(R u109 Z2314 109),Z3575⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R (R Z5460 u56 56) u120 120),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u29 Z1503 29),(R (R Z7462 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2532 49),Z3857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4739,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z906 u17 17) u20 20),Z5512,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R u29 Z1564 29),Z7662,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2602 113)⟩,⟨⟨Z256,Z4906,Z256,Z256⟩,⟨Z1105,Z5673,Z1105,Z1105⟩,Z1850,(R u62 Z2963 62)⟩,⟨⟨Z382,Z5072,Z382,Z382⟩,⟨(R Z1278 u17 17),(R (R Z6716 u16 16) u80 80),(R Z1278 u17 17),(R Z1278 u17 17)⟩,(R u109 Z2122 109),Z3339⟩,⟨⟨Z536,Z5249,Z536,Z536⟩,⟨Z1410,(R (R Z7196 u16 16) u80 80),Z1410,Z1410⟩,(R u109 Z2360 109),Z3668⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4772,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z959 u17 17) u20 20),(R (R Z5555 u56 56) u120 120),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1606,(R (R Z7798 u44 44) u108 108),Z1606,Z1606⟩,(R u124 (R u84 Z2663 84) 124)⟩,⟨⟨Z287,Z4955,Z287,Z287⟩,⟨Z1139,Z5712,Z1139,Z1139⟩,(R u109 Z1917 109),(R Z3020 u60 60)⟩,⟨⟨(R u1 Z420 1),Z5114,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1328,(R (R Z6787 u16 16) u80 80),Z1328,Z1328⟩,(R Z2186 u108 108),Z3456⟩,⟨⟨Z558,(R (R Z5286 u39 39) u103 103),Z558,Z558⟩,⟨(R u124 (R u84 Z1448 84) 124),(R (R Z7400 u16 16) u80 80),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,(R u109 Z2424 109),Z3760⟩⟩,⟨⟨⟨Z141,Z4819,Z141,Z141⟩,⟨(R u84 Z1023 84),(R (R Z5600 u39 39) u103 103),(R u84 Z1023 84),(R u84 Z1023 84)⟩,Z1755,(R u62 Z2743 62)⟩,⟨⟨Z308,(R (R Z4983 u39 39) u103 103),Z308,Z308⟩,⟨Z1167,(R (R Z5757 u56 56) u120 120),Z1167,Z1167⟩,Z1966,(R u128 (R u124 Z3079 124) 128)⟩,⟨⟨Z478,(R (R Z5149 u39 39) u103 103),Z478,Z478⟩,⟨Z1353,(R (R Z6886 u16 16) u80 80),Z1353,Z1353⟩,(R Z2237 u108 108),Z3524⟩,⟨⟨Z593,(R (R Z5435 u39 39) u103 103),Z593,Z593⟩,⟨(R u29 Z1474 29),(R (R Z7435 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2511 113),Z3821⟩⟩,⟨⟨⟨Z185,(R (R Z4851 u39 39) u103 103),Z185,Z185⟩,⟨(R u84 Z1041 84),(R (R Z5634 u56 56) u120 120),(R u84 Z1041 84),(R u84 Z1041 84)⟩,(R Z1815 u97 97),Z2831⟩,⟨⟨Z353,(R (R Z5017 u56 56) u120 120),Z353,Z353⟩,⟨Z1209,Z5801,Z1209,Z1209⟩,Z2067,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z504,(R (R Z5214 u39 39) u103 103),Z504,Z504⟩,⟨Z1382,(R (R Z7017 u44 44) u108 108),Z1382,Z1382⟩,(R u109 Z2322 109),Z3591⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z5472,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R (R (R Z7468 u16 16) u44 44) u80 80) u108 108),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u113 Z2552 113),Z3873⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27147 ok27147)
