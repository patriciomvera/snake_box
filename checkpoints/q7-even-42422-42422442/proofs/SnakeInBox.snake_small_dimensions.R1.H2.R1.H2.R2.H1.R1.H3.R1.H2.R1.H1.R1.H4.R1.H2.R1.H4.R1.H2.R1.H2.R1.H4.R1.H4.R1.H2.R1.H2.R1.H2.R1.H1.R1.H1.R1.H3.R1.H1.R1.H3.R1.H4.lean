import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s16385 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954863182198439990) (lf 57349) (lf 57349)) (lf 864792845361676440) (lf 7315693605) (lf 878288798956634136)) (node (node (lf 149536802742280) (lf 140746616209416) (lf 149536802742280) (lf 149536802742280)) (lf 1630279) (lf 132507057823917) (lf 13423370312)) (node (node (lf 303139) (lf 135253218738246) (lf 303139) (lf 303139)) (lf 7584096329) (lf 70927023792239) (lf 9664708624)) (node (lf 26941189365777) (lf 977398781112287384) (lf 3162439) (lf 1008911880922333248))) (node (node (node (lf 4764803079) (lf 123158187999296) (lf 4764803079) (lf 4764803079)) (lf 4362592311) (lf 7047274535) (lf 10940039198)) (node (node (lf 30238650343447) (lf 130851950936086) (lf 30238650343447) (lf 30238650343447)) (lf 5973286983) (lf 7584211053) (lf 14362894422)) (node (node (lf 10847144912193109418018) (lf 7969822193439333613606) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 12544308438262711230546) (lf 3178761) (lf 8855392002071987912728)) (node (lf 16308953267) (lf 6510338079) (lf 3359067) (lf 819749698637578284))) (node (node (node (lf 9740205138888510980100) (lf 16107044940) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1581121) (lf 1908841) (lf 1080958479508570156)) (node (node (lf 118209782210711) (lf 101166210285606) (lf 118209782210711) (lf 118209782210711)) (lf 110514274869385) (lf 140753663525096) (lf 8855148803294062952464)) (node (node (lf 128104447402121) (lf 1071965570347876400) (lf 128104447402121) (lf 128104447402121)) (lf 122610110881991) (lf 3178789) (lf 8264925058224903012382)) (node (lf 93696104730989123407855638) (lf 12987084341976450695256) (lf 3309929) (lf 105564793733166))) (node (node (node (lf 900812294652559497) (lf 16107159664) (lf 900812294652559497) (lf 900812294652559497)) (lf 614467) (lf 7449976939) (lf 98966986276916)) (node (node (lf 12416393367) (lf 17180917808) (lf 12416393367) (lf 12416393367)) (lf 7315497035) (lf 69826975162455) (lf 7822284257551779889168)) (node (node (lf 1417261) (lf 8707836088069808390212) (lf 1417261) (lf 1417261)) (lf 53332287332377) (lf 3391797) (lf 8265105202209998159902)) (node (lf 9076653868811560468630) (lf 1876163) (lf 3219847) (lf 8264961099116549947444)))) (node (node (node (node (lf 548883) (lf 963870384271835190) (lf 548883) (lf 548883)) (lf 1007677) (lf 16443580645) (lf 83567984533528)) (node (node (lf 1466515) (lf 7969822176946659196936) (lf 1466515) (lf 1466515)) (lf 12027736550504384708614) (lf 1957999) (lf 123151745384515)) (node (node (lf 1400995) (lf 130856380121176) (lf 1400995) (lf 1400995)) (lf 1513271052548505616) (lf 2105473) (lf 11275534360)) (node (lf 62125695688721) (lf 761939) (lf 3375437) (lf 13423149128))) (node (node (node (lf 1122439) (lf 954873077803089992) (lf 1122439) (lf 1122439)) (lf 4228309023) (lf 7986798631) (lf 95668787241006)) (node (node (lf 84023517546404981246148614) (lf 1062931982679670806) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 57729259986953) (lf 7584194665) (lf 16107462768)) (node (node (lf 127005338443943) (lf 882806686598234160) (lf 127005338443943) (lf 127005338443943)) (lf 16443416787) (lf 3457297) (lf 117657945423896)) (node (lf 11363716799950966136882) (lf 15101321431) (lf 3539291) (lf 954857684640301100))) (node (node (node (lf 84122371432583) (lf 123159530176596) (lf 84122371432583) (lf 84122371432583)) (lf 11806492703664705601592) (lf 1621357445551800392) (lf 819750800632234030)) (node (node (lf 7896026202252887867526) (lf 130853024677926) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 128107668906181) (lf 16443662547) (lf 92368641032208)) (node (node (lf 128105521160329) (lf 7969876246530466807864) (lf 128105521160329) (lf 128105521160329)) (lf 8191327264458147414166) (lf 3309861) (lf 98966650126366)) (node (lf 105015777091735) (lf 140752589668568) (lf 3244399) (lf 11677564974))) (node (node (node (lf 11745239175) (lf 101163324604464) (lf 11745239175) (lf 11745239175)) (lf 1663171) (lf 16040943787) (lf 12214362166)) (node (node (lf 12416393353) (lf 129754720993336) (lf 12416393353) (lf 12416393353)) (lf 1663175) (lf 135805928259798) (lf 8855337954478412857360)) (node (node (lf 15906218149) (lf 8560262136579375169606) (lf 15906218149) (lf 15906218149)) (lf 123709622509781) (lf 3391803) (lf 123155906297886)) (node (lf 35737953558553) (lf 1892547) (lf 3408255) (lf 900818889976905780)))) (node (node (node (node (lf 1335443) (lf 109964048269376) (lf 1335443) (lf 1335443)) (lf 1564851) (lf 15906676933) (lf 89620399243288)) (node (node (lf 1745043) (lf 9076680864566774104072) (lf 1745043) (lf 1745043)) (lf 118210990497927) (lf 132507192090799) (lf 1597516)) (node (node (lf 10773348923200854310916) (lf 135255500439656) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 16309199059) (lf 70926084087873) (lf 95667712540696)) (node (lf 62126769446929) (lf 1728715) (lf 3375445) (lf 14362673238))) (node (node (node (lf 1237127) (lf 117661166649416) (lf 1237127) (lf 1237127)) (lf 8523341855) (lf 15638257863) (lf 123156577935456)) (node (node (lf 100615985504407) (lf 8781713111068560949270) (lf 100615985504407) (lf 100615985504407)) (lf 48933166948361) (lf 7584161841) (lf 131954482593904)) (node (node (lf 8486285992611741450374) (lf 1062950674377408560) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1098997070630109380) (lf 3424537) (lf 6420241643651337650206)) (node (lf 12416622757) (lf 14967038111) (lf 3440993) (lf 123156845821996))) (node (node (node (lf 92919001391241) (lf 123159664394326) (lf 92919001391241) (lf 92919001391241)) (lf 141300197744825) (lf 132506789388489) (lf 11678277678)) (node (node (lf 48929945346057) (lf 13153894448) (lf 48929945346057) (lf 48929945346057)) (lf 1044953874296258756) (lf 13724904574675183108148) (lf 94567664025616)) (node (node (lf 1044936279962468488) (lf 9445705844422462865464) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 9076798001593970114710) (lf 3326247) (lf 819742002056183838)) (node (lf 105015642742935) (lf 876645) (lf 3277173) (lf 8265105211006091182126))) (node (node (node (lf 1433745) (lf 9127198728) (lf 1433745) (lf 1433745)) (lf 97926681115943860034904130) (lf 62129722466349) (lf 1080971125838446656)) (node (node (lf 972878684850667656) (lf 108864805060676) (lf 972878684850667656) (lf 972878684850667656)) (lf 1958111) (lf 135805122822326) (lf 9664299024)) (node (node (lf 11142112670088899674150) (lf 9003083094431732973676) (lf 11142112670088899674150) (lf 11142112670088899674150)) (lf 123709622509721) (lf 3408193) (lf 10604232734)) (node (lf 106115288719529) (lf 1925283) (lf 3539327) (lf 123157382692916)))) (node (node (node (node (lf 4630585349) (lf 105561572606016) (lf 4630585349) (lf 4630585349)) (lf 4362575925) (lf 15369543845) (lf 900827138461597726)) (node (node (lf 1745077) (lf 9076689871766028861448) (lf 1745077) (lf 1745077)) (lf 1646665) (lf 16040943791) (lf 14227767363)) (node (node (lf 1026915284316102818) (lf 135256305746036) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 1744981) (lf 141303352131776) (lf 105563317338136)) (node (lf 7717953587) (lf 6241820749) (lf 3490135) (lf 7895990184446622285868))) (node (node (node (lf 13355901063) (lf 963886874261880908) (lf 13355901063) (lf 13355901063)) (lf 12819292335) (lf 16040911015) (lf 11275624574)) (node (node (lf 118209782161559) (lf 118758262374436) (lf 118209782161559) (lf 118209782161559)) (lf 7047028745) (lf 141303419347177) (lf 6641512492847125954576)) (node (node (lf 92919941079177) (lf 1062957271447273520) (lf 92919941079177) (lf 92919941079177)) (lf 65426915254295) (lf 3440927) (lf 8855211861385427648542)) (node (lf 1499191) (lf 8657838175) (lf 3309923) (lf 98967723868206))) (node (node (node (lf 756688309946753158) (lf 14362329174) (lf 756688309946753158) (lf 756688309946753158)) (lf 17181450430) (lf 1080992019110461608) (lf 98961147322420)) (node (node (lf 1261056275853262856) (lf 15838576688) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 1044953874296242312) (lf 16443547829) (lf 810727106220032016)) (node (node (lf 11745468587) (lf 8707755023276515573828) (lf 11745468587) (lf 11745468587)) (lf 53332287348809) (lf 3408175) (lf 109961766567966)) (node (lf 9076653869361651925158) (lf 106994141370981130044981282) (lf 3309943) (lf 1008901982499110958))) (node (node (node (lf 1433759) (lf 118756383326216) (lf 1433759) (lf 1433759)) (lf 116561655931074) (lf 13429734148748914294828) (lf 105564056043584)) (node (node (lf 10551960982613777399830) (lf 140750642741316) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 5167980561) (lf 17181868268) (lf 117657408552976)) (node (lf 16040452267) (lf 119311307448473) (lf 3522881) (lf 1008905283852566580)) (node (lf 101716973658265) (lf 7852597349) (lf 10939924496) (lf 8265006136212335362102))))) (node (node (node (node (node (lf 548869) (lf 12214435894) (lf 548869) (lf 548869)) (lf 516157) (lf 7852564517) (lf 92369916723224)) (node (node (lf 1187977) (lf 7305658325498614562824) (lf 1187977) (lf 1187977)) (lf 12027664485213765386246) (lf 16175177901) (lf 109964250038344)) (node (node (lf 319523) (lf 140750776959046) (lf 319523) (lf 319523)) (lf 6510157841) (lf 115457138711704186634616894) (lf 8264852997332330070040)) (node (lf 62125695688749) (lf 1008925627905540248) (lf 3211591) (lf 12886278208))) (node (node (node (lf 2617434119) (lf 131954281152576) (lf 2617434119) (lf 2617434119)) (lf 4362592303) (lf 7986864231) (lf 10603749406)) (node (node (lf 47830836387863) (lf 135249997512726) (lf 47830836387863) (lf 47830836387863)) (lf 7047028807) (lf 7584211049) (lf 15033720928)) (node (node (lf 10847144907794593103878) (lf 7969876236634862157862) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 119311307530437) (lf 3211529) (lf 116558433779736)) (node (lf 8929043885775664726162) (lf 8523604055) (lf 3391835) (lf 900814488574951468))) (node (node (node (lf 9740205143286557491204) (lf 131949851967564) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 70922862534705) (lf 13282160193960349040712) (lf 11544059948)) (node (node (lf 6715326495144419672198) (lf 107763280150566) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 128107668906183) (lf 7986913395) (lf 86871082516496)) (node (node (lf 101716168319113) (lf 1062977062656868400) (lf 101716168319113) (lf 101716168319113)) (lf 135804250415303) (lf 3195173) (lf 8855220868584682405918)) (node (lf 101717107957927) (lf 141302345490649) (lf 3342697) (lf 864786794422992942))) (node (node (node (lf 1417361) (lf 10067337238) (lf 1417361) (lf 1417361)) (lf 680003) (lf 16040960235) (lf 900827140072210486)) (node (node (lf 101715094462601) (lf 107764488110136) (lf 101715094462601) (lf 101715094462601)) (lf 7315497029) (lf 69826975031351) (lf 105562780467216)) (node (node (lf 59926672416805) (lf 8781623064364780814404) (lf 59926672416805) (lf 59926672416805)) (lf 48933972287513) (lf 3424565) (lf 8855401012569777553438)) (node (lf 1515577) (lf 1876131) (lf 3416479) (lf 100067638165556)))) (node (node (node (node (lf 1204359) (lf 123157516910646) (lf 1204359) (lf 1204359)) (lf 516123) (lf 15638241477) (lf 10939990040)) (node (node (lf 1728659) (lf 7305793433487435923464) (lf 1728659) (lf 1728659)) (lf 14430052551) (lf 69826572574767) (lf 131952334995532)) (node (node (lf 1466531) (lf 134154915053656) (lf 1466531) (lf 1466531)) (lf 5839167571) (lf 70927023743073) (lf 7895981166252251250712)) (node (lf 35737416605713) (lf 104576584825608356753915930) (lf 3178833) (lf 1376332))) (node (node (node (lf 10134560903) (lf 1080973869248512072) (lf 10134560903) (lf 10134560903)) (lf 8523341879) (lf 6912794663) (lf 105564391891008)) (node (node (lf 84023517546408279781031942) (lf 1071939182068629526) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 5973286981) (lf 62129722695729) (lf 16107044931)) (node (node (lf 100616656707719) (lf 891813885987192880) (lf 100616656707719) (lf 100616656707719)) (lf 14564368581) (lf 3162391) (lf 123155503644696)) (node (lf 12148170917) (lf 1843423) (lf 3318163) (lf 11543347244))) (node (node (node (lf 92918464454791) (lf 131955623329876) (lf 92918464454791) (lf 92918464454791)) (lf 11806492703664705601584) (lf 1621357445551784008) (lf 864786796906020910)) (node (node (lf 7896026205551489900678) (lf 135251071254566) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 119310502109321) (lf 16443662515) (lf 1008898685172187152)) (node (node (lf 828755251310133384) (lf 8560172056890246201400) (lf 828755251310133384) (lf 828755251310133384)) (lf 9076798002144061571222) (lf 3162407) (lf 819741998700740638)) (node (lf 135802505339063) (lf 17181712606) (lf 3285391) (lf 95665967956014))) (node (node (node (lf 1187975) (lf 6124994647185017716744) (lf 1187975) (lf 1187975)) (lf 1728707) (lf 1071986469458493610) (lf 13087719478)) (node (node (lf 14563877001) (lf 130854232637496) (lf 14563877001) (lf 14563877001)) (lf 1958091) (lf 135805928259766) (lf 109960827043856)) (node (node (lf 129753983303844) (lf 9445705852119044259910) (lf 129753983303844) (lf 129753983303844)) (lf 119311441764553) (lf 3506491) (lf 1008893186406088734)) (node (lf 35737953542169) (lf 1892515) (lf 3441023) (lf 12080218164)))) (node (node (node (node (lf 1597587) (lf 954868679756578880) (lf 1597587) (lf 1597587)) (lf 1564843) (lf 15906676901) (lf 107212585287704)) (node (node (lf 1482905) (lf 7969885227341442498568) (lf 1482905) (lf 1482905)) (lf 15503909063) (lf 16175194343) (lf 963886874261880899)) (node (node (lf 10773348927598900822020) (lf 135255768875116) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 16309215443) (lf 17248952545) (lf 98966247473176)) (node (lf 11216124826914795126800) (lf 14899888330) (lf 3391829) (lf 15033761888))) (node (node (node (lf 1368199) (lf 123158724870216) (lf 1368199) (lf 1368199)) (lf 12953575607) (lf 15638257831) (lf 131952670957680)) (node (node (lf 118208171548823) (lf 9445840933719586553878) (lf 118208171548823) (lf 118208171548823)) (lf 57729259970569) (lf 132507192107241) (lf 1335422)) (node (node (lf 8486322021408760414342) (lf 1071957873766367280) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1761367) (lf 3490073) (lf 7084324430306089467934)) (node (lf 16443187381) (lf 1826975) (lf 3490145) (lf 131952938975276))) (node (node (node (lf 110511187435657) (lf 1008923972731666518) (lf 110511187435657) (lf 110511187435657)) (lf 12953567416) (lf 132506789388457) (lf 13087653934)) (node (node (lf 48932092846103) (lf 13288128560) (lf 48932092846103) (lf 48932092846103)) (lf 972888033719779464) (lf 16443662549) (lf 95667175669776)) (node (node (lf 1044936279962452104) (lf 8781695115361749106744) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 1777753) (lf 3375405) (lf 8855301933377975222302)) (node (lf 135802505322663) (lf 942183) (lf 3162487) (lf 117659421818926))) (node (node (node (lf 11745353863) (lf 101164197019656) (lf 11745353863) (lf 11745353863)) (lf 97926681079912863791333380) (lf 59930162339885) (lf 12886237248)) (node (node (lf 253979) (lf 118760409858116) (lf 253979) (lf 253979)) (lf 130856783528134) (lf 1040507) (lf 79173293539344)) (node (lf 91277957943850287122169894) (lf 119311441666201) (lf 3440961) (lf 11544100908)) (node (lf 106115288719513) (lf 1990851) (lf 684626312694005776) (lf 1008905281033994292)))) (node (node (node (node (lf 4630814725) (lf 116561118134336) (lf 4630814725) (lf 4630814725)) (lf 4362575917) (lf 1892455) (lf 86866519416862)) (node (node (lf 116560313385106) (lf 8560262102494514708488) (lf 116560313385106) (lf 116560313385106)) (lf 4899528773) (lf 16040911023) (lf 14228676692)) (node (node (lf 1026919682362613922) (lf 828752495148138532) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 64327403610181) (lf 3187075) (lf 109961363914776)) (node (lf 12282405043) (lf 1826911) (lf 3539287) (lf 8264952087519248678956))) (node (node (node (lf 13356032135) (lf 14227767372) (lf 13356032135) (lf 13356032135)) (lf 12819292319) (lf 16577781959) (lf 864785697394393132)) (node (node (lf 118208171532435) (lf 130852890460196) (lf 118208171532435) (lf 118208171532435)) (lf 57730333745161) (lf 1153054011731837160) (lf 83572547584016)) (node (node (lf 128104447402149) (lf 1071964470836232240) (lf 128104447402149) (lf 128104447402149)) (lf 103366625961301253300994070) (lf 3473695) (lf 94568603549726)) (node (lf 31339772698647) (lf 6510321753) (lf 3178857) (lf 100067235512366))) (node (node (node (lf 900803498022609030) (lf 131956428636256) (lf 900803498022609030) (lf 900803498022609030)) (lf 17181450424) (lf 1049465172316979368) (lf 954862082686738484)) (node (node (lf 1261056277933662230) (lf 15972810800) (lf 1261056277933662230) (lf 1261056277933662230)) (lf 1663051) (lf 16443416757) (lf 7379517363785671557136)) (node (node (lf 15772000427) (lf 9076689904751377694788) (lf 15772000427) (lf 15772000427)) (lf 53332287348761) (lf 3457327) (lf 954849988058906654)) (node (lf 9076653869361651925142) (lf 1892581) (lf 3342711) (lf 131953073193006))) (node (node (node (lf 95668115996806) (lf 127552476479496) (lf 95668115996806) (lf 95668115996806)) (lf 125357748953282) (lf 16175177963) (lf 107215269642304)) (node (node (lf 1288081174635470874) (lf 118760544075846) (lf 1288081174635470874) (lf 1288081174635470874)) (lf 7584096333) (lf 2097396) (lf 123154966773776)) (node (lf 16040452263) (lf 123709622395033) (lf 3547567) (lf 12080971828)) (node (lf 106115288604825) (lf 7047258181) (lf 9664225296) (lf 105565330604086))))) (node (node (node (node (node (lf 155655) (lf 8265105215404137693238) (lf 155655) (lf 155655)) (lf 499755) (lf 6778560549) (lf 783715955561054232)) (node (node (lf 1204243) (lf 1071931485487235080) (lf 1204243) (lf 1204243)) (lf 12027736542807803314182) (lf 15906676909) (lf 116559171977292)) (node (node (lf 1351843) (lf 127557845188696) (lf 1351843) (lf 1351843)) (lf 7583899665) (lf 115457138711704186097745982) (lf 86871619387416)) (node (lf 35737416622097) (lf 1008925627771322520) (lf 3293511) (lf 109962437689416))) (node (node (node (lf 4764917767) (lf 1080969472141819968) (lf 4764917767) (lf 4764917767)) (lf 4362592287) (lf 7449927751) (lf 13087522846)) (node (node (lf 47832447000599) (lf 140747555733526) (lf 47832447000599) (lf 47832447000599)) (lf 4899528713) (lf 62129856913457) (lf 15033172035)) (node (node (lf 10847144912192639614982) (lf 8707908129171172032550) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 14564368595) (lf 3293449) (lf 954846692342661144)) (node (lf 1482805) (lf 6376054815) (lf 3440987) (lf 8265042159511796252716))) (node (node (node (lf 9740205143287027277830) (lf 1032268) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 11806208975238779568176) (lf 13282160193960349040712) (lf 13087637548)) (node (node (lf 7895918115861830975622) (lf 108862791794726) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 119310502125705) (lf 7986896979) (lf 711647914417700880)) (node (node (lf 128105521160357) (lf 1071984262045827120) (lf 128105521160357) (lf 128105521160357)) (lf 119311441649815) (lf 3227941) (lf 95668115193886)) (node (lf 135802102669491) (lf 140752589668568) (lf 3195245) (lf 109962840309806))) (node (node (node (lf 1409168) (lf 13154345028) (lf 1409168) (lf 1409168)) (lf 1614019) (lf 15906726091) (lf 954863182198366262)) (node (node (lf 119307280507017) (lf 108863999754296) (lf 119307280507017) (lf 119307280507017)) (lf 12249124504285601153092) (lf 13798700558169410289718) (lf 900799095412162576)) (node (node (lf 11068532865974057410602) (lf 9445705851019532632132) (lf 11068532865974057410602) (lf 11068532865974057410602)) (lf 53332287234073) (lf 3424567) (lf 117658348077086)) (node (lf 35737953558581) (lf 1925351) (lf 3359103) (lf 105565196386356)))) (node (node (node (node (lf 1335431) (lf 1008906380545622070) (lf 1335431) (lf 1335431)) (lf 1007679) (lf 15638241445) (lf 10201096216)) (node (node (lf 1253523) (lf 7969876220142187741192) (lf 1253523) (lf 1253523)) (lf 15503794375) (lf 13503521126143666995246) (lf 131954482479180)) (node (node (lf 1351717) (lf 135254426697816) (lf 1351717) (lf 1351717)) (lf 102158438002440724053245970) (lf 70927023743041) (lf 94568200896536)) (node (lf 62126769446957) (lf 1827027) (lf 3211601) (lf 14228455508))) (node (node (node (lf 11208302727) (lf 13422395464) (lf 11208302727) (lf 11208302727)) (lf 4228243487) (lf 16040927463) (lf 11275624524)) (node (node (lf 100615582834835) (lf 7969822184643240591382) (lf 100615582834835) (lf 100615582834835)) (lf 7047028805) (lf 8657969261) (lf 16107724912)) (node (node (lf 127004935774343) (lf 972878680487821360) (lf 127004935774343) (lf 127004935774343)) (lf 16443449557) (lf 3326231) (lf 131951596797976)) (node (lf 134702322573477) (lf 15101321375) (lf 3375457) (lf 116559775957036))) (node (node (node (lf 92919001325703) (lf 14228111444) (lf 92919001325703) (lf 92919001325703)) (lf 11806492703664705568816) (lf 132506789404873) (lf 900827139535339566)) (node (node (lf 1253401) (lf 140748629475366) (lf 1253401) (lf 1253401)) (lf 128106595131529) (lf 16577880275) (lf 11275468816)) (node (node (lf 1044936279962468516) (lf 8560262128882793775160) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 9076770979996205891734) (lf 3211559) (lf 8264961087021922041886)) (node (lf 101717107859607) (lf 17181712600) (lf 3342703) (lf 8855392014166615818286))) (node (node (node (lf 11745353873) (lf 7305586267904576503816) (lf 11745353873) (lf 11745353873)) (lf 46734412161093) (lf 1941613) (lf 100066497904694)) (node (node (lf 14564139161) (lf 135252279214136) (lf 14564139161) (lf 14564139161)) (lf 1827015) (lf 135805928128694) (lf 954842291477512208)) (node (node (lf 1433647) (lf 8707908146763358076998) (lf 1433647) (lf 1433647)) (lf 119311441764505) (lf 3350935) (lf 131951999451166)) (node (lf 106115288719541) (lf 1990891) (lf 3473791) (lf 98964502839348)))) (node (node (node (node (lf 106663500726406) (lf 1080969471202000960) (lf 106663500726406) (lf 106663500726406)) (lf 1466539) (lf 16443547845) (lf 92369916772382)) (node (node (lf 1745049) (lf 8560181037701221892104) (lf 1745049) (lf 1745049)) (lf 14430036103) (lf 132507192058031) (lf 1008922871206674499)) (node (node (lf 99517413531813) (lf 135255903092846) (lf 99517413531813) (lf 99517413531813)) (lf 14430134419) (lf 17248952513) (lf 8264961083723387158552)) (node (lf 1466419) (lf 6510321749) (lf 3424597) (lf 16107503728))) (node (node (node (lf 1630343) (lf 131954818023496) (lf 1630343) (lf 1630343)) (lf 12953575599) (lf 16577847527) (lf 1376419)) (node (node (lf 100615582834823) (lf 11006246948) (lf 100615582834823) (lf 100615582834823)) (lf 7047159881) (lf 141303419363565) (lf 1032259)) (node (node (lf 8486322024707295297670) (lf 972885277557686320) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 65426915254343) (lf 3359007) (lf 774706002426953758)) (node (lf 16443154597) (lf 1843297) (lf 3514795) (lf 11543756844))) (node (node (node (lf 110512261177481) (lf 131955757547606) (lf 110512261177481) (lf 110512261177481)) (lf 140750441922744) (lf 132506789159081) (lf 95668451393582)) (node (node (lf 48932092846089) (lf 14496235568) (lf 48932092846089) (lf 48932092846089)) (lf 1044945627757707400) (lf 16443662517) (lf 783705508455759888)) (node (node (lf 1400875) (lf 8781713129760258621496) (lf 1400875) (lf 1400875)) (lf 53332287348821) (lf 3391789) (lf 105563719991326)) (node (lf 135801968320663) (lf 843843) (lf 3228023) (lf 8855446057362144362542))) (node (node (node (lf 1302663) (lf 107761266884616) (lf 1302663) (lf 1302663)) (lf 97926681115941660810297348) (lf 13429734148749317144652) (lf 12885450816)) (node (node (lf 1302559) (lf 127556503011396) (lf 1302559) (lf 1302559)) (lf 6510190665) (lf 17248985325) (lf 116557896908816)) (node (lf 11142328850567662002218) (lf 123709622493385) (lf 3473729) (lf 1008901985317683246)) (node (lf 101717107875993) (lf 1990819) (lf 107212048007184) (lf 131953475846196)))) (node (node (node (node (lf 1543577607) (lf 117660629778496) (lf 1543577607) (lf 1543577607)) (lf 4094074925) (lf 7449944167) (lf 954849988058832926)) (node (node (lf 1237015) (lf 108861718052886) (lf 1237015) (lf 1237015)) (lf 57729259987013) (lf 1080995317913796782) (lf 14362001443)) (node (node (lf 1026919682631049378) (lf 8781713118765142343716) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 102762974726248130400632900) (lf 3449251) (lf 954846689524023320)) (node (lf 12148170899) (lf 6510338135) (lf 3178841) (lf 98967589650476))) (node (node (node (lf 1122313) (lf 14362001484) (lf 1122313) (lf 1122313)) (lf 12819226783) (lf 16577781927) (lf 900827139401121836)) (node (node (lf 100615985488007) (lf 135250937036836) (lf 100615985488007) (lf 100615985488007)) (lf 119310502125765) (lf 132507124990184) (lf 6420178585559972954128)) (node (node (lf 101716168335497) (lf 1044943972181000240) (lf 101716168335497) (lf 101716168335497)) (lf 103367511432038939215151126) (lf 3490079) (lf 774706005782396958)) (node (lf 65424767508519) (lf 8657838173) (lf 3211625) (lf 819750798149206062))) (node (node (node (lf 900812294115631238) (lf 1080987064327864416) (lf 900812294115631238) (lf 900812294115631238)) (lf 565315) (lf 1080992019110232232) (lf 12080930868)) (node (node (lf 1261056277933662216) (lf 16375513136) (lf 1261056277933662216) (lf 1261056277933662216)) (lf 7181279307) (lf 1103514964915290292) (lf 8264961079325340647440)) (node (node (lf 15772016811) (lf 9445624786226239815748) (lf 15772016811) (lf 15772016811)) (lf 48934106505241) (lf 3178801) (lf 10603823134)) (node (lf 9076626847213796245654) (lf 1925349) (lf 3449251) (lf 1080959576537169966))) (node (node (node (lf 1187857) (lf 130851011411976) (lf 1187857) (lf 1187857)) (lf 1026937276696404162) (lf 132507057873069) (lf 1008916278633300040)) (node (node (lf 12819095703) (lf 127556637229126) (lf 12819095703) (lf 12819095703)) (lf 6510190609) (lf 2097388) (lf 131951059927056)) (node (lf 1071961176664260774) (lf 1008925627905638600) (lf 3195205) (lf 963870387090407478)) (node (lf 864792845495992472) (lf 7047258149) (lf 13087408144) (lf 8265042165009354391606))))) (node (node (node (node (node (lf 548871) (lf 117659958689846) (lf 548871) (lf 548871)) (lf 499739) (lf 15906709733) (lf 878300893584719896)) (node (node (lf 1237139) (lf 1152996279987863560) (lf 1237139) (lf 1237139)) (lf 98531217821732469624815622) (lf 1080994218402152620) (lf 116553870311491)) (node (node (lf 1368227) (lf 129756868477016) (lf 1368227) (lf 1368227)) (lf 7584096273) (lf 115457101795695841518534718) (lf 963862689435271192)) (node (lf 62126769446959) (lf 778333) (lf 3342663) (lf 963880282695057480))) (node (node (node (lf 4765048839) (lf 12885934144) (lf 4765048839) (lf 4765048839)) (lf 8523358271) (lf 7449927719) (lf 94569275613228)) (node (node (lf 47832447049751) (lf 7305658333195195957270) (lf 47832447049751) (lf 47832447049751)) (lf 48933166964745) (lf 7584210993) (lf 15033983072)) (node (node (lf 100617059377319) (lf 8781713119864653971494) (lf 100617059377319) (lf 100617059377319)) (lf 14295916741) (lf 3326217) (lf 8265105198911463276568)) (node (lf 64325255864357) (lf 8523603999) (lf 3490139) (lf 109962706092076))) (node (node (node (lf 9740205143287027277828) (lf 117661971955796) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 96718788228421268288241712) (lf 1621353597059760200) (lf 94568939765804)) (node (node (lf 7896026205551489900690) (lf 118758396592166) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 128106595147913) (lf 16577896691) (lf 900812294115098640)) (node (node (lf 128104447385737) (lf 1153052355081388080) (lf 128104447385737) (lf 128104447385737)) (lf 9076798002144061571270) (lf 3260709) (lf 783713205037154334)) (node (lf 105015777091751) (lf 15101313240) (lf 3244397) (lf 900815591442022446))) (node (node (node (lf 10671497351) (lf 101158828245019) (lf 10671497351) (lf 10671497351)) (lf 1630403) (lf 15906726059) (lf 12215148598)) (node (node (lf 119309428007063) (lf 118759604551736) (lf 119309428007063) (lf 119309428007063)) (lf 16040681671) (lf 135805189939383) (lf 7822320286348798918672)) (node (node (lf 15906218155) (lf 8707908145663846449220) (lf 15906218155) (lf 15906218155)) (lf 12691760790363645214744) (lf 3359035) (lf 963857190132301854)) (node (lf 31339772813337) (lf 1990887) (lf 3383707) (lf 109963242962996)))) (node (node (node (node (lf 1597575) (lf 131953610063926) (lf 1597575) (lf 1597575)) (lf 94905178124558540946620442) (lf 16443613413) (lf 13087473688)) (node (node (lf 1482899) (lf 8707745983091911983112) (lf 1482899) (lf 1482899)) (lf 127008023060679) (lf 16175194347) (lf 622659)) (node (node (lf 10773348927599370608674) (lf 140751984918616) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 14430150867) (lf 70927023611969) (lf 7895990173451506008088)) (node (lf 62125695672337) (lf 1827019) (lf 3293523) (lf 1080981569588297814))) (node (node (node (lf 13355786375) (lf 116561655005256) (lf 13355786375) (lf 13355786375)) (lf 8523341871) (lf 16577798375) (lf 116559508168788)) (node (node (lf 118207768879251) (lf 9076770944255903072278) (lf 118207768879251) (lf 118207768879251)) (lf 4899512329) (lf 7584194609) (lf 131952335110256)) (node (node (lf 100617059360903) (lf 1044936275599491120) (lf 100617059360903) (lf 100617059360903)) (lf 16443416773) (lf 3375385) (lf 10201579544)) (node (lf 16443154611) (lf 1827031) (lf 3408225) (lf 117659287601196))) (node (node (node (lf 110511187370119) (lf 8855446079352376918102) (lf 110511187370119) (lf 110511187370119)) (lf 11806492703664571351088) (lf 132506789404841) (lf 1008901984982138926)) (node (node (lf 31337759301641) (lf 12348489776) (lf 31337759301641) (lf 31337759301641)) (lf 128107668906121) (lf 2007157) (lf 92368641441808)) (node (node (lf 1044928033423917192) (lf 9076770962947600744504) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 9076798002144061472918) (lf 3309863) (lf 100066161770526)) (node (lf 135801968418983) (lf 843877) (lf 3482023) (lf 116559910174766))) (node (node (node (lf 1302673) (lf 91268592222216) (lf 1302673) (lf 1302673)) (lf 46734412128261) (lf 59930564993069) (lf 1080969474624847936)) (node (node (lf 119309428007049) (lf 140749837434936) (lf 119309428007049) (lf 119309428007049)) (lf 1958087) (lf 1112522164304265398) (lf 1080943082922934288)) (node (node (lf 61026184060967) (lf 8781713156148537688168) (lf 61026184060967) (lf 61026184060967)) (lf 123709622509769) (lf 3375425) (lf 1080950780444147742)) (node (lf 101717107974313) (lf 1925315) (lf 3506559) (lf 117659824472116)))) (node (node (node (node (lf 2483101701) (lf 12885524544) (lf 2483101701) (lf 2483101701)) (lf 12752142506) (lf 16443547813) (lf 783715955963707422)) (node (node (lf 14295670937) (lf 8707754990291166740488) (lf 14295670937) (lf 14295670937)) (lf 8486466154191170060422) (lf 16175194287) (lf 1080980466318344259)) (node (node (lf 125905692598437) (lf 140753461313646) (lf 125905692598437) (lf 125905692598437)) (lf 8929188018558074372242) (lf 17248821441) (lf 100065759117336)) (node (lf 3691421747) (lf 6510321741) (lf 3424599) (lf 1376382))) (node (node (node (lf 11208417415) (lf 13422805064) (lf 11208417415) (lf 11208417415)) (lf 12953575583) (lf 16040911047) (lf 1597608)) (node (node (lf 118207768879239) (lf 108862657576996) (lf 118207768879239) (lf 118207768879239)) (lf 5973286921) (lf 141303419363561) (lf 1597566)) (node (node (lf 101716168335525) (lf 1044942872669356080) (lf 101716168335525) (lf 101716168335525)) (lf 48934106488855) (lf 3408159) (lf 7895981169550786134046)) (node (lf 1098979476296319140) (lf 6510338137) (lf 3539297) (lf 8264952088618760306734))) (node (node (node (lf 110512261243017) (lf 1080981566769725526) (lf 110512261243017) (lf 110512261243017)) (lf 140750441922744) (lf 1080992019110461640) (lf 900827139937992756)) (node (node (lf 1261038683667218440) (lf 15570108464) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 1044953874296258696) (lf 16443547861) (lf 98965710602256)) (node (node (lf 3154485291) (lf 7969885260326791331908) (lf 3154485291) (lf 3154485291)) (lf 48934106603545) (lf 3457325) (lf 864777998329970718)) (node (lf 7010591510958326464662) (lf 942147) (lf 3252619) (lf 123156980039726))) (node (node (node (lf 1433735) (lf 108860778528776) (lf 1433735) (lf 1433735)) (lf 1026937276696404162) (lf 13429734148749316948012) (lf 13087801408)) (node (node (lf 1288063580369010710) (lf 135253084520516) (lf 1288063580369010710) (lf 1288063580369010710)) (lf 7583932489) (lf 17181868268) (lf 954842294296150032)) (node (lf 11745452199) (lf 123709622493337) (lf 3506497) (lf 11678318638)) (node (lf 106115288703145) (lf 8929278100447367282850) (lf 1080971122617221136) (lf 12080627764)))) (node (node (node (node (lf 2617319431) (lf 963875881829974080) (lf 2617319431) (lf 2617319431)) (lf 1564735) (lf 7047274567) (lf 1080953531370700830)) (node (node (lf 17044108140563) (lf 118757322850326) (lf 17044108140563) (lf 17044108140563)) (lf 40136939708425) (lf 1974385) (lf 14362001475)) (node (node (lf 1368103) (lf 828753594659766310) (lf 1368103) (lf 1368103)) (lf 12544200349672429731908) (lf 3547567) (lf 10201169944)) (node (lf 12282388627) (lf 8523620447) (lf 3277145) (lf 100067101294636))) (node (node (node (lf 40133852274697) (lf 15033172044) (lf 40133852274697) (lf 40133852274697)) (lf 864796144030826654) (lf 15503777959) (lf 1008900885470511148)) (node (node (lf 118208171532423) (lf 11140464678) (lf 118208171532423) (lf 118208171532423)) (lf 128106595147973) (lf 140753663541480) (lf 711647911062257680)) (node (node (lf 128105521160359) (lf 1062958370958917680) (lf 128105521160359) (lf 128105521160359)) (lf 119311441748167) (lf 3522847) (lf 7084333437505344225310)) (node (lf 65424633159703) (lf 8657838169) (lf 3260777) (lf 8265006131814288850990))) (node (node (node (lf 900812294652502150) (lf 15033417824) (lf 900812294652502150) (lf 900812294652502150)) (lf 581699) (lf 1080992018976014504) (lf 13087703092)) (node (node (lf 10268893321) (lf 16509747248) (lf 10268893321) (lf 10268893321)) (lf 1925323) (lf 2023543) (lf 100065222246416)) (node (node (lf 1053937981860438178) (lf 8560262135479863541828) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 53332287332425) (lf 3375413) (lf 116558836432926)) (node (lf 9076653869361651826838) (lf 1990885) (lf 3187075) (lf 11677974574))) (node (node (node (lf 3288473609) (lf 135249057988616) (lf 3288473609) (lf 3288473609)) (lf 125358554259650) (lf 16175177957) (lf 13422362691)) (node (node (lf 122058542669974) (lf 130855172161606) (lf 122058542669974) (lf 122058542669974)) (lf 7583932433) (lf 1999084) (lf 1080943083862753296)) (node (lf 35737416622125) (lf 1008925627905638552) (lf 3293509) (lf 12215189558)) (node (lf 833265998702641304) (lf 7852630117) (lf 711652308504789016) (lf 109963377180726))))))
set_option maxRecDepth 524288 in
private def p16385 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27d24eec5bb131327444db4285883e0a141fd8a128bcf0cac13e444b885e116a224c1bb14310f3e22583cf0891178e19789888bbf00bc2d445dd945609ca2e7c40b04f510de21b82968b7328544f245b5936e161c2a881028b6710e409845ab887e0a5a2d4c431052d169e0188a0a8b4b10844ee457b804e2892143c0ed142d043e01385de81ef03cc07b40fb81e603ea080c101021d044e080811284e3097413840f981e603e2091c25f050d040e08181228243040c090450789e6141a281c4f30a050a2612f82888a0b13cc282453f8af614fa2c7c5b50b1d15b62da85b28a6716d429945278ada149a186c5ab061916162d585848a53173c29445638bba158a2b5c5e30ad515a62f185688b43179c2d043d98b720f621c5c5a90715168e2d2838a8b4316841c5458f8b4e0e2a2b5c5a307150c362c7830c841f15ac10745698ad2083a4fec36914050186077806093cb009c50d4135820e04d24edc10513f926de01389e4935f09944d749ad84ca26b213bc26504ed057e084815e8263041c098411d820a047208dc10502350466082811884f3099413c427f84ca09fa14bc267052d068e08581a2862f09ac18b49b1806e26da4cec03b133926ae13289aa83b3085410981d8868700541f48130824b108408189db0249077e16282670686077a2a5c41f0a9626c44ff4411882209ea4c5c239131516060d2809a8aa315b42a8454b8206097c2a58581024a0a1c0dc83330191070e0e1821693bb040c0b784a513b928de231897293b7276c22345938bc6164a519c25f146509d612e8274946b0fe42234a23820604924fac1030842288a0eac037020e07544fa4a33866e0a1a1a7c103069d28c61fd841d094a11122e1c5270b861112504c5c30a4d03a6074805e8bc300e45044325864a0e4a2ebc2ed072517261af87228b8b17842e2455d8bae17220c9c55d032517362158027020605bc2e64a2f81d6017a2e6c461024612342a8856d0b990b26205832b0591159e2f38567041d0f161d583c4944b0cdc512452d8ada14b2516c40708c612cc2434a2b879e0a12141c5270ada161c12f8282944b097c2158a250bbf06ec50d459d8b02177c2ce83669433009c50c8a1a8b2f041c2cb4a2981be017a513c32d0709286650c855084fb099413e4a25942a0a1a2c1c391071e0d1a2bec57d0bc2009c2c1455d8aba152a4f5c43302820b344f5452b8bbe14aa511c1bb024909ee132827a944306cc19684dc808f040c0234a098862099c1618a08943f0c541a54a15942a16120e9c4cb042d073e0e781d3042d04ce08381328ba7177c2e949eb8816116a2c1c58313c9011e21489ea808b01140008046859309941644a1d885627624efc9df0af9286e081842b024926de21989b685930b2413e4a198ada161c4f24a17865a06cc04d4a158b56153a509c44713a216ea1a7c16f02450d361a6838d069d28461c2828b06fd262613289888a4b16ac2924a0f81ca00ac02f41df887600bc14b41dd83ba08440ef4a0d81060192505c0c700de016a504c345052d01860a482cf00c1281e07984f3073e08c4281897d01f128161d7828b068d280e1d483c68b2f00ec2cb40cb87560f2a063c0cb0016031a500c5130795155e2e7855693ff107c22349fd883204720e5c463093907160e581c5042d04d611d823d026927ee04380c48bdb0f6c1ee849c82eb05d427985ec8b8715b42e1451b8842009c223851b0b7527e6043809a89e30ebc1c944ed89da0f9c27849f7820e27d621e813493e7084c12c45eb838217ac2b2c5dd0ac927c61328415065e09fa4f7c3ad078d27b6084801493b300844ec49eb837a04924f4c23504a5146e28d85810509279e00683f693cb10ac142c25f0509174612f8027050d172e2e585d093c7261c29049e18082150e2a189df8bc2148a4eec4450246276e4c385ba8abb177c2ae49d984be0a144ebc0410b02177c29045958bba16524eac42d08b1091e111824693a716bc1e0427384ba09ca4e8c5df0b0104460808110939f09741fd82ad04e527361d583c6939713241c949c989b613ea058c23b0161270e4e183c0938f03cc11480a101f1271626b84d307ed270e12589c18b6616d42bb49bf867a26f628e8538937713ec27e84c7081e0fda4dcc5e50b5914c62ee853084ef102c13b49b7820e073409f8132936b0cb41bf41a18342085a4d9c19b03b126c62ef85ba935f104413b49ad882209fa4d5c41904f526a62f08542934f022410b49a1836a026a2cfc5cb0b3d14d64d08534934b041c09a49a3810e030a4d0c5e70b59267e0488014933b041c21f81348b8f175c2e345998bc215f22cbc43f026515562f185548aff16d42cc451d8a3a165a2a4c57f0b5615224cdc57d0bc216f24ccc15902f9265e217845688bf0f6c275445d88ba0f6c22f4995886a13aa4c9c1fb04a52646084810b042d15862f18560931f09a41358392931b0c2c19e498b8336056410b40b1816203fa4c4c41504f9261e2ef854a849f093c10145798be2091c28fc51f0af117b628285ed0ab7173c2ad4985810e00524c1c0f30322089412580fb130315bc4bfc5e70a6925f62f7853d8b6a14f22f2c5e70bc925ee0fb825292f3092c127c5e50bce15ba126c3ed07ba025427f809309b9080e1278203049925de07983a1044a03e24bac1e9044209324b9c2df05e5) (ReplayFast.packedGroup 6 0xa2c1d782f2961f094c4104b01875e2c024fbc3a50462229c0538b1283af08b40eb4133805a04ca4bec153029a00b44fb41d789162b644be8a96817b02f40eb498d86ae26320e0c0a103812126587883286c720cc1b18848963f0e9c4e34479844207a4124447789be2b921e8c47907a211da58ec50d10b52c6e1d785aa90bb064442e415d82ba11aa580cb010691155e2ab816496330a2c1694b17931e2ae258ac98f13752bde57b85f0962725f407c40f78a6e03da0cec10b03392c4603a8014961f0be441f4b0d830a1f5a585c22d01f52c2603b801480e701cc00a4af5845a2bd2583c08f00292c1640581e90e552be64c0824a900b115457c47d5930203ea3a6c46302d51c9e0c281910fa91c0e39380a70e051c5638a880501461d3208cc119036d14ce299857688d70b7c235419d833a0052581c97f01f52c061c882f294572644515821695ff0894110874c95fb00cc09944ef87be0f6c2774afb842e26440ad83f695a709a45694775830a1dd257cc12700ae054257bc51f04912bd61d280fa95e708ec10b4aef814e0e9407c4ae7891e124c1fb4acd822a054a24ac15902d51246248849507ed2b2e00f8aca854f0a9c5664285853a0a12542c22f15092a8e1ce8ae6809b01345514a73874e29ca186c26306192b961d38aee914f08ac4534a4f8036293a081c02702052a460708a9093f700ac4fd4a6388262b920d7c1af14c516ae01d85aa95e308c44bf85e515e12ac611b8ab095e30e9c57780f909be02741a5412982522662577c2310a05229e1d188a695db143c1cf83c0937f26fc07c4aeb874a028c07c4ae98a2a09624dcc3c11372140a573c355131929b653681b695cb05a408e4135826a03fa531c08914c509d62cc89a904e92b8e16385ce819300ac04380df01912b8605180a50e9d1dde3bb81850f0504960dd812495bf07ec0a54273880a09ca56ec05b00ba03bc0a645b5804e16d2139c01b04e5279e00d84050221152600789e684e709cc2a481108b6b10ac2da4a69880e29a256dc41302d204624f0c405003627840884ad9874e03ea56bc6fb15ab1c0428786e29447260412445758076288a2abc5570ae9064e0b78193069d15ee153857a95a7099c1794a69897211624eec9dd14d12b4603886c693af10cc4eb4acf884a27624ebc13f08b1048e4eb812294bb008452e41238042048a512c5bd14492b360108acb81aa010a4efc27313be0102564c3a1155d2b1e2198130958b015422a82d4958708941244ac186be1baa55fc0bb017e005255ec34d06a20c3c1c24abb88fe11ec1fb4ab989aa13641fb4ab784760ec406080fe956b0e741cf881e87cf0f9c1ed84dc956709fc4f8847f09fd2ac61d880b301fd0e3e1c8838f06952abe07d85358a6a0f02556c97f046203ea555c30f075e0a2c1b58a050692281e26f809d140d2aa61cf83a10ead2a9e1f383e907d6267c26e432186160d5c1904165843605fc0b24aa5882e0472551c1f5154304ac0a5416582ae0592266c317099a077254fc12703b9272e4e583168fcf1f9c0f287fe82fb07640be4a9d8a12032a54dc40d0239264e11a89929533122c54bc231074e141254ac40f14cb29942434a938a2e13f2548c1cd006e268a547c51701952a3628a825a9517144c065447d890211f41fb4a89844e140a233c23308cd0cf62bf833c950f07c41294a85891614120ebc12b03ad2a0e0468014950317942824a7f8a2629d21e6c513079929f608a8a7b09ea05aa53dc115036d29e6187834894ef0dc44e64a75890613f2539c2310a0625f407d4a7193961372537c4e310a929b610a816a94d708d412c48a789c6140a441c1fb04b515fe2bf85ee86631044198486d846607b41294257846607cc12b486b914e21b4013802510d521b64538883004621b2453c01d003e008445349fb81be27ea2efc2c70bbd26160188984820710ac08141a38112068a0bdc03302f529a621083fd096211122d9c0330b65299e2b3855f0351111e210844694cb0fb426e45538ace154c0b2427d883209f2089c543022509d6202827494c7132c0d14a61882e06d408d45e7857a179a52fc41904fd291e2928a4694bb107c154801707fa0d022e1c15f042d11a6234815e87bb0fb41ee84dc8683170c020433f86820cfc1c94a5b81aa011252cc32b04f1295e202811102c20192521c13b14850afe20582be8baf0ba42eb434f884e0d3a52ac145081a294e0d8811a949b069c5264a518812115a527c40504e529362018112857f0afc13d4a23887e04c2221c44304e5283e1678147141d168e01181bb144516562ca85a29497105c08d4a49881a0b1c218845a948f17041e744f1861e13c21c6c38d078d29164ee8444948710cc2068a41826604c408d898b023116762ee83370b3928fe01782c700b928f6166805c8efb078c0ee81bb0ef928ee00d83fd088a16f44d481110b0305845064275803609d408983190b0128e6215802702de16d2519c6f90df610e61aa86f482f705ec21c89a48b6705ec2d945dd804a28ca233c1f304a5059e0b3846702bd163611982548b170f042b585ae86130c242c6858b0b3227442ee4a2b82ba0fda4cdc99b079d289625883ce8887266c2214a1b846e096250cc72d06b6215250bc42d080e12cc22c49cf85c6273a509c40708b1282e17d86fc94070fe422149f58046)) (q (ReplayFast.packedGroup 6 0xba4176809907262c1c559843d0622023c264831707c62de427a8b1908b612f20dac119012606b403581b5097213d416b8b0f08222c1c56983af16c21bb434041b5897a13fc20484db00d601f45ba8279036a0c4422d8b79160e2b4c1d78b61120e235445c816313c10c461f483eb160d0676386835b0f5d046604983b50c2a06741da80930c2a046425c81530972026456083848233185404983b5023206761748267142213d42eb84f1161e0c441918383051a2aea08cc615035a01ac04983b5097213d408c819d16ee0e120cecb7d07060ebc569819c8c2b06b40378353012614241da84bd0a2a2b3426d838506fe13fc22a844d08a20ebc26a8ad312e60fdc30a8397072a1a121a1c1070685278645c88fb11e621e4010829b13c12c5e1cf83a1073a1d9a566c4db14212a061cf83a10d8929b61128aea93970ebc1a448ad80720a5a0dac1b509fd11ae1fb815b08d51bb6376888d115a226a315ca810b5906b60d684b509b606b44e584b700ca12d426c82f1091e124c1778b17159a18ac53644d9820a13625bec2d706560b52315cac10c552bee1c9826b16f92b0652f82d4939706b44a7c4b514f906b604c81ac92430ebc569490b8906136a409cb5d16f506b604981ac8ddb204c4af829f12d106b6032848303591366084816a835b06b41da8385097a09dc26c88d510f201fc37644d996ba1362456c29d1125204e15482b312ad1e161cb839510251bb64798879120e0abc17186e48dcf008414246c9872e0e5437646c784622b22315c6c90f0a1b1a26ccac10c561b9a109c8d510f22424463890b120a007c15c83f90b490756456894f037e24820d6c06503aa272c241844d09fe06b426a84d9076a09fc1698093036a0dfc0b583af04262b4c57d49cb85aa272c27f84d904fd2e0642c835510992dfe24184bc96fb2ae427f46038c060d8431749b9873e26e24e5c47f04fd075604983b51422075221ec19d036e041458341d583aa12f44d682d883ab0a2c17682e90972023c1c989cb09fd04d621e81d502692de60828b7896f71bac17a86f08c570d9435d46158c2a2abc3154b6196c20d6c1b2883096f3041c0a54b77942226b416a4b7584fe0b4a5b9c8d51212231c51c88fa96e300bc02e4535874214d407c4b6f844a1f52364c30305ea1b225b6c70906ca1e225afcb5f0e520d54391482f86c20d9441740b381660dcc1a44b6b95821bd2519c3b514652da617e86c28ebf1c141b0875e96cf1d941aa875e96cb1c641b0881a96c708b4564478585fa1e12557c3a1044a2aba5b0c72906b21c6a5afc35b06c2211a5aec30305fa20b25adc35b103929961f983e109b91dae11382250ed5228620784868e0708cc12c4507938a13ea0f8c79310be096c0f881fb0a0e01bc42d8a6b09f613f4031840f14ca121c3eb80c70e06118c24588a08ab301bc3b44507907e1bea0b9c48b074e03cc0cb822b09e6060c2b481570bd214dc2ac850701f206fc0b94b59832e15a238ac0b5025e0772381c7030e29070611481c08a87010c2a181108ec300a402d45c796b2171a381c7610e052d66005807a8a93152403d4b51829a052c02b84568af315e44534ad9845e2b62532c40f14c9035e11583a70142035c07c4a6596a229925abc3ed090d2d0e5a187f0969f08640d445658a1a2d3a0e0c5390aca07025aac1fb15192d4e1148231101915a60ab821d0ad107060cb81e703812d4627882df090d2d3e0c888e0969b105426e4b4b801a01ea582c821160a202a597c231165d2d26093823913312bde1138af6966f2cdc4054a8784662a1a5a3c105020e05322f5c0a50bd52d1659d856e960b07943f843d1960a07f41e84b43904207ac3954b41898e13aa12ac23303e2095259fc4c707ce13aa234c23715d105f611a81f102fa142412a417d8472049c0f88b310a7a17bc5728a9709be12240be417982f211a22f5c22b09c617ac4534b3d881a046a59dc97f16612ce6110824895df08a457745638ac614e2525ca4b02d50f4628c83d0966f138c42843d187a223ba59ac23515d1083e1078b1e96670e9c11880f889b7136c27f4b3184622b62146c44d051a0b521b1c3630e552cbe1248981163d1d8605280a10ec12bde57b8504965b0b7c278449b8932126c1fb40f78ad203da595c489152d2ca60d984fa8aaf155c1254b2788aa12fa592c31507252c461d9898f1621092e10d824a963b1c9c29c4b0f820a042c0db4b0d899e0c82579c3a309c6229c1ab830b014a0cf2527c4df06a10846108807d00c902f611d80bc90bb066c57947278a62036a209c3a506ae2c92107c53d041d04660db84130231035e29c853101ad171e01880c280b300a402c43d18a8a208210ac2e3149d02c61d980b08423085427f848309f6084428c421583661e4c08a8215092a13d4241898b042220840498b0510b908561e88211042a1c9c28c88e10a8b2c7442f43d189b2136c13f8793022a120c24f8161034a2c3446c88b511a2100408085450b8e0b8c1e84b0d961a06cc2418b0e90bb23bc4678b1d10b92c3e3c9811502d6084c587483f90b60bfc41f49bf86160e944df4a7d836613fa10ac211104106b610a81ad02d51dd63ba878084231e4c0fb825303ee08441098a7d04b511f626c848509f111ae23e846b07ed2c9618589be962708c41d38b13152d2c8e01880fe9643) (ReplayFast.packedGroup 6 0x1a9c2878543001e17dc1a98aaf0c49004e0c5824a801f0d0c007801312461a9a009c3ab126a003e007894f0d4d003e007801301320fba009c00f076a18f4009898f07360ec425b8265001e0d4c13386130c0e180410c8ac3048615ba007c3430cee1adc00785fd0c1e0c2434d839515da16b42db897f0a3e0c5c10c821b0cbe191408a89750cd6262c3298ad90707150c31241158322061435686530c6e04544154317801e17f430783090d360e5457685b70a3e089c1cf89c3049206140c5801303d2194c322898b0cd50c2611380990026197c10c82490aee15b457682f1872e1a42134c9c912161462132c3430ced046610c8118848725fc2f289770d621bba08cc1eb04910316157829b10ed003e0078681001e253c121838305e22482007c0830686253c353892304ce099400788f91206220400c82f1122e0a6403e8ace801f003c4a780c500260d0c35381190a3103161a186a7124601f4133826511c6239443988ef0032008428c849f05aa12e447482e30611004e1a1860f0cee07ac32f400f86860bc400782010026031440281190d4d0316178826916420d0c007820104ca099c16982f1100a27241bf4013801e0fa41f0868c801f01bc18b83e507c2099c009800f04ca195c30c86a706de0b5406285f48c330a6403e834305e2099c1328671122e23e448186191101195e18b83e50686004c0078657018a0dbc28c45f593ae21ac2fa46578cae04fc341465784ce21ac34185f5853201f4178826704ca05142fa88c310de2314464861980322b3a2fac2f104ce17d430c887710fa28e4438461985e2099c00b862f0a42261c50e88ff069e234a2fac2f104ce22d445d8a39116d15261cf8a84896f1a9c25b863d06c21adc312868115561a6a2a1c2f104ce09a41d982f287e70ebc1a8437d84622baa02bc26704ca115402b82d48687253c1a1826905e2099c17983af0d02090c1c1809506f90fbe30783610d350d0e17883ef04d22c841a18619129e195a1f7c26705e209a417983b3129e1a9c1f783e907c20fcc2a1434384ce253c35382f107de0fa41f0826907e60bcc1d983430a8717d459a854886870bc41348267164209941698299129e1a9c009800f00e201541a1854316e5253e1788804926b14241e5454386a6150c31e49238cee143c35b427382c609ca46ac32d09f51a3622c868285e30bc44c7465787de0f84031848709fe195c4da45f784ce099446a45f58bea17dc17e868c91ab0b4c1f483e104ce0994168805708b11a0e133826505a917d617d85f48cc729b44c08ac28c2b029c4df46038c2a0bec301465781260254532464d9382092231ec60f06b61a8230cc51509f6133c27e848307c20fcc535806515d2096c50d821f0466078c5948a210486235431e864d0d06198c32b8619043a055c279819701e6299a46ac3e50a8607fa2c6c0630b1922b644e84fc89f3120c27c489d89060192446c51514e920ae24184948fcf14544e447cd83ee096a2c6c48709f907b60f6858c853f0a7c43d40b3876202ca2fac3070be91ac604e84df06991a161cf86ee8a87099c13285428cf7051c08d45cd84861a0225bc6a706ca183a121c2430556099c1328243054223c2121c7cd04ce099444688ad0d6205040a4889d1056235449187e7096e1a141218934896f127c35884b7097219ec2e68960926b19dc44687cd04ca22b4358814904b5235614d88ac90570a6c4a447e790561f9c482482b915a099441548ad84ce23ea446c267111a23ea44ec29b1269223614c83e907c2116c13286b090570a7447946b185460a6c4af467b8536258a338c67b0ce2143c358467b8a2219ea3e6c7cd105519ee285867a911723cc47d829f10f120ae13382651056223414d88929057099c13282a5055e255a224c44911d920161d58ad28fcf0a641f483e108ad1f3615b826704ca1ece15582a11115150e02982d287cb099c1328ac4838f10042a141c3838e070a1edc3db07ca121a074c02d01d10cde00e8017019e010a19ac335113a0ce44804335866e0cd4451477d88021df22bec29b0afa0852315c16f0f99174617e88408b8b0dac52f459d884201fc25885d081a7034c2ce4045948e011223ac5c508e917462228a090c5516e63f388108b4f16e42e843ff8f661f6c0bf8822868b0b141a280e50b4d09c61ff831b05c609c23bec16302211bbe2878a888ddb0fec14e89fe8dd3143c57689c116711b9605089c703ce2c722a1c1630a8513460158a2887a70f4c26846858d0a2574155896a8d0b0a8414d89648c5f005c020462b803e01022e8c42b0ba1185630a86e905ea1bba30ac30305fa20aa301c301060e1b92114c0a1045214d22f5c1970bd5152e5a28202862306341254213889e12f20d8c033158d06b611789b8823304640d684b914f906b608c894f035a046404984bd09ea084c0f781b100d601c40a783111349136e0fa8804854f005c15344998812275a0aec49902b9009e013854a891f0f6c553443d8036295a184c29b06110c8e04e877c84270ed404c808f00e201ac559834306460b645b682128647284416a8384823306b40318118862f099413382d28233024c2848119091212d4249848f09b60bac1788afb16f2264410f86390c5e180c1ca82ed873e18ac1e04221868a22b20dac227044608843de4119835a04640da826700d6))) (q (q (ReplayFast.packedGroup 6 0x10062008449053623da224c40108920a84164890c8803146c200887e8a37005c03f8a1c8893244422482a31221063e00b83fd0a4215042dd80410222063c222444987fa146a200c40113ba2442200c0291312020c2a0843d11ee0b342088a3d12260524200816311da04040d385e31231018630280610056037c02d4061920211240a48061121a0d3419a8786889311244514605823e00bc51f805b029223b406f88a303ba06ec36d85a30bf30bbc48a45a394722404178887f005e129c213807d01c623dc51d8911058e28fc02d814911da037c45185a30a9a26a421e40e3805e043408f8ae30582244402e805b07fa16940a680e30046228a178c07f05e1129600b81070066005425b808b135a23dc1578acf0bae2402178c2f113c611621a0c4a5083a041c03f82b9068217ae00e82748b1b05a4506455786b216f227bc0d104eb0fdc45140858812101c27b40058032021400282750a46010a2a4c225023104960118124878b05fc1e2426584320992138c2ab04e114ce0f385ea89b3142c2a44459803e0d3a1f8c9910c310c26167830881d304f407443eb881a19ea1e2c2230aad0c8e08f8322801f181c007428784662ba2101c30f06d614ca009c225002506de32683c083131364006410b968a2b0a006c00d00de0622061c4050c4900360068673031206dc08581e300e2030c314410b836e062408580710c2d042e0858459040615bc4bf81b7031201c45988654836f05b4085845903120fc41f5849d11b6198430f86af0c66152c0f180c2821700340c4810b00c606da085c00d0312042c038864a82170f14006818907e20f8c0088063090e13fc08580c30a320a1c4e6410b8c660634313400d9322003428b818904a2030c319863105f618b2061c3eb07c62d1c5bc805508ad0036084810b042e1a8422c8a6b04660fc41f5849d020e233448b800d02de2382006c00d0022185c32486291106030c358860488b31aa422c850b0d65116654e86a2878b06241f883e30b19093e0c3824f153106260c485f88323146427e418980fa06241e284590a1213f444e819088b30f14339860b08b118860f28197169d182e305864f03161364321460b8c1601f403284d989061362305c8e103120f1428c445983121a8a1e2c3c5046a26421e2c6a10d19064641f819108b219ba0c8c5110a1619e20c4c07d0d220f144c8863f03121aa411e82390c8219b430586b30c420644101856f12fe2c7c333465186de27320c4c1890ca118fe1f583e3020e041432e863f01da27ba32ec3c50cda024c345865d0c421acc32882190d051a2e1e280931322087c11c868b0d52197431086b3032208645a28244878b0f1428b8672878b13ec008867304b60a1c1e2468b8cce079432e466d8d661434354418982da01f41f883eb0d22127433686a90312236a336c6a90cc3122c359464f85fa0c1c345464789162c4a320c60b03d2199a31fcb510c69049e0f781268c77143c359463982fe0912308c63f02fe193a2b4c7d50491116628786ae836f06dc31d81870c8106de0bf81830cdd03de07b81b703ee18d20dbc63501ee1ab44c8810b020a06dc11a8237001a2a3422c807a81ef264407b82370c4103de4c88235046e00342b480f70c721a9c03d40f7932208d432a864702ae198410e82330cda065c0798237043e003400880c30c22028443180f68ad326442b482350ca115a635b8991046615a433346a780a21a9a2b4c991043e197407985688d6f26441d3821f0a6e03ea2b4c4f3032e15a432146b181422292356c1f7168d11661f583e308b229440fb805516f11a9e083810515bd1a8611b899087370e6c445469b874a028c31e469194fe0192346c07d16951a0e1d386708d032dbc1014127824e26ca33bca2301f119c6112818515f22c2a335c0a306b614d2331c17f048d197e11a897a8caf0d6c1e04653964612da309c39d0c25191628781188c5f143c31745338516272a06ec0dd0a66092231ec2250c6f2c7407c462f844e26e2209c0a30825048e00b807f054a048a2e9ca4d098615042e984e48afb22e448388f3118e15f447d462580320abc00f89de85630ac452d4619875a0fdc07f4435886a13f423183e88c270e541e0446b935a09fc20ac41509fd003e007846a8a0f003c283460f801e2c1a24dc00f0935181e0078ae68c03003c5844073801e01ca2fec00f145517de0078a828923003c24845f5801e2afa2e6c00f1575150e0078ab8896f003c4cf43f7801e26121f9c00f13d90fbe00789c487d3003c4dd43e5801e0fda10ac2af04290f4e1fc83d314690f8601b80fd03a2268a022c4b100fe01121cdc2b70f650e0e28988d507990db600b801d00850d6604380df04e90d0e0f28b38862f07a45974309805a050451742f1803e18ba135c5690ae1099e03f8a5c837f06fc403426583d6198a00ac00f0029090e38481158ef607ac3c140b9935a2d3427f4057908a143c40b400f80ae003c1a985cc801f045405c8093001d04561c182650d6e253c353850f14e502e608a8057001e02e41b685cc8173137c05c86b7129e1a9c132866b0d36197c1ca821903ca1ba205cc115001e099c13580b907e504562a186250d42015c4a786a704ca1adc287868106b20bc45574057801e045402b8636822b04544a786a7072a003c2fb83790d35045613286b7129e) (ReplayFast.packedGroup 6 0x244c171801711ee001448883fb11be006c45e813915b6244c25584450b7a11d423085b31229007600f8901002e23dc00e887f0032001448883fb05de245446f859d0682232a00fc01711ee007443f80050dce244200ec789000a244400f8901003a232c00b88f7027222f401285570dd900964518025000a244400b828511ed007e00f801d119600b4517801f11be007446585ab027222f4013891500570b9c19f4027800a2444258801711ee107451d401f802e23dc00f801d119604e445e80051222237c58d85ab004e0d645124027805a041c1a583150029007e00e88cb005a15d4038805c803b038c45e801d0b1a244a00ec0e3117a041400289110842005c47b83fb003a11142dd8987003e2404013814311da27d413a402781062dc200fc01711ee0014488842107f6291400ec00509522442002c00511960404019801f10fe009c48682cf003a03bc014805e803b007c43f8027121a283c45182cf003a001446588ed03ba06ec3ff4027803e21fc0198a49020a0d4c52a8027069a00ac022402791da0014465801f10fe00cc524890108560fac00e801711ee298448c831b01a6228c06489fb03b2217200ec033002e23dc013801c8067007c43f800500c2232a013c299002e23dc013801f10fe00bc51740278536240200fc0051196040400f8a5511d9007e00288cb003e005c47b8019004e00cc2a785250b0a2b2c021890d019e228c2f08036806700cc480800511960bbc48a845911bd00ce01988bd020a0014465801f002e23dc00c810f02062794451816d037200ec2c3852700860104066807d010e2c442e3403b800a043201bc9b7120100ce002816e804f005c15788f6800b005c47b8005028221fc15780330a4616644d48005027622f40a0802710fd00ce002814110fe04fc476813b117a041c19b8274803b0aac4864005820e0014199801d10fe0c242ef890d07ee0cd200ec01d117a00cc521401d806e228c01d88ed086600740d8403b802e23dc15783370a4616644d48027802e23dc00c84050222058410a8913145a245421e807d094900160d880050866007657e817703850016002802710fe06c446f801711ee0abc03f8ad0800b009c43f88ed020e005c47b8299012e2404161803b0b2e243452181b901aa22f446f807f05620fdc29088a301e214ac00e80050151025e013887f004200cc2d98a4311be245445e84250245009e083802d004e01160438014804f00b45638433026608e408381db033e005200bc01710fe009c488804513d6232a022c8df008a009c48882c9121a005c43f82cd012e134419a834d1146008c45e8a55064623b204bc0271222005c43f8061828e0402013c027117a005c43f80610596243414c80451202107c04b85bb13a2177445180e3006e232a04bc027117a0ff40308299008a27fc4804027812e018414c80451202107c00b887f0596243401388a30bba16142e08a030962237a013c419002e21fc043802b01be009c465813902360fcc0d583e1042d009e00b887f00c2021c06f80d112320fe40158299008a009c48040d1865e2682022c01710fe2b8c16080611221005e00b88bd008a228c08283f6808b011448882c9121a005c45e8a5511da035401e809d01e20344480834d066a15ec465813b0e0d034602282bf1221005e0b7804512220b2448682bf120227c448c801711da102c13d82991362228c19a80d100420a0c1b640178806005c15381a70225011602288cb01d20184220803d05ae04841958a5f1179048602288cb01d2240446f84b104cd0116022810181c622f2022c10500c20a6446f8a5f0656243427b804481d300ec46f8061057a243421f8299008a041c06a80d111da228c0438a91039a01cc4d2409793e22462030c5e3123203a4030887f135622f400b8a4d135216f404b89af12260ae425483ce812f26ac45e80e90bc62464030887f002e29344d485bd0a8e172c0d3831906560f4c15d890c80c304840168061117a106413e81390236025c02f406194b2243407485e312320fe40d38279063201842a389a90b9616f415a83d280c3178c48c81a70202104403088de8243296448682b501d211042f188cb12320fe409288a3010e048443f802b01be009c13c8901064e175a090c1e30f1200f40a840e98bc624641fc88ed01d222f4082827d02c60c641958143026e243446f887f11960aec00f84470b4a16fc48a859f05de0fdc27b833506cd03a647680e311962964074813d10fe005c46f8121121a00dc451801d01a2071c28d4037820e021c01b8014824303a40b7813d024103a6074887f05721e22074c0e902df038c46541638832294a090c2b910fd04364db88ca81c7237c011c18f10fe020c01188f7031e21fc200890105de24545718911058200bc086811f15ba038c15a890c80c3058c4894023880224042fc818f10fe10044808427094e008c0418a3b12220b1c0304023894e04842008901031e21fc14c82ad0556244448684310442228c01185810325048603e843d080224042a089870bf2063c43f84011202109c0b785a3069e04841558023037224341a288a2831f063c47b82af05e1063e00f8401120211244888421031e0d3c2fc418f802e15344c389a9031e1df414c851b8822244a224c44905e3100448082ef05e22452224c4011202102c15b85e71219)) (q (ReplayFast.packedGroup 6 0x68e17e875c83270a541a640af815e00520c7c2fb0d81062614882d282ef282c378417580f602dc580416f811e01fa087c25b075603b40874163835e068c27f83df16ad002e005809a827f21542858858811302242e1413d954a298c27f413996be214207fc3b301fd02e605c8a8b027104ee0228a0d051904e642a883d05fe1be205cc0b910a104de2848a74824b0e541cb8838817302e437c4121936a243a05ec1ef033602f4068411b86ee0f1a082c48b002103e60f587ee8007000c1ec40f783d2201a05cc2fd107902ce594825a815707044e34023844e061c4bc8a84801313e4241847d09aa025c007844d0975000e01186a500060024055800300120414004811b001202cc13c825d04be023400a803511e102ce00180090d6a0d4c12e825f01260a2c090850901ee188c0598313017223c207bc39f09e603cc11880f901ee02742f484770699048627e825d04be26b4478410d8812101c27f40098006043435a80950c1a0d9433f83530012188c555825d04be142428584fb09fa1aac269832f00ba0a3c478410d8d3e0d6c0b140ab81561832082c69f06aa1a62081c08d027902ae1b086988083140c28284df09120432004c09100be005414881028007049434f86b50242000c0a886230d1e03cc1cf84f304ba098c1308397027e1684284858909fa11b41724003820a1ad409081250cea089c287839f0006182409d8687061e026432c81eb0c8a15bc2b985e50a621a1406d84df013a0ebc1a88007852a010a001c50f073e13cc1cb82fd05ea04e400185f300de17fa001c39f09e6143c09c83d70012001c00183d5078218bc09b85b103d214c427285db0a4e14b402080ab01b104160b78675024a1a7c35a84f302420e7c04a8ab10d32188c079810482df1ad4090850f073e04940b7850f073e13cc04980950276196c08d8139026e18740f28ab70cc904ee12e8263027505be12e8263012a04ec349416d813a0d420b1c0950c1905461d8823701ff00dc07f413f84c6098407983a10b150496090812502a20e7412e8263012a023408d846b0d0e0c7c2c8825d04c6098403f861b01e604fa0a8c15105fa17ea0a8c125029701ac01d411b8046052c08d869482970e541cb8686827f21942d0413d80ce0052082c25d04c609841ca810482770e5418f859313a504e6131826101e6162a09bc26304c20f0409c85ad0412081c2d04125824a1a640218035026d04e61318261036e082c106858a826f097412f88f1065623ea099c09100fd035611b80d4824b049418c846a824b0c64199802304ba0dfc47941238a1e0922090c0230d49046e1cc868880472a3c01141118a2e0f2a011c0230ce9043e28b83c881bb00fc06e401987520062011c0230d1d042619c8ae4804704241e680230d69042608786aa820f06e408841058b2a0c7a011c105021e008a082c4f306a60e9c08385090212046c0828698821303cc1a9825d04c609841cc85a10b220c7426784fa820f0e9c07984f3021e048408380f70211041e083825d07321a5c28984fd135e23e2090c35306ee04161b4860d020a1a7a08dc3770d31045e017805a820b0e9408289bd14d9044e046807e821f041c17b867e8047188c01186aa820f043c4f786b506de041c311869f07e208ec334811189da138c002410f820e188a07cc0f304c609841c5853f01f103ee07d8a730a7a137c2f78b2b021b0a2c2c18b20821314dc5984107939a0dec306836f06a61a7c35a83a5020a166c29f837c820b098c12f80a30675040e1d88a788203067c00a40f784c2098c2b540e981d2079c0f487e481d31c4c0f2871881c720c41af884681bf00d42d4400d801a10d206ac00d0ca5003e006800e81a7003428340d1801a183a064c00d162902a6006849a812f00343034087801a180203fc00d162101ce006807280c30034248405f801a17d202ec00d0b99011600685428087003425b403b801a17da01bc00d07ed00ce00683ee805b00341f44027801a0f9200ac00d002900960e984fa803f12842548944802308bc0ba400d801a18d401680110132009c012899107c6041c08483f5020a052c0a781fd038a072422a8239003e13fc27e8a210bc60ca428985d7069a0e6c2be8b610cf9007e0c484b909f623541c18329003e19cc2eb88e1121e0d345b086108023009c0838011020a026c016814b029e29f425c8b28805b0624506402783120f8c08383f5020a025404984dd09fe13ec25c806500a2053a012c18901ed008e1d68a00803f19cc31d86a2803b0274527401b86f6273200cc30f06d20d2a00bc117092900160028911002e23dc15688df003621fc00b88f70032007c2e08525003a232c083807f0bd6010200fc005122212c40028911002e23dc518891507f6111420f82ef1201007600b88f7003621fc00c800512220fec2ce401b803a244c46f801b1196008c00f401d800a244400d88cb0842237c00b88f707f612ac22285bd0b7616644c48901139e00042d285f88037237c00e80051222005c47b802d0036106c20f8901058a2434258802512260b8c13988bd0272290420b8919133609c2012c0051222237c258801711ee0f3c2de89a9004a22f42c089e6804b04e456d401b91be001448884b10036005c47b800512220fec22182e3122628ec00fca0d02d222f200dc01711ee006c45e813915b6) (ReplayFast.packedGroup 6 0x8bc1188742854f0d4c1cf80410bde14f4598876c853f0bec1cf806f072e0f042d68aad0ed90a7617d8860850b20bc142414386ca20b2010c0210285048e113812280471434011424f8a1a093a106c48104190a0e1aa861284c301bc03241078666041a0e8c0090171049e11c8126804b089433b401d803a0744012871f0eba20b43e4884506060d94378823f038e0a0a105c48309fd0746012801d105a0c0c03786f082db20b41808840804b007402b81f7004a00740b6823f04161d743e48845038e07420b6c06f03ed007617a8025003a143c41b802505fa0bec00e83b9077e0a74130850f0a122b543b8872f047e0a2c1d782a909f613f43fb83dd07ce01740f580c9099205b431e429d803a0bf40378ad4803b0e5c17e82f5004a0a74153801d0dd61d64557823f105d0076153839705fa009400e86c3053e1c0200ec025054e0e5c00e83a1053e1f7c11f820b078216dc28f806304961ed200ec3970ee21d1411f820b15da16dc28f824b003a1cea153c2fd054e01bc5bd42a7872e0bf4012806f00120acc36987010da20e7c10d817f0496270c153856e8567088c11386d4856301bc37e429d85ea0a7438d42a786a61794020429d872e0a74012872f0e0a0a7e1138ac91556082a14ec2fd00de1aea147c2fb0e59079e14583af09f613f415483e707ba01744fc80c903cd009601288168507015c0e8423f80d6010a0e8c22f1591009617a8811053a209c01283bf053d009614e83970e320a3c153882709fa11ec53a84fb08fe0aa40bd815f07220a2c1d78aa90f821d541178b030a5e00941b58033140a139c0f0402589fa11fc27d84dd098e00941a8823f03a2027406c8783007a115414142a989fa11ec53a84fb013211ac09d42a78a12209c14f86c70ea90a7e5b28aab0ea90a7640b82fd00de1b8a022c04509f50a3e41182fb102d0a2622684be803b018c00e42858b921c6a13ac397072a1c72133c21b08f1092e111817f0495000e186800284c7086c3314203902a142c40c41f7801201920bdc3af09e229c2080c15902010026004888d003905d61c283af00f62c840188391038105ae1768a97045e1af20b4c70102b7142c37e41458dfe0bec379400982ee00741318a6b001100a6397850b0e5900260a2801d04c60964119825b16ba00245ae8263003a096411b802902e90516131802916ba2c9c0d84143884a0a2450a8458816f099c1a64029803a050c55880b7005201ea05bc01d04c6050c4418ab105de05141b9827505ae2c64228827f00f602dc1014145803a098c0a18883028a10b450b845b081a05aa0a2c26302b6180a0a1c263003a1c0c12d826302860514004c1ff001206c20a2c263003a1c0c301814304c60ed4241849305de0ebc260845b07be265401b8abc8287098c00e814502d2050c22a815b890613020a1c25b05d6050c0fb815b093a13c41f384fa82d31d840a2c01d04c6096c00e826304aa05ec1778169050610b40a2815b08aa1272141c2d705aa17140a74169803a098c0b48145050612cc0b5428382d210b42f6845682d30074131825502f6053c3018169098109d61b9827482b7056c3a6427d846606820b5c9f302d504060978101042d09d616b82d308162752139c42f0b0509c61ef845e84cf0c4c2754263803a14540d841bb861e06ea00ec3b5003a2b5c00e82fd00ad0986287886084bf143c288886084bb10ec21782d684430bf43e44215806201ea106c4530979082e1a9875f01760e8411280fa82eb0dcc0ba4209836205da103c20704120a7414f420991fa0acc43b420791e223d4154887483cf13241a841e183fa017c47341cd8a82279a074c3dd09fd017e02f80e90ff505d61458174838b2adc0fe405f81d2017a0d8c3070ba1017e38b81eb0fc5007600e8701003a0ed4103830f036207141a984f105be00cc14989cb039a017c36141c5840e026418781e7003a0ed40d88209075e13c416f8033052607141cb86bf065a07320e2caed038a16dc05781e0841304cc103c46b003a0ed40d8820703b2024c08986c316d60d4c14581cd0626137408682d0840f007436481e715da16b41038b3b0d85081e08981e7003a1b2457685b70a3e05bc1038ab70dbd081e11380e90246086436b41e7803a1b8a0f0c51f0dc61b0c35d85490dad07660ec86f483b7066c0f041d986c21aea0e4c2270c8907164e5835106a6137c31741c18bae0d4206ec219068502be05b80ae81771cbc1b0884c803b06e405d81c50392007404c81c7155e0d4c5ae828b006e070200ec231003a0e541cb883b061e2aac0218295039a0d4c38f87eb105a07ac10c80dc803b08c41d781d9061e024400a8295039a0d4c4dc801d0a6907661d7823107420ed40dd81d9078226e429a85ad09be02745788a1106a107661a981cd05162d720e9c19f042d07260e280bb03920e5c40b41c984620ed40e4830f0122005455583af052a07341a989b90a6a137c04e8abc839b0ebc4e58a07068d07261188b651591071604a81c5038f0e541cb883a838b02ec0e2808d002a02dc14a81c106a62aba0e2c09504621e140468015016e0a540e08353159107061a684df14e506ee18a809a8177068c09980ba83730bf442240bb834e05bc55b83b1076a026c18a80bb0bae0d4459f81b189f613fc2418518835f175c52741ab872a0e5c3ad41a78226)))) (q (q (q (ReplayFast.packedGroup 6 0x25fc28f8a6d013e01e439e82670ea1027e1ce835b078216dc28f81b5017a07a404f40bd8f42092c3de409f873a0d6c1e085b10a6206dc10d87a1014a036a036c0630e01019e00380e90006019c1cb8859073a0d6c1e085ad0b6e25fc28f8a6d0e02027c0368770813f01bc39e824b0e8d019e1cb809f073a0d6c1e085af0b26019c03180990dee1b3c039c19b03de2c3453d4067813e0e5c1ce835b078216b44bf8a6d00ce08e40ac80630d8a085c0cf807280cf027c1cb839d06b60f042db851f00c61b64159811880070bf400180e9072e02f407b835b0c5e138c03386df072e0d6c57685b70a3e18bc26f86d104961b4c09386cc80cf03a41cb80f706b62bb42db851f0c5e138c0ba80bd00ce035412587bb00da1d3a06ac39706b618bc271879e80cf000c07480bd01ee0e5c1ad8aed0b6e147c31784df02ea089c09c824b04360c4409181e300ce1f6c093879480cf019c11c80d51365019e0338744827302f407b839702ea01bc39d40f7817a03a400386f902720e7c07b856f12fe201c4e3806f0ec903de3d7821b01ee048a09cc00301d2001c1cb83b5033215dc2b6813915d906661da8199033a04e604c8138833b0e5c31784df0fa6035411c803703b5066612587ae817b03a41cb8007017a027c1ad862f09c6018c36f40bd8006001c04f839702ea018c36180bd0d99027e03186f880070bf407480070006027c36b839706b605d41cb8aed0b6e147c3a480630f3a092c03687b8813f1fbc001c227073e0e5c0f58219036e0d6c37c8397073e07242bb821903d62bdc2b785e50d0a108c17d85710ac2089c0db836106b6147c279869d00c60674037876501e6009404f8003035a06642618b4e835b2bdc21184f301e60c5c01284e5013e17542ec830d0aba0e2c16e83c50919000e237847305c2163c26280028287269c04d40ff847603fa074c0e902860bf4371414381d2050c0c7c2fd0e01050e07482fd000e02e41cb8175031e09840038397028602e2090c12109f5063e446818f030308dc07f417989c60cf20b5c8a70dbd050e0ba86c281d303a40b5814305f620920a1c06f000e0e5c17d8b1710ae1dbc1ad8143014627a41e081e30e4e16c20b5c16b000e01bc1cb818082d703a4037800702d60bec1cb880f045605e41ad84e3137105e61cb8763143208a20b5c2fb072e001c0b58a870f1d05ae0ba876c82871dbc0a187dc82a301b403340e981d201e400380e9166a2074413839702f103a60a88827000e05445ad816b00c60e5c40e8ab5078216b42f288a70ff6019e11d8067002a010c068808908f603a20b5c397000e05440b58181903a05e60ba875482a3001c037839702f205441cb8b1706b60f042d685e502ea229c143874e82f32c5c0c085ad02f225fc3b389c7050e20220c0c397076a0f0411f813882f316b459d876482eb08c4335416b8eae1f0c0a1881e82a31dc43ef8859028708b4335412f8a162102096cb25013504761138310800f001c0fb4091812202aa022c4fd07b6011206ac12f01a1034e3b8850f0ea902ee17d876c815701a400a407b8a2a07b2003c071000d007651b8486801314044844007800e1f24004800700f6007417e86d280f71f6c28587de800f001c42282fd000e1c040038845003a001c14e401d803a002428483b500f5001e00380090a16210400e8469000e0024284871f0eba03cc05587ab0f1609544018b1f0a6e012c3e687ea8157223400e4007800e02ac00482fd02d102ae00e80ab000e0024285850904aa0bd441a8055017613f427d80630f9a2a5205dc30f06d6281427d825d168102ae00380090a161e52003c01d02a200241cf8509003a0ed403d800705fa002428484fd08fe11ec27d801d111a1aec36181d901560aa45bd40ab89ba1b5c0af86e504fa1b7a003c4fd08f6026400384f101a60bf435d86c30dae02ac2c1836b16f502ae26f84e701561b7a03dc4fb075e09640f3823f0466096c1c281b3013627e459f8a1e809708bc2798b58808313f423f888d023a13ec23d803304b208cc12d809103fe0054227812d0096053a016c17912e6057a006c0970511002600680090f9100460eb884080130034422801d02a2003401686f10eba0074006802d001201ec05d818102ae08bc1ca8387076a2b6429e8a73002217bc26f8489060603544148175008103561d783b51556001c10a8abc81770e543d481510e6a2aac18187a280f7003438f800d108a0ebc006801d00f60034016800916c609843ae407b86c2050c41d8aab01aa1d72016c00d0f920034422806f001a1d74016800d108213642f7853d166100b600687c9001a211400e806f001a00b41ca80bb00f608fc0d540bb847e1c7203dc3950a2a096412d82331676078c29783bb121e036c05088d5100100b6037875d0e3e01bc5b18143073e2aac016400d803a01ec28a800d01760d4c14284fd09f611ec23f84d301a613c404b829304e612fa05dc01d00f6003428a83b509f6289c487407b801a00c617a82fb1069003600e829f0a2a0a9c0188353076e0034016c35301761d7c11880fa801b0c3c27e8a0508f60034144802c80630a9c17e83af072e0aec54083c10b5a179415e816b1676122435e8b2100f606b41c88031035d0af617e87010577007414f81e78a2a08fc0f342a782a2007214fc209053a01bc17d829f054e) (ReplayFast.packedGroup 6 0xa40038b5f01a61c6413a822715921c12069c86d0012001c069872882730a944b440d3866613b400280b781a61cba03dc0b7069100a60d28079000605e409c8197001201ec284833300521f9c5af8705045a07b4391871702fa1cba0cdc3550e3901ee0048197000605e409c819b00f61c140ce85ad0506026439081d70e4906764bf8af4833704e400180090e0a1c5c4fb872e832f00240aa81970333143c397419782aa002400181390e0a02641998b5f0e460e545574195814e1c5a0c7c84b06be20d20c1c03701e1000e0c1818f0126000c394418f830620f20c4c83b06be20b204fc2fb013d060e049800682ff060c0c3817f0e71060e3a981830e6505e60bc87b882fb138c30a4179812605120bac0a7115d05ce00287f709c61f8a0adc5151159055e08386de82ab002438c4151801200a209cc06f027105160048710827304e436b82fd0fd504e60498139027f002435d4139812604e209dc7ad06be1e9a09cc009026f0bf438f412f89c6229c2bf8aa28243121426b84fe820b2d1408c4103809203a61b98188812f134c105400f801e025c109403380c600ca025cb45049500ce019804580d60342019c033008a03a44108033019a012a074cb550f2500ce3d88033008a03a428a846904b229ac27d825b043e133c0f1885f0fe208740cb81a90abe1f5c27981570ace03cc3b440338066202a074c7b10fe200cc037872b01d2142427d84cf10be20843b4880b163e158c31040e9843a217c4108769062e202a019c045050e01c45a1804501d220843b4885f0fae0e9c3d8803301af2ab42b74045808a216a050c3db14250116037804480cf028442f40458f62019c0498044814313b459b8004808b1da403380a1008a264c3c940a18142040c42f40d582be059c12640a180ce119c02240678f621da4022810500ce03545a9885f0e560e9c11a809914d611ac129865f03c629f41ed8a691016028406b8637007a0d4c16c8362820b011406a80670e56217c40581050a121f343c94105963e14f42f78a990fad019e06a804500ce1fc411a8163042e055442f872b09e62d4c079821d1016065c10741038fe2202c0b987d681ab0114436804500ce217c0be879280cf011442f8067074e1f5c0c181570209019e28481f0808b20842ac885b00e21514120851901aa089409080cd00ce27243d8821b062215bc4bf8aeb020601141c28363121d01161d7828b09fa28dc022410382061f42033c7b70f361fcc10d806681ab090409080cd034a0f4409782390432090409081eb034a089428c8545049215c42b080d509fa13ec26983db099e103c2fe8195035104be12081210a8a09940d28241026e04bc3e84137843206941208103025f146406a84fd09f62cb4450410390a6019c427406986e60b4a025c00b009601a401d404b8fae002c09b87b1025e002c02581030ed1012e42f84f302ae05fc10c822301e6012c284880b09fa065c2368552809703cc0d28b051016098c0258570825f002c097800b026f024c3f8412f834a04f401d804d0f25049e113857881ab146406a41218016018c28c80da81ef122c0c3894681b7024c04a80d589fa2a5427d40d389c61c5a052c42f09de116a005c72b1516002a039c22303ca065c135803280171cac54780730e5a1c6438f870d014a002c23883c50e2101ce396871f00c601ca052c71f00e201ce17f86ba80cf0e9c011405782b208e40e9400b8e321434397400981a600241ad80030016015c0338007076a146409040678a1e080a02bc1810016000c0038073107a04bc001835b073e019c1c48057001a1d2a039c00300e5027e18386be80e72a1c3c5400b8016071c099800b077a001c001883d06b60ed40e38073102e02643ae82650fd501ce28a812080af27dc40140418a2a0102006c8a7014a05e2005c0d300e6000c005846900ad002e0398509001213ec2678003000e015c3ae800b06fa1bc41818537105a164c190800d107501ce00188450006035406d800906b6027c31785af0b6e137c27185930a3e200c04c883b0f16049c03987c904961eaa074c06302a1036e06a8003000e20f404f85b70a3e07243f540d58006001c41e806708d2205a069c0031089019e0ba875c8013001c41e800380060024033825e817b07ac10c824480cf000c28484fd08f629d427d80670012143c1208007076a21641ad82f505fa20dc56b800d02a211ac1bf813b03c1019e001850909f6133c004850f072e001c42c877114da0bd429b88370b260034190884c8067086c1118638801300cc14e8033017a000c003850909fa13ec207848708c60fb41ed8067000e0ed42748005136a002205ec03300060bf405e8063028902f6031815a80cf0d6c09f4033817a000c28480070066286c413881d076a019c17e8ad680cf041c0a887fa806700cc4138003031e1424003800a8067001c001850909f6133c1cb803301a620741be82f50a6e20442c9800d00cd00ce00180070a1213ec267800b0172000c17e8509072e1b0c1be853716f6164c190800d0de9002e27d83b504b229ac12d8233136a2ca406384ed0082002c247800516be269444f88c715c206fa006c4fd09f611fc23d84d3001a00ca05ec1370005027e1ce865680db1d0c0c6873080cf0c8440d400385fa000c0748397000e019c0368859073a0d6c1e085ad0b6e)) (q (ReplayFast.packedGroup 6 0x1d240c28223074a025c57a8681040a14ec29e81e30a52156c2f7808102e200f408f80f103ba0dec26f8ae50fda0be43f440a781261f9204fc09300221b5a04bc3a50ce1021e008801b0083000c10886fa8037000c3f840118226006c00187d70022006e545801a8023006c008801300061da410c83a50ce22bd4284853709fa29d42aa846d000605943d8401b802201043a286d300ae006c04385650fb5021e1d182190a12260c3ed401b8fba006c3e382f70f95015e00187d680830044020808700ae1db417f875c810f1b0c02bc09504320e9402b8701010e13ec27e81a507ce072c05d86fc810f023404a85090dfa061c01d8087024e1b7a043c0b509e60e9407982190666061c54285ef0be21bc437a851f07320c2c123858f0d9a078c1d582db025613341c94057953a19c2008c01102b6015a030c0030d95015e0088041009b145c0874041802600a6001883e8027000c37d401180222a2c00440118dc6208c17f8816801f000c42f40099042000e0048003026e003a001c00f034e003c00880410372000c4fb80a68023000c0098011009a01040dc800313ee015c014801080af0c1c407404b82b208e40d080610095013624b804b847204044cc40298006004c02b8086801f000c025800f002200a40268b350411013600183b500260104380804d0b5a025c13486d6812f000c14184390d922bb4370404d80221794058898b0dad003e001804b000600440d2804d02ee02cc241820b012e04840ac800f14950136001804b009a1c0404f81a500061bd414185ad0bca1aec00884970006004c0588483041605645a48a4a8163000c0b5409f8006012c10440418006004c06981d0802300240088137013d004600180130022027c02080b100fa074408380a785fa200a04fc01100de1aec008806f0082000c00980b102ae0742020c1b90006012c38040118082027c00881a2813f1b0c008c09f00220bf404a80b6813f004404a813e809b07dc37c401183ee002405c8011027e1c440018009009a0bf40cd8b62802307dc05c80110006004c44680a7013e000c17e8123038e2b2204fc0a703ee000c3648a3315910046008876d013e00460bb822100060bf400882fd060e210a063c08b013502ce00986ba8083000c025402980521ae2003c43303b9000e00180070361000e003800302d1001e00185091159000e28480c70006220c0208009000d000e059804100061dea059c0b3018e142412d4007800e1ca2059c0b3000e02cc06381a50a12095c04a84fb167e00ec07080ed032502ce3c8804180820544020850900c6036a020c5090666031c234825901660024119814b008205d2063c009029606640a581548097012c06980b780121c7a025c04b0012034c147404b81a6001c004872901ae012c28a80d501a6001c00480f5018e02dc27681951165035e069804b0a2a09540048708809701c4025800901a61cba025c0d300121c6406a80d3000e002406b870f00c6012c38540d781a6002438f80d501a600241cb80d70212018c38640d781a6051206ac0d300de002438240d380c6004a057c0af069502ee28680f6801b0e8c00640ab850a0d8a053c225035d013613a800a807305e43db4009819a0022018c3af0381004e04a80650062004c05d8013007200c41a98355014e013405581fb0f21029e018803900262d5405340bb86a61e340fd8051030502ae0298182814f0d7c3c4403980620d4c00980d3014e036c046803903e609440b182170156035201cc08d002a11ac02980f100720b4a053c031031e0bec0c4404d80a60dcc01d8103052209fc22882d68063004c053804d01ae00c40b6404d80260134053c51504b603b4487404d8226013405d82fb10aa004c430884b014e119c407404d8226004c3ae8467107a20ec42280a71005004e02682fd0026052c371404d902e004e00987ab009a004c17e86d0809b013411283a10026034c09e8095007601243d5839701ba086407180d7027606dc0f181e50ee62a843cf40e382fa2aba06ec013033901360cf801381c6004c02682fd01a603a417d86fd01ba15bc1d081b281bb03740cb86cd0dbe136c40940e985fa1b5a071c04d0026044c5b4404d8026038c10d80d3027a00ec07480d7044a0e8417a85690b7201343c440e981c6004c08980d705ea1d6206bc03b0092025423580e8802704940d4884507421bc406b8012824b00ec04a846b0352038c0818189038e2aba091c3551075038e10d8113162e038c03e80b90346004c33882fd0ade25fc2f2897715de02740dc868509be1f24401812f0f15038e07180b9035a1c044fb86f1072e0bec08488130dfa1b7c36984db0d99038e04a8113024606ac092846b155e0d4c071803b009200d416941ab838e044c091808d155e2e041aa810901561f3a091cb17043606ac5b383c10b6e147c125803b0eca1dc4083862f02461d3c3a284df03c61c52084c24b155e04242b741b3955a1c020d7c231045a1f0a0d6c1130d8506a6089875c833f044c39d410992fe17940848b32833b034c3ce406d82fe01b2093c219024d065e0cb86d2825f07d454f412783ca049a053c0a7025d065e12586d082fb1ebc1aa87ac81a7024c014c0d30a1200240038029033227240ba886d0e3105d639483b506fe2d7c38284ed018e02dc0ba871681a70264004872f0012) (ReplayFast.packedGroup 6 0x22011c9cd0011006e011801b0de100f608684568053130425f82ef012a01744d6837908210026023802900120a1c01e400980fa002201ec09d0051006e03f80230df9000e53b8002802712e4013400388ce000a007c45d03ea043400940038006003a003c45b0896001a009c011000e115a008c10d132d003e009800980520164020800901d222b4284889d0022006c06e8219049215bc4bf803d15b2003a03cc11302de002c0c080bb00f2080405888ce817701bc36640b183020452054c0a9019202cc4b640a992ce02fc4ac402381aa008c420409790ea03044784093895e1284049405780ae12bc250893b01a62212049c93b0166250202bc05701660304447405792b2034c44b404f809e015a044c9db1536021e2eb806680af20740a5800b10b2022402b806f00c6021c39b824f00e21e62044c04501f1021e02b818d00de2a742a5876480af2a2c42a404b809621d4064887a809702c406988f4807313d4198402d81b61e42013c08901ad005e00b88f5016623f200bc0c9017e23c2008c06509fa142427f80e10022005c24f888d005a038c01380390176024c04382190215009e41584170095005e0c8805709fa13fc0ae815901c208d404b80f50996005c0548129004d023e01a808e81fb056411c898b028501861bd806081f72244059889881ef13bc4cb40f589ea292a06cc1df01b101e603c877681b71dfc271879681b316ac0ee40898192022447940d7920a029c47a402385f2008a06ac3050045034e157802281930ab401140c586ba008a060c2a5004502fe1518022816f0a8401140b38536008a058c2b90045022615a802280f701ec04440ab8a1a0472053c2ab0045027e49884a9125d01b60bf806d0e7d027624f802c812f056411a8216807f00fc011409580ce0bbc25f408f8862023603482968113254c253892e810312bc253895480ff0bdc011407b896201ea019c14708b9007e019801f11b101ce01180c500e501ee251893280eb104420a827a80e721d415288f080bb0b5c02e802280cf0b54103802280b3127c07f802c804b09b40114019844e04642b785e503d60e9c1328ae5004a027426f80190171013e5478002804720dc027881100b21bac0398759074e01d43d3821b00ce20d401180710f8901d602c80630dd501ce02c806f0dd5013e547804e80b320b402c80679516013a010c3ab02de04b40dd85d705d60082016c02d013e0186023804d80fa0042016c061009a00b401e406180060184456808c80c303d428480610006019c05880d301aa036c05b8105014d019e28480090026036c00d8219062e003a030c5150119017e0a4845c80bb03dc06c80fb1125016e4308a6f101d00c637e805d0dc50086018823b046e08f4089802d07620ccc037807501fa01fc328831500b60d4409a808f03fa017c47588e5118221cc01088ce80bb143438040018852000202cc2ff106900c61f8802d8266060402380e102260ec4014805d00f200c401681fd040208ec22a807f164a269c16f82eb16fe057a018c0e1022627e2016c047030200a402e807905160a64235811301c601f4070833300ea00b414682d508aa01840988867125224ac434891f167a16d44c4891b012a025c2d38073039900b6023802908d601740338079051601f4070811307620b3c03f8059062a2c9401882df05d600b459f84c7047613741068088805b082c09e802d029a073c4be40678516011c03e811316320b4422a805880bb011c0c080290226002c071807d01c20ec41c280ab00ba142402784fb09fa00fc1f383dd08fe03240bd838f0b06030408b81fd1111017608980ab070a11ac02381810052038c070806700f613fc105847b096a12e404081fd047601e4060815f16020684149805c810324b408080090316020203dc11301560e14005818101c6011c03e80e107ce035c55b8b3f00f602fc027803f00b6222203dc11300160604071804700fa0ec403c807b022e267444481d5007e02ca06bc0e1022606040e24067822602ac1c28047030200a407180e1076213ec4a884fd07ce0f740fe847f01920304033406181ae0182080c10112920ad44a5410185560ab44a640fb81ee0a8c44d40f781b20ad4150889481b30ae415b8138817b032c001409185621db4536897f0ade089437e80630482210443080d9109602643fa80bd01220ffa06cca6d0a72147429885370b26028c1d2830b06ae26341cc831f06760364270826d04de2762078c08d0a2e208a076c35701d901de1b7807681db07ac34d40e381c6027a074c0e30022027a071c00903d6006c070c0db008f000c0094033895e129c258896e800306f426185d309ca00042ed8551008d000e00180328017000c00540dd80061daa06dc0030421035e001877481ab000c57f40d380061b7205dc0030e8102de00187e08167000c3fe40b180061fe2053c0031019027e001872a812f000c3bc409580061e02049c0030f7d0236001885a810f000c3ec408180061e9203bc3a701f501a6174833e80cf0e3c0bd404f800620ca008c04f002229dc05c404f8026023400a809508d6004405c800310920a5402780688023004403b803a809b000c033403d80061da2008c01101261ee4043804d022600f40498011066613b40b9403d8022027c0538087002200f428480cb010d00f601d80b50126))) (q (q (ReplayFast.packedGroup 5 0x18401a400180c203bc07380130002003c01a400180260184077800108ba00d2000c06101de07e401a80130176018413c80ef0162037c07b803d009e01fc000805a802702ec030827901de0044058801301be025a009c06700520bbc00984bc80230184059802b016202ec00f80eb0021007e06480df0b5601ac21b84bd003e2104038803905c60094492862b12dd00ae030801300810046069887680030004008801f05de01240334011804e000424f803b007a10c413b80568003012401b8027000202a400f802f005610da000c049006e127c013805f002200ec01e845d00660504489843107ce01441c08333000224fc05989388003129c0408971123a00044934037806e01260138278806f127c0138037007600f42188092806f12a400f8027006e12bc49b80b3005624f201bc49f004e0e04024805108ba007c21b8016804f0184036802700aa0b3c01b80d50402090c257809e806f009c167809506a60184057802700aa024406a824300f2208c3b6869b0011009e046806d00c200dc01384af095a1284443806f110900de03080b7006e026c0458063011100de07480c100c202340058027006e033c46788dd00ba12644f88058806f018401b806d094213f4455806f818601ba074c08d00da12bc013c063004d030626784fe812b0274260408d813a13f2037c2eb008d01b603080b70122236403180d5015e13f404e8027011a01bc038806c81230184005408d818627e400480a31152011c25382eb116101f600580bb04f1013e07d80d30182256a021c431007900ee216803c806b00ec52c8067006a010a01dc27900ce00d401d8069070100e617180c91285009e03080af001613f4032807d001202440784013813a1044009801b012a005a009c01300fe006a009c013006a0232009c0390026009c01e8431009d009e01c80268027004c01cc9af01d200e204ac4b900fe00f2027c095009d016602c88d105c62362001c0a70005013e47980b311f5002602780088033006400440218042002203bc077001103a61c6800881c72a7400440e18222002206ec6510011036e545800881af0f1c00440d595260022065c9fd0011031e500800881870f0c00440bf86d2002205dc377001102de1ba800881630dc400440af86de0022053c3ab00110276289800880a7145c00440038012000c029809d11f6046c13c80b311e5027600180530012046c13c8095816e029c47840038012014c02880950bbe10c4001838d08b609c405740958012014c08d8279004d01fe03183da80f7090c100807a80bb236425488d680b301f445a88d110e2030c45f404787260c9406340418196) (ReplayFast.packedGroup 4 0x36c00086fd0a1a005436180210172004400d402181b6000400f800b0dfa143400a86c315e603b405186df0dae191c4c586d2802b000400f800b0632005437c801d81b600041208701006203fc57986de8033000410c8018802f29b4361401582260082008c23100ed000605380c7017a00440388053014e035c03580d100c6029c000802707b6298c0e58167002a005c20382c30039005e00f8153029e070c0fe4015803e028403d87948023018c00080550f2a1dcc0b0849f003e005c0118011014e01ac0688015008e022c2328487080e020c04340178046000402280268003020c000807500e50006011808f0046000403a8069002d001607e806480030004002401f80460006066806100fa0184000800381b6007a000c02300c200940008002804b036c00d401f80e6010c02540139006138c4224009801202e2008c9ad016e1042007c0b70045001e05382f2800b0e04020809d016e006c05b80050b9e020c01a4005810602dc05f800501be01ca002c0b70069000603080b10002001c0078051014a00b4002400f80c202c400880078106004a000c01f0002003c030802501ca0144003809d0109009603080b10023037c05d82770022025a007c061003e003c05a80ad0029007e05d806104f2000405880610026039406c80168027)) (q (ReplayFast.packedGroup 3 0x240118353000a0134005830b001a004c17f880f01fe1db2009c75d01fe200a002c3530012001406d801110c2001e17f8844800b0044026800b01b60044000823109e60e94079830b009a028c1be8413162614e429f84890a3a0cec140800705b60e2c1cc88410026075c00287c88023029c07080010dc6000400886f5002a036c0008701048200c400886f500321b7c00b800b0a66032c05c40178226005a00cc0ff002f000436180db00020904018870100221bd400f800b0032005604c86d6802300043808011003e002a008c0db00021bf400886d1015615bc4bf801501ba1be400e8016802b036c000801a8023) (q (ReplayFast.packedGroup 1 0x32c00480c5007e21e41958002800b001406e8011000209e402687610005001606d8011000a212c17f883a800b0044002800701b62182002c01101b6) (ReplayFast.packedGroup 0 0x1c60014007800300020044026876080070044026800b000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16385 : (runProg 6 (evenMask 217) (s16385,get4 s16385 0) p16385).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h20 h40 h60 h71 h78 h80 h88 h102 h103 h104 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u29 := Z1466
  have u93 := Z1467
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u74 := (R (R (R (R u78 (R Z720 u77 77) 78) u80 80) u94 94) u110 110)
  have u70 := (R (R (R (R u78 (R Z721 u77 77) 78) u80 80) u94 94) u110 110)
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u69 := (R u71 (R u70 (R u65 Z221 65) 70) 71)
  have u6 := (R u70 Z247 70)
  have u10 := (R u74 Z459 74)
  have good : Claims4 f s16385 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5673 u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1465 u124 124),(R u49 Z2529 49),Z4056⟩,⟨⟨(R (R (R Z374 u6 6) u7 7) u16 16),(R (R Z6792 u16 16) u80 80),(R (R (R Z374 u6 6) u7 7) u16 16),(R (R (R Z374 u6 6) u7 7) u16 16)⟩,Z1765,Z2773,(R (R Z4580 u60 60) u124 124)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z7459 u16 16) u80 80),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u40 Z2047 40),Z3216,(R (R (R Z4902 u60 60) u124 124) u127 127)⟩,⟨Z1204,(R Z2292 u124 124),Z3642,(R Z5368 u20 20)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5744 u60 60) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u29 Z1554 29),(R u49 Z2579 49),(R (R Z4242 u60 60) u124 124)⟩,⟨⟨Z518,(R (R Z7303 u16 16) u80 80),Z518,Z518⟩,(R u40 Z1823 40),(R u40 Z2843 40),(R (R Z4684 u60 60) u124 124)⟩,⟨⟨(R Z958 u20 20),Z7581,(R Z958 u20 20),(R Z958 u20 20)⟩,(R Z2159 u10 10),Z3351,Z5038⟩,⟨(R u93 Z1293 93),(R u45 Z2386 45),Z3733,(R Z5453 u127 127)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z5811 u60 60) u102 102) u124 124),(R Z164 u20 20),(R Z164 u20 20)⟩,Z1606,Z2628,Z4354⟩,⟨⟨Z557,(R (R Z7412 u16 16) u80 80),Z557,Z557⟩,Z1848,(R (R Z2892 u88 88) u104 104),Z4780⟩,⟨⟨Z1025,(R Z7656 u88 88),Z1025,Z1025⟩,Z2220,Z3488,Z5230⟩,⟨Z1383,(R Z2458 u16 16),Z3799,(R (R Z5539 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z193 u66 66),(R (R (R Z5870 u60 60) u124 124) u127 127),(R Z193 u66 66),(R Z193 u66 66)⟩,(R u49 (R u1 Z1678 1) 49),(R u49 Z2682 49),(R Z4466 u127 127)⟩,⟨⟨(R u74 Z594 74),(R (R (R Z7433 u16 16) u80 80) u88 88),(R u74 Z594 74),(R u74 Z594 74)⟩,(R u40 Z1927 40),Z3016,Z4852⟩,⟨⟨Z1095,Z7749,Z1095,Z1095⟩,Z2255,Z3564,Z5298⟩,⟨Z1412,(R u113 Z2509 113),Z3868,Z5593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5697 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u29 Z1472 29),(R u113 Z2550 113),(R Z4087 u102 102)⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z6832,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,(R Z1791 u39 39),Z2787,(R Z4603 u102 102)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z7470 u16 16) u80 80),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u40 (R Z2053 u39 39) 40),Z3264,(R (R (R Z4949 u20 20) u60 60) u124 124)⟩,⟨Z1211,(R u45 Z2298 45),Z3671,(R (R (R Z5379 u20 20) u60 60) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5754 u102 102),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u29 Z1565 29),(R u49 Z2590 49),(R Z4258 u20 20)⟩,⟨⟨Z536,(R Z7338 u88 88),Z536,Z536⟩,Z1828,(R u40 Z2852 40),(R (R Z4710 u60 60) u124 124)⟩,⟨⟨Z969,(R Z7633 u88 88),Z969,Z969⟩,(R u74 Z2172 74),Z3395,(R (R Z5044 u60 60) u124 124)⟩,⟨(R Z1330 u10 10),(R u109 Z2409 109),Z3741,(R Z5474 u102 102)⟩⟩,⟨⟨⟨Z172,(R (R Z5844 u60 60) u124 124),Z172,Z172⟩,(R Z1629 u16 16),(R (R Z2653 u20 20) u60 60),Z4374⟩,⟨⟨Z562,(R (R Z7419 u16 16) u80 80),Z562,Z562⟩,Z1858,(R u113 Z2927 113),(R (R Z4790 u20 20) u102 102)⟩,⟨⟨Z1035,Z7690,Z1035,Z1035⟩,Z2237,Z3495,(R (R Z5244 u60 60) u124 124)⟩,⟨Z1392,(R (R Z2484 u80 80) u110 110),Z3821,(R (R (R Z5556 u60 60) u102 102) u124 124)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z6451 u88 88),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u113 (R u65 Z1704 65) 113),(R u113 Z2720 113),(R (R Z4503 u60 60) u124 124)⟩,⟨⟨(R u74 Z605 74),(R (R Z7439 u16 16) u80 80),(R u74 Z605 74),(R u74 Z605 74)⟩,(R u103 (R u71 Z2016 71) 103),(R (R Z3046 u124 124) u127 127),Z4864⟩,⟨⟨(R u70 Z1140 70),Z7776,(R u70 Z1140 70),(R u70 Z1140 70)⟩,Z2269,Z3591,(R (R Z5304 u60 60) u124 124)⟩,⟨Z1419,(R u113 Z2513 113),Z3882,(R Z5616 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5714 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u93 Z1489 93),(R u113 Z2554 113),(R Z4118 u127 127)⟩,⟨⟨(R u78 (R u74 Z492 74) 78),Z6846,(R u78 (R u74 Z492 74) 78),(R u78 (R u74 Z492 74) 78)⟩,Z1800,Z2817,(R (R (R Z4612 u60 60) u102 102) u124 124)⟩,⟨⟨(R Z906 u20 20),(R (R Z7477 u16 16) u80 80),(R Z906 u20 20),(R Z906 u20 20)⟩,(R u109 Z2115 109),Z3284,(R (R Z4976 u60 60) u124 124)⟩,⟨Z1221,(R u109 Z2322 109),Z3707,(R (R (R Z5405 u20 20) u60 60) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5776 u60 60) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u29 Z1569 29),(R u113 Z2604 113),(R Z4294 u20 20)⟩,⟨⟨Z544,Z7388,Z544,Z544⟩,Z1833,(R u40 Z2859 40),(R Z4720 u127 127)⟩,⟨⟨Z985,(R Z7638 u88 88),Z985,Z985⟩,(R Z2183 u110 110),Z3434,Z5208⟩,⟨(R u74 Z1347 74),(R u109 Z2421 109),Z3760,(R (R Z5500 u60 60) u124 124)⟩⟩,⟨⟨⟨Z184,(R (R Z5854 u60 60) u124 124),Z184,Z184⟩,Z1639,Z2666,(R (R Z4410 u60 60) u124 124)⟩,⟨⟨Z574,(R (R (R Z7424 u16 16) u80 80) u88 88),Z574,Z574⟩,(R Z1865 u104 104),(R Z2970 u60 60),(R (R Z4810 u60 60) u124 124)⟩,⟨⟨(R Z1040 u88 88),Z7717,(R Z1040 u88 88),(R Z1040 u88 88)⟩,Z2241,Z3506,(R Z5257 u127 127)⟩,⟨Z1403,(R u49 Z2491 49),Z3847,Z5572⟩⟩,⟨⟨⟨(R u103 (R u71 Z336 71) 103),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u103 (R u71 Z336 71) 103),(R u103 (R u71 Z336 71) 103)⟩,Z1733,Z2750,Z4540⟩,⟨⟨(R Z616 u80 80),(R (R Z7444 u16 16) u80 80),(R Z616 u80 80),(R Z616 u80 80)⟩,(R u103 (R u71 Z2023 71) 103),(R (R Z3050 u124 124) u127 127),(R (R (R Z4873 u60 60) u102 102) u124 124)⟩,⟨⟨(R Z1169 u7 7),Z7843,(R Z1169 u7 7),(R Z1169 u7 7)⟩,Z2275,Z3615,(R (R (R Z5311 u60 60) u124 124) u127 127)⟩,⟨Z1444,(R u113 Z2517 113),Z3886,(R (R Z5644 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5724 u102 102) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u29 Z1501 29),(R u113 Z2558 113),Z4216⟩,⟨⟨(R u78 (R u74 Z504 74) 78),Z6854,(R u78 (R u74 Z504 74) 78),(R u78 (R u74 Z504 74) 78)⟩,Z1818,(R u103 Z2829 103),(R (R Z4663 u60 60) u124 124)⟩,⟨⟨(R Z932 u66 66),(R (R Z7486 u16 16) u80 80),(R Z932 u66 66),(R Z932 u66 66)⟩,Z2136,(R (R Z3315 u124 124) u127 127),(R (R Z5009 u60 60) u124 124)⟩,⟨(R u29 Z1261 29),(R u45 Z2334 45),Z3722,Z5425⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5796 u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u93 Z1590 93),(R u113 Z2614 113),(R (R Z4310 u20 20) u127 127)⟩,⟨⟨Z548,(R (R Z7404 u16 16) u80 80),Z548,Z548⟩,(R u40 Z1837 40),Z2877,Z4738⟩,⟨⟨Z1018,(R Z7647 u88 88),Z1018,Z1018⟩,Z2199,Z3463,Z5218⟩,⟨Z1360,(R u40 Z2443 40),Z3773,(R (R Z5518 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z188 u66 66),(R (R (R Z5861 u60 60) u124 124) u127 127),(R Z188 u66 66),(R Z188 u66 66)⟩,(R (R (R Z1656 u80 80) u88 88) u94 94),(R Z2676 u124 124),(R Z4435 u102 102)⟩,⟨⟨(R (R Z587 u10 10) u16 16),(R (R (R Z7429 u16 16) u80 80) u88 88),(R (R Z587 u10 10) u16 16),(R (R Z587 u10 10) u16 16)⟩,(R Z1870 u104 104),(R u126 Z2990 126),(R Z4837 u127 127)⟩,⟨⟨(R u93 Z1070 93),Z7736,(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2247,Z3538,(R (R Z5274 u60 60) u124 124)⟩,⟨Z1408,(R u49 Z2505 49),Z3856,(R Z5580 u127 127)⟩⟩,⟨⟨⟨(R u103 (R u71 Z346 71) 103),(R (R Z6786 u16 16) u80 80),(R u103 (R u71 Z346 71) 103),(R u103 (R u71 Z346 71) 103)⟩,(R (R Z1760 u66 66) u102 102),(R Z2760 u62 62),(R Z4550 u127 127)⟩,⟨⟨(R Z747 u16 16),(R (R Z7452 u16 16) u80 80),(R Z747 u16 16),(R Z747 u16 16)⟩,(R u40 Z2043 40),(R u126 (R (R Z3206 u94 94) u125 125) 126),(R (R Z4891 u60 60) u124 124)⟩,⟨(R u71 Z1190 71),Z2283,Z3619,(R Z5347 u20 20)⟩,⟨Z1453,(R u49 Z2524 49),(R (R Z4038 u60 60) u124 124),Z5658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5677 u60 60) u102 102) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u29 Z1468 29),(R u49 Z2531 49),(R Z4058 u20 20)⟩,⟨⟨(R u71 (R u70 Z380 70) 71),Z6809,(R u71 (R u70 Z380 70) 71),(R u71 (R u70 Z380 70) 71)⟩,(R Z1787 u39 39),(R u126 Z2775 126),(R Z4588 u127 127)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z7460 u16 16) u80 80),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u40 Z2048 40),Z3234,Z4932⟩,⟨Z1205,(R Z2293 u124 124),Z3644,(R (R (R Z5370 u20 20) u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5747 u60 60) u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u29 Z1555 29),(R u49 Z2586 49),(R (R Z4243 u60 60) u124 124)⟩,⟨⟨Z519,(R (R Z7305 u16 16) u80 80),Z519,Z519⟩,(R u40 Z1824 40),(R u40 Z2846 40),(R (R Z4698 u60 60) u124 124)⟩,⟨⟨(R Z959 u20 20),Z7590,(R Z959 u20 20),(R Z959 u20 20)⟩,Z2164,Z3352,(R (R Z5039 u60 60) u124 124)⟩,⟨Z1304,(R u45 Z2394 45),Z3735,(R Z5464 u102 102)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5813 u102 102) u127 127),(R Z165 u20 20),(R Z165 u20 20)⟩,Z1624,(R Z2649 u60 60),(R (R Z4358 u60 60) u124 124)⟩,⟨⟨Z559,(R (R Z7413 u16 16) u80 80),Z559,Z559⟩,Z1852,(R u49 Z2895 49),(R (R Z4781 u60 60) u124 124)⟩,⟨⟨Z1029,(R Z7673 u88 88),Z1029,Z1029⟩,Z2223,Z3489,Z5231⟩,⟨Z1388,Z2467,Z3800,(R Z5541 u127 127)⟩⟩,⟨⟨⟨(R u78 (R u70 Z287 70) 78),(R (R Z6235 u16 16) u80 80),(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,(R u49 (R u1 Z1679 1) 49),(R u113 Z2708 113),Z4476⟩,⟨⟨Z599,(R (R Z7434 u16 16) u80 80),Z599,Z599⟩,(R u40 Z1936 40),Z3018,(R (R Z4856 u60 60) u124 124)⟩,⟨⟨Z1108,Z7750,Z1108,Z1108⟩,Z2257,Z3566,Z5299⟩,⟨Z1413,(R u113 Z2510 113),Z3875,(R (R Z5595 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5699 u60 60) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u29 Z1475 29),(R u113 Z2551 113),(R (R Z4110 u60 60) u124 124)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z6839,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,(R u103 Z1796 103),Z2796,(R Z4606 u102 102)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z7471 u16 16) u80 80),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u45 Z2084 45),Z3272,Z4960⟩,⟨Z1215,(R u45 Z2312 45),Z3689,(R (R (R (R Z5387 u20 20) u60 60) u102 102) u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5757 u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u29 Z1566 29),(R u49 Z2591 49),(R Z4270 u20 20)⟩,⟨⟨Z538,(R Z7339 u88 88),Z538,Z538⟩,(R u40 Z1829 40),Z2853,(R (R Z4711 u60 60) u124 124)⟩,⟨⟨Z970,(R Z7634 u88 88),Z970,Z970⟩,(R u74 Z2177 74),Z3422,(R (R Z5048 u60 60) u124 124)⟩,⟨(R u74 Z1341 74),(R u109 (R u103 Z2410 103) 109),Z3756,(R (R (R Z5478 u60 60) u102 102) u124 124)⟩⟩,⟨⟨⟨Z173,(R (R Z5847 u60 60) u124 124),Z173,Z173⟩,(R Z1630 u16 16),(R (R Z2654 u20 20) u60 60),Z4378⟩,⟨⟨Z563,(R (R Z7421 u16 16) u80 80),Z563,Z563⟩,Z1859,(R u113 Z2928 113),(R Z4794 u20 20)⟩,⟨⟨(R Z1036 u88 88),Z7691,(R Z1036 u88 88),(R Z1036 u88 88)⟩,Z2238,Z3498,(R Z5249 u102 102)⟩,⟨Z1393,(R (R (R Z2485 u80 80) u104 104) u110 110),Z3823,(R (R Z5558 u102 102) u127 127)⟩⟩,⟨⟨⟨(R u103 (R u71 Z333 71) 103),Z6766,(R u103 (R u71 Z333 71) 103),(R u103 (R u71 Z333 71) 103)⟩,(R u113 (R u65 Z1705 65) 113),(R Z2731 u125 125),(R (R Z4504 u60 60) u124 124)⟩,⟨⟨(R u74 Z606 74),(R (R Z7440 u16 16) u80 80),(R u74 Z606 74),(R u74 Z606 74)⟩,(R u103 (R u71 Z2019 71) 103),(R (R Z3047 u124 124) u127 127),(R (R Z4865 u60 60) u124 124)⟩,⟨⟨(R (R Z1143 u88 88) u94 94),Z7781,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,Z2270,Z3595,(R Z5306 u127 127)⟩,⟨Z1425,(R u113 Z2514 113),Z3883,(R (R (R Z5622 u60 60) u102 102) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5718 u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u93 Z1490 93),(R u113 Z2555 113),(R Z4120 u127 127)⟩,⟨⟨(R u78 (R u74 Z497 74) 78),Z6849,(R u78 (R u74 Z497 74) 78),(R u78 (R u74 Z497 74) 78)⟩,(R u103 Z1808 103),(R u103 Z2819 103),Z4651⟩,⟨⟨(R Z907 u20 20),(R (R Z7481 u16 16) u80 80),(R Z907 u20 20),(R Z907 u20 20)⟩,(R u109 Z2121 109),(R u126 Z3304 126),(R (R Z4988 u60 60) u124 124)⟩,⟨(R Z1224 u20 20),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),Z3708,(R (R (R Z5409 u20 20) u60 60) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5780 u60 60) u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u93 Z1580 93),(R u113 Z2605 113),(R Z4298 u20 20)⟩,⟨⟨Z545,Z7397,Z545,Z545⟩,Z1834,Z2867,(R (R (R Z4726 u60 60) u124 124) u127 127)⟩,⟨⟨Z986,(R Z7639 u88 88),Z986,Z986⟩,Z2189,Z3437,Z5211⟩,⟨(R u74 Z1349 74),(R u109 (R u103 Z2423 103) 109),Z3762,(R (R Z5503 u60 60) u124 124)⟩⟩,⟨⟨⟨Z185,(R Z5856 u127 127),Z185,Z185⟩,(R (R (R Z1653 u80 80) u88 88) u94 94),Z2667,(R (R Z4412 u60 60) u124 124)⟩,⟨⟨Z575,(R (R (R Z7425 u16 16) u80 80) u88 88),Z575,Z575⟩,(R Z1866 u104 104),(R u126 Z2978 126),(R (R Z4823 u60 60) u124 124)⟩,⟨⟨(R Z1041 u88 88),Z7719,(R Z1041 u88 88),(R Z1041 u88 88)⟩,Z2242,Z3527,Z5264⟩,⟨Z1404,(R u49 Z2496 49),Z3850,(R (R Z5574 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u71 Z343 71),(R (R Z6782 u16 16) u80 80),(R u71 Z343 71),(R u71 Z343 71)⟩,Z1735,Z2753,(R (R Z4542 u60 60) u124 124)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z7446 u16 16) u80 80),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R (R u103 Z2024 103) u104 104),(R u45 (R u29 Z3121 29) 45),(R (R Z4875 u102 102) u127 127)⟩,⟨Z1170,Z2277,Z3616,(R (R (R Z5324 u20 20) u60 60) u124 124)⟩,⟨Z1445,(R u113 Z2518 113),Z3975,(R Z5646 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z5735 u60 60) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u29 Z1502 29),Z2575,(R Z4219 u102 102)⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z6863,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,(R u40 Z1819 40),(R u103 Z2832 103),(R (R Z4664 u60 60) u124 124)⟩,⟨⟨(R Z933 u66 66),(R Z7501 u88 88),(R Z933 u66 66),(R Z933 u66 66)⟩,Z2150,Z3318,(R (R Z5018 u60 60) u124 124)⟩,⟨(R u93 Z1281 93),Z2382,Z3724,Z5438⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5799 u60 60) u102 102) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u93 Z1591 93),(R u113 Z2615 113),Z4326⟩,⟨⟨Z551,(R (R Z7407 u16 16) u80 80),Z551,Z551⟩,Z1838,(R Z2887 u104 104),(R (R Z4748 u60 60) u124 124)⟩,⟨⟨Z1019,(R Z7648 u88 88),Z1019,Z1019⟩,Z2211,Z3464,(R (R Z5219 u60 60) u124 124)⟩,⟨Z1368,(R u40 Z2446 40),Z3793,(R (R Z5529 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z189 u66 66),(R (R Z5863 u60 60) u124 124),(R Z189 u66 66),(R Z189 u66 66)⟩,(R (R (R Z1658 u80 80) u88 88) u94 94),(R Z2678 u124 124),Z4443⟩,⟨⟨(R (R Z588 u10 10) u16 16),(R (R (R Z7430 u16 16) u80 80) u88 88),(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,Z1871,(R u126 Z2991 126),Z4839⟩,⟨⟨(R u93 Z1077 93),Z7739,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2249,Z3540,(R Z5278 u102 102)⟩,⟨Z1409,(R u113 Z2506 113),Z3857,(R (R Z5581 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u71 (R Z347 u69 69) 71),(R (R Z6787 u16 16) u80 80),(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,(R (R Z1761 u66 66) u102 102),(R u126 Z2762 126),(R Z4552 u127 127)⟩,⟨⟨(R (R Z748 u7 7) u16 16),(R (R Z7454 u16 16) u80 80),(R (R Z748 u7 7) u16 16),(R (R Z748 u7 7) u16 16)⟩,(R u40 Z2044 40),(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),(R (R Z4895 u60 60) u124 124)⟩,⟨(R u71 Z1193 71),Z2286,Z3620,(R (R (R Z5349 u20 20) u60 60) u124 124)⟩,⟨Z1456,(R u49 Z2525 49),(R (R Z4039 u60 60) u124 124),(R (R Z5660 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5693,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u29 Z1470 29),(R u49 Z2532 49),Z4066⟩,⟨⟨Z406,(R Z6825 u88 88),Z406,Z406⟩,(R Z1788 u39 39),(R u126 Z2778 126),(R Z4594 u102 102)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z7468 u16 16) u80 80),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u40 Z2049 40),Z3235,(R (R Z4934 u60 60) u124 124)⟩,⟨Z1209,(R Z2294 u124 124),Z3649,(R (R Z5373 u20 20) u102 102)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5749 u127 127),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u29 Z1556 29),(R u49 Z2587 49),(R (R Z4244 u60 60) u124 124)⟩,⟨⟨Z522,(R (R Z7306 u16 16) u80 80),Z522,Z522⟩,(R u40 Z1825 40),Z2847,(R (R Z4699 u60 60) u124 124)⟩,⟨⟨(R Z960 u20 20),Z7618,(R Z960 u20 20),(R Z960 u20 20)⟩,(R u74 Z2166 74),Z3357,(R Z5041 u127 127)⟩,⟨Z1307,(R u45 Z2395 45),Z3737,Z5468⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (R (R Z5815 u60 60) u102 102) u124 124) u127 127),(R Z166 u20 20),(R Z166 u20 20)⟩,(R Z1627 u16 16),(R Z2651 u20 20),(R (R Z4360 u60 60) u124 124)⟩,⟨⟨Z560,(R (R Z7414 u16 16) u80 80),Z560,Z560⟩,Z1853,(R u49 Z2907 49),(R Z4783 u127 127)⟩,⟨⟨Z1030,(R Z7674 u88 88),Z1030,Z1030⟩,Z2224,Z3491,(R (R Z5232 u60 60) u124 124)⟩,⟨Z1390,(R (R Z2482 u104 104) u110 110),Z3811,(R (R Z5548 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z296 u66 66) u69 69) 70) u102 102),(R (R Z6311 u16 16) u80 80),(R (R u70 (R (R Z296 u66 66) u69 69) 70) u102 102),(R (R u70 (R (R Z296 u66 66) u69 69) 70) u102 102)⟩,(R u113 (R u65 Z1695 65) 113),(R u113 Z2713 113),Z4487⟩,⟨⟨Z600,(R (R Z7435 u16 16) u80 80),Z600,Z600⟩,(R Z1949 u6 6),(R Z3023 u60 60),(R Z4859 u102 102)⟩,⟨⟨(R Z1119 u6 6),Z7753,(R Z1119 u6 6),(R Z1119 u6 6)⟩,Z2260,Z3575,(R (R Z5300 u60 60) u124 124)⟩,⟨Z1414,(R u113 Z2511 113),Z3880,(R (R Z5605 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5701 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u29 Z1476 29),(R u113 Z2552 113),(R (R Z4111 u60 60) u124 124)⟩,⟨⟨(R u78 (R u74 Z486 74) 78),Z6841,(R u78 (R u74 Z486 74) 78),(R u78 (R u74 Z486 74) 78)⟩,(R u103 Z1797 103),(R Z2810 u39 39),(R Z4608 u102 102)⟩,⟨⟨Z883,(R (R Z7472 u16 16) u80 80),Z883,Z883⟩,Z2107,Z3273,(R (R Z4963 u60 60) u124 124)⟩,⟨Z1216,(R u109 Z2318 109),Z3690,(R (R (R Z5400 u20 20) u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5758 u60 60) u102 102) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u29 Z1567 29),(R u113 Z2602 113),(R (R Z4278 u20 20) u102 102)⟩,⟨⟨Z541,Z7346,Z541,Z541⟩,(R u40 Z1830 40),(R u40 Z2854 40),(R (R Z4712 u60 60) u124 124)⟩,⟨⟨Z972,(R Z7636 u88 88),Z972,Z972⟩,(R u74 Z2178 74),Z3430,(R (R Z5051 u60 60) u124 124)⟩,⟨Z1342,(R u109 Z2412 109),Z3758,(R (R Z5491 u60 60) u124 124)⟩⟩,⟨⟨⟨Z175,(R (R (R Z5851 u60 60) u124 124) u127 127),Z175,Z175⟩,(R Z1631 u16 16),Z2660,Z4384⟩,⟨⟨Z565,(R (R Z7422 u16 16) u80 80),Z565,Z565⟩,Z1860,(R u113 Z2933 113),(R (R (R Z4796 u20 20) u60 60) u124 124)⟩,⟨⟨(R Z1037 u88 88),Z7712,(R Z1037 u88 88),(R Z1037 u88 88)⟩,Z2239,Z3500,Z5253⟩,⟨Z1394,(R (R (R Z2487 u80 80) u104 104) u110 110),Z3825,Z5568⟩⟩,⟨⟨⟨(R u71 Z334 71),Z6770,(R u71 Z334 71),(R u71 Z334 71)⟩,Z1723,Z2734,(R Z4510 u127 127)⟩,⟨⟨(R u74 Z607 74),(R (R Z7442 u16 16) u80 80),(R u74 Z607 74),(R u74 Z607 74)⟩,(R u103 (R u71 Z2021 71) 103),(R (R Z3048 u124 124) u127 127),(R Z4869 u102 102)⟩,⟨⟨Z1148,Z7782,Z1148,Z1148⟩,Z2272,Z3613,(R (R Z5307 u60 60) u124 124)⟩,⟨Z1440,(R u113 Z2515 113),Z3884,(R (R Z5624 u102 102) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z5721 u102 102),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,(R u93 Z1493 93),(R u113 Z2556 113),(R Z4190 u20 20)⟩,⟨⟨(R u78 (R u74 Z498 74) 78),Z6850,(R u78 (R u74 Z498 74) 78),(R u78 (R u74 Z498 74) 78)⟩,(R u103 Z1809 103),Z2820,Z4655⟩,⟨⟨Z920,(R (R Z7484 u16 16) u80 80),Z920,Z920⟩,(R u109 Z2122 109),(R u126 Z3305 126),Z4997⟩,⟨Z1254,(R u45 Z2330 45),Z3710,(R (R (R Z5412 u20 20) u60 60) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5783 u60 60) u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u93 Z1581 93),(R u113 Z2612 113),(R (R (R Z4302 u20 20) u60 60) u124 124)⟩,⟨⟨Z546,(R (R (R Z7399 u16 16) u80 80) u88 88),Z546,Z546⟩,(R u40 Z1835 40),Z2868,(R (R (R Z4727 u60 60) u124 124) u127 127)⟩,⟨⟨Z988,(R Z7645 u88 88),Z988,Z988⟩,Z2197,Z3460,(R Z5213 u102 102)⟩,⟨(R u74 Z1353 74),Z2435,Z3763,(R (R (R Z5507 u60 60) u124 124) u127 127)⟩⟩,⟨⟨⟨Z186,(R (R Z5857 u60 60) u124 124),Z186,Z186⟩,(R (R Z1654 u88 88) u94 94),Z2673,(R Z4418 u127 127)⟩,⟨⟨Z585,(R (R (R Z7427 u16 16) u80 80) u88 88),Z585,Z585⟩,(R Z1867 u104 104),(R u126 Z2979 126),(R Z4825 u127 127)⟩,⟨⟨Z1042,Z7723,Z1042,Z1042⟩,Z2243,Z3528,(R (R Z5265 u60 60) u124 124)⟩,⟨Z1406,(R u49 Z2497 49),Z3853,Z5577⟩⟩,⟨⟨⟨(R u103 (R u71 Z344 71) 103),(R (R Z6783 u16 16) u80 80),(R u103 (R u71 Z344 71) 103),(R u103 (R u71 Z344 71) 103)⟩,Z1736,(R Z2755 u62 62),(R (R Z4543 u60 60) u124 124)⟩,⟨⟨Z724,(R (R Z7447 u16 16) u80 80),Z724,Z724⟩,(R u40 Z2041 40),(R u126 Z3195 126),(R (R Z4886 u60 60) u124 124)⟩,⟨(R Z1172 u7 7),Z2279,Z3617,(R Z5335 u20 20)⟩,⟨Z1447,(R u113 Z2519 113),(R Z4016 u102 102),(R (R Z5647 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R (R Z5740 u60 60) u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u29 Z1505 29),(R u49 Z2576 49),Z4227⟩,⟨⟨Z512,(R (R Z7298 u16 16) u80 80),Z512,Z512⟩,Z1821,(R Z2835 u127 127),(R (R Z4681 u60 60) u124 124)⟩,⟨⟨(R Z934 u66 66),Z7557,(R Z934 u66 66),(R Z934 u66 66)⟩,Z2157,Z3333,(R Z5022 u102 102)⟩,⟨(R u93 Z1286 93),(R u45 Z2383 45),Z3725,(R (R Z5440 u60 60) u124 124)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5804 u60 60) u102 102) u124 124),Z141,Z141⟩,(R u93 Z1593 93),(R u113 Z2616 113),Z4332⟩,⟨⟨Z555,(R (R Z7409 u16 16) u80 80),Z555,Z555⟩,Z1846,(R (R Z2889 u88 88) u104 104),Z4770⟩,⟨⟨Z1023,(R Z7654 u88 88),Z1023,Z1023⟩,Z2212,Z3465,(R Z5221 u127 127)⟩,⟨Z1369,(R u40 Z2449 40),Z3794,(R Z5531 u127 127)⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z5865 u127 127),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u49 (R u1 Z1669 1) 49),(R Z2679 u124 124),(R (R Z4458 u60 60) u124 124)⟩,⟨⟨(R (R Z591 u10 10) u16 16),(R (R (R Z7431 u16 16) u80 80) u88 88),(R (R Z591 u10 10) u16 16),(R (R Z591 u10 10) u16 16)⟩,(R u45 Z1879 45),(R Z2996 u124 124),Z4844⟩,⟨⟨(R u93 Z1083 93),Z7740,(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2251,Z3545,(R (R (R Z5282 u60 60) u102 102) u124 124)⟩,⟨Z1410,(R u113 Z2507 113),Z3861,(R Z5583 u127 127)⟩⟩,⟨⟨⟨Z353,(R (R Z6789 u16 16) u80 80),Z353,Z353⟩,(R Z1762 u66 66),Z2764,Z4570⟩,⟨⟨(R u71 Z767 71),(R (R Z7455 u16 16) u80 80),(R u71 Z767 71),(R u71 Z767 71)⟩,(R u40 Z2045 40),(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),(R (R Z4898 u60 60) u124 124)⟩,⟨(R Z1196 u88 88),(R Z2289 u124 124),Z3633,(R Z5357 u20 20)⟩,⟨(R Z1462 u124 124),(R u49 Z2526 49),(R (R Z4040 u60 60) u124 124),Z5667⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5695 u60 60) u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u29 Z1471 29),(R u113 Z2549 113),Z4072⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z6828 u88 88),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,Z1789,(R Z2783 u102 102),(R Z4595 u102 102)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z7469 u16 16) u80 80),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u40 Z2050 40),Z3237,(R Z4946 u20 20)⟩,⟨Z1210,(R u45 Z2297 45),Z3651,(R Z5376 u20 20)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5751 u60 60) u124 124) u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u29 Z1557 29),(R u49 Z2588 49),(R Z4254 u20 20)⟩,⟨⟨Z531,Z7323,Z531,Z531⟩,Z1827,(R u40 Z2850 40),(R (R Z4700 u60 60) u124 124)⟩,⟨⟨Z967,Z7623,Z967,Z967⟩,(R u74 Z2171 74),Z3359,Z5042⟩,⟨Z1322,(R u45 Z2398 45),Z3739,(R (R Z5470 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z5840 u60 60) u124 124),(R Z167 u20 20),(R Z167 u20 20)⟩,Z1628,(R (R Z2652 u20 20) u60 60),(R Z4366 u127 127)⟩,⟨⟨Z561,(R (R Z7416 u16 16) u80 80),Z561,Z561⟩,Z1854,(R u113 Z2921 113),(R Z4789 u20 20)⟩,⟨⟨Z1031,(R Z7684 u88 88),Z1031,Z1031⟩,Z2236,Z3493,(R Z5234 u127 127)⟩,⟨Z1391,(R (R (R Z2483 u80 80) u104 104) u110 110),Z3813,(R Z5550 u127 127)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z6449 u88 88),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u113 (R u65 Z1701 65) 113),(R u113 Z2714 113),(R (R Z4502 u60 60) u124 124)⟩,⟨⟨Z601,(R (R Z7437 u16 16) u80 80),Z601,Z601⟩,(R u103 Z2015 103),Z3045,Z4861⟩,⟨⟨(R u70 Z1131 70),Z7754,(R u70 Z1131 70),(R u70 Z1131 70)⟩,(R Z2266 u60 60),Z3589,(R Z5302 u127 127)⟩,⟨Z1416,(R u113 Z2512 113),Z3881,(R (R Z5614 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5702 u60 60) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u29 Z1483 29),(R u113 Z2553 113),(R (R Z4112 u60 60) u124 124)⟩,⟨⟨(R u78 (R u74 Z491 74) 78),Z6843,(R u78 (R u74 Z491 74) 78),(R u78 (R u74 Z491 74) 78)⟩,Z1799,(R u103 Z2816 103),(R (R (R Z4611 u60 60) u102 102) u124 124)⟩,⟨⟨(R Z905 u20 20),(R (R Z7473 u16 16) u80 80),(R Z905 u20 20),(R Z905 u20 20)⟩,(R u109 Z2110 109),Z3274,Z4973⟩,⟨Z1217,(R u109 Z2319 109),Z3704,(R Z5404 u20 20)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5771 u60 60) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u29 Z1568 29),(R u113 Z2603 113),(R Z4286 u20 20)⟩,⟨⟨Z542,Z7381,Z542,Z542⟩,(R u40 Z1831 40),(R u40 Z2856 40),(R Z4718 u127 127)⟩,⟨⟨Z979,(R Z7637 u88 88),Z979,Z979⟩,(R u74 Z2182 74),Z3432,(R (R (R Z5055 u60 60) u124 124) u127 127)⟩,⟨(R u74 Z1343 74),(R u109 (R u103 Z2419 103) 109),Z3759,(R (R Z5496 u60 60) u124 124)⟩⟩,⟨⟨⟨Z176,Z5853,Z176,Z176⟩,(R Z1632 u16 16),Z2661,Z4402⟩,⟨⟨Z573,(R (R (R Z7423 u16 16) u80 80) u88 88),Z573,Z573⟩,Z1864,Z2946,(R (R Z4798 u20 20) u127 127)⟩,⟨⟨(R Z1038 u88 88),Z7716,(R Z1038 u88 88),(R Z1038 u88 88)⟩,Z2240,Z3505,(R (R Z5255 u60 60) u124 124)⟩,⟨Z1401,(R u49 Z2490 49),Z3830,(R (R Z5569 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u103 (R u71 Z335 71) 103),(R (R Z6780 u16 16) u80 80),(R u103 (R u71 Z335 71) 103),(R u103 (R u71 Z335 71) 103)⟩,Z1730,Z2744,Z4538⟩,⟨⟨Z611,(R (R Z7443 u16 16) u80 80),Z611,Z611⟩,(R u103 (R u71 Z2022 71) 103),(R Z3049 u124 124),(R Z4872 u102 102)⟩,⟨⟨Z1155,Z7833,Z1155,Z1155⟩,Z2273,Z3614,(R Z5309 u127 127)⟩,⟨Z1441,(R u113 Z2516 113),Z3885,(R (R Z5640 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R (R Z5722 u60 60) u102 102) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),(R u113 Z2557 113),Z4198⟩,⟨⟨(R u74 Z501 74),Z6851,(R u74 Z501 74),(R u74 Z501 74)⟩,Z1815,(R u103 Z2823 103),Z4659⟩,⟨⟨Z922,(R (R Z7485 u16 16) u80 80),Z922,Z922⟩,Z2133,(R u126 Z3306 126),(R (R Z4999 u60 60) u124 124)⟩,⟨(R u29 Z1255 29),(R u45 Z2331 45),Z3719,(R (R (R (R Z5416 u20 20) u60 60) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5787 u60 60) u124 124) u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u93 Z1582 93),(R u113 Z2613 113),(R (R (R Z4304 u20 20) u60 60) u124 124)⟩,⟨⟨Z547,(R (R Z7402 u16 16) u80 80),Z547,Z547⟩,(R u40 Z1836 40),Z2871,(R (R (R Z4728 u60 60) u124 124) u127 127)⟩,⟨⟨Z1017,(R Z7646 u88 88),Z1017,Z1017⟩,Z2198,Z3462,Z5216⟩,⟨(R Z1355 u94 94),(R u40 Z2440 40),Z3764,Z5516⟩⟩,⟨⟨⟨Z187,(R Z5859 u127 127),Z187,Z187⟩,(R (R Z1655 u80 80) u94 94),(R Z2675 u124 124),Z4432⟩,⟨⟨(R (R Z586 u10 10) u16 16),(R (R (R Z7428 u16 16) u80 80) u88 88),(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,(R Z1869 u104 104),(R u126 Z2989 126),(R (R Z4835 u60 60) u124 124)⟩,⟨⟨(R u29 Z1044 29),Z7734,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2246,Z3531,(R Z5267 u127 127)⟩,⟨Z1407,(R u49 Z2502 49),Z3854,(R (R Z5578 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u103 (R u71 Z345 71) 103),(R (R Z6784 u16 16) u80 80),(R u103 (R u71 Z345 71) 103),(R u103 (R u71 Z345 71) 103)⟩,(R Z1759 u102 102),(R Z2758 u62 62),(R (R Z4544 u60 60) u124 124)⟩,⟨⟨(R (R Z745 u7 7) u16 16),(R (R Z7451 u16 16) u80 80),(R (R Z745 u7 7) u16 16),(R (R Z745 u7 7) u16 16)⟩,(R u40 Z2042 40),(R u126 (R (R Z3205 u110 110) u125 125) 126),(R Z4888 u127 127)⟩,⟨(R u71 Z1186 71),Z2281,Z3618,(R (R (R Z5337 u20 20) u60 60) u124 124)⟩,⟨Z1450,(R u113 Z2521 113),Z4036,(R (R (R Z5651 u60 60) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z5742 u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1553,(R u49 Z2578 49),Z4238⟩,⟨⟨Z513,(R (R Z7300 u16 16) u80 80),Z513,Z513⟩,Z1822,Z2840,(R (R Z4683 u60 60) u124 124)⟩,⟨⟨Z936,(R Z7567 u88 88),Z936,Z936⟩,(R Z2158 u10 10),Z3339,(R (R (R Z5026 u60 60) u102 102) u124 124)⟩,⟨(R u93 Z1292 93),(R u45 Z2385 45),Z3729,(R (R Z5451 u60 60) u124 124)⟩⟩,⟨⟨⟨Z159,(R (R (R Z5808 u60 60) u102 102) u124 124),Z159,Z159⟩,(R Z1604 u127 127),(R u113 Z2617 113),Z4350⟩,⟨⟨Z556,(R (R (R Z7411 u16 16) u80 80) u88 88),Z556,Z556⟩,Z1847,(R (R Z2891 u88 88) u104 104),(R Z4775 u102 102)⟩,⟨⟨Z1024,(R Z7655 u88 88),Z1024,Z1024⟩,Z2217,Z3467,Z5224⟩,⟨Z1380,(R u40 Z2452 40),Z3797,Z5537⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R (R Z5867 u60 60) u124 124) u127 127),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u49 (R u1 Z1675 1) 49),(R Z2680 u124 124),(R (R Z4460 u60 60) u124 124)⟩,⟨⟨(R u74 Z593 74),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u74 Z593 74),(R u74 Z593 74)⟩,(R u109 (R u103 Z1911 103) 109),Z2999,(R (R Z4846 u60 60) u124 124)⟩,⟨⟨(R Z1091 u69 69),Z7748,(R Z1091 u69 69),(R Z1091 u69 69)⟩,Z2253,Z3563,(R (R Z5295 u60 60) u124 124)⟩,⟨Z1411,(R u113 Z2508 113),Z3866,(R (R (R Z5585 u60 60) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u40 Z372 40),(R (R Z6791 u16 16) u80 80),(R u40 Z372 40),(R u40 Z372 40)⟩,(R (R Z1763 u66 66) u102 102),(R u126 Z2771 126),(R (R Z4579 u60 60) u124 124)⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R Z7457 u16 16) u80 80),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,(R u40 Z2046 40),(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),(R Z4900 u127 127)⟩,⟨Z1203,(R Z2291 u124 124),Z3639,(R (R (R Z5360 u20 20) u60 60) u124 124)⟩,⟨(R Z1463 u124 124),(R u49 Z2527 49),Z4055,(R (R Z5669 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16385 ok16385)
