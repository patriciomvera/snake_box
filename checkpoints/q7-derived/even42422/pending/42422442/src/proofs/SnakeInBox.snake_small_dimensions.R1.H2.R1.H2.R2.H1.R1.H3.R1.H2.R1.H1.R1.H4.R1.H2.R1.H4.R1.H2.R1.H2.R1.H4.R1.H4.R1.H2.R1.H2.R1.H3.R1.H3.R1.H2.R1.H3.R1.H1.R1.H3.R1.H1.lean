import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s36508 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195173) (lf 675614717875765256) (lf 57349)) (node (lf 12416491657) (lf 138546786828304) (lf 8781442902787499622436) (lf 12416491657)) (node (lf 1630403) (lf 112161729380396) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 137997836943368) (lf 16443613413) (lf 16443613413))) (node (node (lf 1138699) (lf 3342673) (lf 675616916899020812) (lf 1138699)) (node (lf 131403384938639) (lf 1135017065582231568) (lf 129749620686916) (lf 131403384938639)) (node (lf 100344827885064449117683724) (lf 7822284277342989189172) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9298226494919463764140) (lf 738675560972320788) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1204243) (lf 117658683621392) (lf 7674521152677973508110) (lf 1204243)) (node (lf 134702591025317) (lf 1116992771199516700) (lf 134702591025317) (lf 134702591025317)) (node (lf 8929188018558074372242) (lf 900825483825446976) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104933028069) (lf 1130504672680280102) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10478164980977407000588) (lf 1135006073083625524) (lf 936830091722784788) (lf 10478164980977407000588)) (node (lf 499755) (lf 7527172388865490616350) (lf 499755) (lf 499755)) (node (lf 1810525) (lf 1080980466318344270) (lf 1810525) (lf 1810525)) (node (lf 2056435) (lf 1062958374113345606) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1335443) (lf 3408175) (lf 8781478916191355863048) (lf 1335443)) (node (lf 1417261) (lf 918828887084204048) (lf 936838889426518052) (lf 1417261)) (node (lf 127008023060679) (lf 9298276000423524368428) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911015) (lf 747682759690207244) (lf 16040911015) (lf 16040911015))) (node (node (lf 42333143965709) (lf 3228009) (lf 7305658327697637818380) (lf 42333143965709)) (node (lf 62126769446957) (lf 1135023662652096528) (lf 9076870070726705397868) (lf 62126769446957)) (node (lf 61028331806795) (lf 1008905279020580916) (lf 61028331806795) (lf 61028331806795)) (node (lf 1974385) (lf 1062934734143586324) (lf 1974385) (lf 1974385))) (node (node (lf 117110136283283) (lf 105564055535644) (lf 6789194530728616263694) (lf 117110136283283)) (node (lf 65424633258023) (lf 1008918473160097820) (lf 65424633258023) (lf 65424633258023)) (node (lf 7986667543) (lf 9298113881832055013440) (lf 7986667543) (lf 7986667543)) (node (lf 66528440148023) (lf 1130538757541249062) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1835166) (lf 1135012670153392192) (lf 6125057705276382412822) (lf 1835166)) (node (lf 2056371) (lf 9150539910550412492830) (lf 2056371) (lf 2056371)) (node (lf 1826911) (lf 9150666041026793046100) (lf 1826911) (lf 1826911)) (node (lf 8389402689) (lf 138005084799080) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 10000375941) (lf 3473723) (lf 5460875833932270125068) (lf 10000375941)) (node (lf 130303739125925) (lf 1116988373152940048) (lf 936845484885573680) (lf 130303739125925)) (node (lf 7047028807) (lf 900815588220796974) (lf 7047028807) (lf 7047028807)) (node (lf 9224444023324234301610) (lf 1062926485121359884) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 25840603766799) (lf 3252619) (lf 8781478918390379118604) (lf 25840603766799)) (node (lf 16174817457) (lf 918821190502694940) (lf 16174817457) (lf 16174817457)) (node (lf 62127843434573) (lf 138550545711156) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129454063665) (lf 936833944711200790) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 100615985488019) (lf 918823944785068062) (lf 936826794798612494) (lf 100615985488019)) (node (lf 135802505322663) (lf 1135030259721961500) (lf 135802505322663) (lf 135802505322663)) (node (lf 794711) (lf 112163608428616) (lf 794711) (lf 794711)) (node (lf 1112522164304265398) (lf 1130537658700693552) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12148121765) (lf 136352529055822) (lf 9076590800270807924758) (lf 12148121765)) (node (lf 12953559221) (lf 95669054717996) (lf 12953559221) (lf 12953559221)) (node (lf 876645) (lf 138553498501216) (lf 876645) (lf 876645)) (node (lf 3547567) (lf 5460866824533992112136) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134560903) (lf 3211591) (lf 6493920523659648335884) (lf 10134560903)) (node (lf 26941189349415) (lf 1135007169977434128) (lf 1062950674377506872) (lf 26941189349415)) (node (lf 13490503816) (lf 9298113871936450363438) (lf 13490503816) (lf 13490503816)) (node (lf 139104127639725) (lf 85221681168398) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 783713206178758790) (lf 10938974224) (lf 1071933684510949388) (lf 783713206178758790)) (node (lf 64324987412517) (lf 963865983540641820) (lf 64324987412517) (lf 64324987412517)) (node (lf 101553901350691461164236816) (lf 8265096208204882935862) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16577880275) (lf 828752501791981604) (lf 16577880275) (lf 16577880275))) (node (node (lf 188425) (lf 1116999921515298860) (lf 9002749779680795328532) (lf 188425)) (node (lf 4362543157) (lf 7379481342685233922078) (lf 4362543157) (lf 4362543157)) (node (lf 104576584825608356753915930) (lf 136352864600136) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8121131065) (lf 108862053597252) (lf 8121131065) (lf 8121131065))) (node (node (lf 12282355879) (lf 16107724912) (lf 1107967979624923158) (lf 12282355879)) (node (lf 12953575583) (lf 7896071249239915102252) (lf 12953575583) (lf 12953575583)) (node (lf 1925315) (lf 1130484879457419272) (lf 1925315) (lf 1925315)) (node (lf 3358995) (lf 639585920856735752) (lf 3358995) (lf 3358995))))) (node (node (node (node (lf 1106053) (lf 3326245) (lf 7674584199774221926408) (lf 1106053)) (node (lf 101166211170440) (lf 819741997224149008) (lf 7305739405685070168100) (lf 101166211170440)) (node (lf 55531042086981) (lf 8855392013067104190508) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 1130534357481406472) (lf 1892455) (lf 1892455))) (node (node (lf 9597722763) (lf 3391835) (lf 6125057699778824273932) (lf 9597722763)) (node (lf 8781442908838841073806) (lf 1080976068271767568) (lf 9076734941847163109446) (lf 8781442908838841073806)) (node (lf 130306155323595) (lf 9298023803242437673012) (lf 130306155323595) (lf 130306155323595)) (node (lf 61030076637231) (lf 792718756500865044) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 12013707411) (lf 136350381572112) (lf 9076473702282449567758) (lf 12013707411)) (node (lf 134702322458773) (lf 963875879145439260) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135043605) (lf 9150485886046581620800) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641205941) (lf 1130512369261789222) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1302559) (lf 900819991971561526) (lf 7674737328758622568468) (lf 1302559)) (node (lf 1007667) (lf 8265042151815214858270) (lf 1007667) (lf 1007667)) (node (lf 6241820749) (lf 14362001486) (lf 6241820749) (lf 6241820749)) (node (lf 114852565098911132447113276) (lf 1098987171132375110) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 872488965) (lf 3178801) (lf 1062924286098440200) (lf 872488965)) (node (lf 59926672416805) (lf 1116987273641295888) (lf 9076734923155465437220) (lf 59926672416805)) (node (lf 963880284776317062) (lf 98967723868206) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1108016365720617126) (lf 1130500272888872972) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 81000834017446539126980612) (lf 3195245) (lf 792710504794947596) (lf 81000834017446539126980612)) (node (lf 11216124826914795126800) (lf 14362001424) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 61028197556295) (lf 8265096207105371308084) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584211049) (lf 1107970730417373204) (lf 7584211049) (lf 7584211049))) (node (node (lf 116560313360530) (lf 116559171977244) (lf 8781442890692871716878) (lf 116560313360530)) (node (lf 93696104703966975552176150) (lf 13690830876) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804116164759) (lf 8855446067257749012544) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775538391) (lf 138000521003056) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 303139) (lf 109962102161480) (lf 7305649325995941199894) (lf 303139)) (node (lf 9224227824150015983770) (lf 117658348077086) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6376054815) (lf 136353669906516) (lf 6376054815) (lf 6376054815)) (node (lf 7584096321) (lf 1130534364192292972) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 1105927) (lf 3408193) (lf 6493893502061884063756) (lf 1105927)) (node (lf 103915728511117) (lf 900818886352863248) (lf 936845486496284720) (lf 103915728511117)) (node (lf 57729796874309) (lf 7822338317239982850094) (lf 57729796874309) (lf 57729796874309)) (node (lf 68727060930637) (lf 1098963530625744908) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 81604190059559036492267526) (lf 3187075) (lf 936825693676273676) (lf 81604190059559036492267526)) (node (lf 7717953587) (lf 819749693805658140) (lf 7717953587) (lf 7717953587)) (node (lf 62128917192783) (lf 9298023804341949300790) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507191877809) (lf 1062934734277804054) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 118208171532423) (lf 783720904101576748) (lf 8781713106670514438158) (lf 118208171532423)) (node (lf 9076653869361651925158) (lf 16107044892) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 696393) (lf 13422411848) (lf 696393) (lf 696393)) (node (lf 8121147509) (lf 138001057873976) (lf 8121147509) (lf 8121147509))) (node (node (lf 15369412773) (lf 1117009268907638868) (lf 891795194289618966) (lf 15369412773)) (node (lf 16980091061) (lf 7822230229749414133804) (lf 16980091061) (lf 16980091061)) (node (lf 843843) (lf 138555109113976) (lf 843843) (lf 843843)) (node (lf 3293449) (lf 6789032397843495747592) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208351879) (lf 3375437) (lf 7674512144379207122956) (lf 11208351879)) (node (lf 61026184060943) (lf 954868679756480528) (lf 936849884542795832) (lf 61026184060943)) (node (lf 7181295691) (lf 9150593962542034059310) (lf 7181295691) (lf 7181295691)) (node (lf 132507057823917) (lf 936833944174329870) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 26939175854089) (lf 107214061027344) (lf 9076861010750892507148) (lf 26939175854089)) (node (lf 64324987297813) (lf 864790088797028380) (lf 64324987297813) (lf 64324987297813)) (node (lf 132506252353737) (lf 116560447045686) (lf 132506252353737) (lf 132506252353737)) (node (lf 2007157) (lf 1130512369127571492) (lf 2007157) (lf 2007157))) (node (node (lf 466965) (lf 918841538044854318) (lf 6789194534027151147028) (lf 466965)) (node (lf 106115288719541) (lf 9150368773764572102686) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056413) (lf 8265096220299510841420) (lf 2056413) (lf 2056413)) (node (lf 8121032761) (lf 16845176900) (lf 8121032761) (lf 8121032761))) (node (node (lf 15503646887) (lf 16912769148) (lf 6789149506826970382372) (lf 15503646887)) (node (lf 1581121) (lf 7527172396562072010796) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 747682759421771784) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375389) (lf 6493920521460625080328) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1597573) (lf 3260711) (lf 792708305771692040) (lf 1597573)) (node (lf 3154485291) (lf 963857187447488528) (lf 9076626836764408348708) (lf 3154485291)) (node (lf 97926681115941660810297348) (lf 117659287601196) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274535) (lf 1130538755527983112) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624270987) (lf 3318163) (lf 7305649320498383061004) (lf 13624270987)) (node (lf 1450033) (lf 117653516173328) (lf 1071971067906293840) (lf 1450033)) (node (lf 130306155323533) (lf 7822320306140008218676) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507192090799) (lf 1130504671472320532) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7748434236364146507923) (lf 1597456) (lf 738668408778031118) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 12885426204) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 120960574963860) (lf 7896125303430559924288) (lf 120960574963860) (lf 120960574963860)) (node (lf 134705544077493) (lf 137999850209318) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10551960982613777399822) (lf 12215148598) (lf 8781587009179482718228) (lf 10551960982613777399822)) (node (lf 1548459) (lf 7896125284738862252062) (lf 1548459) (lf 1548459)) (node (lf 6241755165) (lf 16107044942) (lf 6241755165) (lf 6241755165)) (node (lf 1139548161054572732) (lf 138002668781648) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 2483134469) (lf 3391797) (lf 891787499989942280) (lf 2483134469)) (node (lf 59926403915789) (lf 864786790262095888) (lf 9076861023945032040484) (lf 59926403915789)) (node (lf 1646665) (lf 8264961095818015064110) (lf 1646665) (lf 1646665)) (node (lf 13282196222757368004680) (lf 137998105083916) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 112159649513604) (lf 3244399) (lf 8707655913298387664908) (lf 112159649513604)) (node (lf 106114751783085) (lf 1135039055815114768) (lf 106114751783085) (lf 106114751783085)) (node (lf 61028197523471) (lf 117659824472116) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856716849) (lf 792718756635082774) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1237015) (lf 138549404860444) (lf 8707691943194918322190) (lf 1237015)) (node (lf 135802505339063) (lf 963886874261880860) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804116066455) (lf 9150666030031676768320) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775308983) (lf 1130517867491098672) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1400995) (lf 13423370312) (lf 6789149499130388987926) (lf 1400995)) (node (lf 4362575901) (lf 136350046027806) (lf 4362575901) (lf 4362575901)) (node (lf 14967038111) (lf 131955757547606) (lf 14967038111) (lf 14967038111)) (node (lf 3187075) (lf 1108015261108060268) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764803079) (lf 3547567) (lf 7674485122781442850828) (lf 4764803079)) (node (lf 130304812884109) (lf 1135006070465789968) (lf 1071953475720249392) (lf 130304812884109)) (node (lf 57729259970569) (lf 963865983540903982) (lf 57729259970569) (lf 57729259970569)) (node (lf 59930162339885) (lf 1130485979371716622) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 81605370723245044522893318) (lf 3473789) (lf 7674737324360576057356) (lf 81605370723245044522893318)) (node (lf 12148170899) (lf 963864884028997660) (lf 12148170899) (lf 12148170899)) (node (lf 44535388905489) (lf 8855337975369133785142) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507124760752) (lf 1098963531296833558) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 963870386419851410) (lf 900814494413422636) (lf 675621314945531924) (lf 963870386419851410)) (node (lf 9076653868811560468630) (lf 6715389548831227346974) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 991305) (lf 9298113886230101524552) (lf 991305) (lf 991305)) (node (lf 8121147449) (lf 101165472481336) (lf 8121147449) (lf 8121147449))) (node (node (lf 8412526040113556504708) (lf 1135024764781297750) (lf 7674737329858134196246) (lf 8412526040113556504708)) (node (lf 4362592311) (lf 98967589650476) (lf 4362592311) (lf 4362592311)) (node (lf 1990885) (lf 96767426125872) (lf 1990885) (lf 1990885)) (node (lf 3244301) (lf 630578721601978376) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13356032135) (lf 3539277) (lf 9002677717688710758412) (lf 13356032135)) (node (lf 91276186993368266130636814) (lf 1135012667535654928) (lf 1062950674377801784) (lf 91276186993368266130636814)) (node (lf 1053954476615417994) (lf 9298276001523035996206) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127590605) (lf 1071941932995690510) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 44531361882121) (lf 109955994902544) (lf 7674512145478718750734) (lf 44531361882121)) (node (lf 93091568025198314593222676) (lf 963869282075574300) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5839167571) (lf 123157516910646) (lf 5839167571) (lf 5839167571)) (node (lf 68727329169461) (lf 1062939682415673380) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 237595) (lf 1135014320159031342) (lf 8707655917696434176020) (lf 237595)) (node (lf 136902151184567) (lf 9150395795362336374814) (lf 136902151184567) (lf 136902151184567)) (node (lf 2056415) (lf 116561923440716) (lf 2056415) (lf 2056415)) (node (lf 136905708437688) (lf 134150821412932) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 11879637157) (lf 95660598853648) (lf 747687705076613156) (lf 11879637157)) (node (lf 12953575609) (lf 9298059827641410191404) (lf 12953575609) (lf 12953575609)) (node (lf 7047258181) (lf 828747552714588168) (lf 7047258181) (lf 7047258181)) (node (lf 3490077) (lf 8781316786604770230280) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597575) (lf 3391789) (lf 828737102790721544) (lf 1597575)) (node (lf 11745452171) (lf 783720896249823248) (lf 1071946878650187812) (lf 11745452171)) (node (lf 98531217821735768226848834) (lf 123156845821996) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7986798631) (lf 1130484879725854732) (lf 7986798631) (lf 7986798631))) (node (node (lf 42332338626571) (lf 3309923) (lf 9076536751577721241612) (lf 42332338626571)) (node (lf 35737416622097) (lf 638992) (lf 9076861048134287851600) (lf 35737416622097)) (node (lf 1062963875027697804) (lf 109963242962996) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1080995317913796782) (lf 1130512368053829652) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 3557007381) (lf 95668450738204) (lf 8781388847497343172622) (lf 3557007381)) (node (lf 31339772796967) (lf 13422362652) (lf 31339772796967) (lf 31339772796967)) (node (lf 134155184283796) (lf 1080969471202017344) (lf 134155184283796) (lf 134155184283796)) (node (lf 9150688575524852891828) (lf 1130534359494672422) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 14966579343) (lf 954868685058244672) (lf 1107966880113295380) (lf 14966579343)) (node (lf 1564843) (lf 963857187447881758) (lf 1564843) (lf 1564843)) (node (lf 16980386013) (lf 117661971955796) (lf 16980386013) (lf 16980386013)) (node (lf 8389599329) (lf 138004547862632) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 4630814725) (lf 3424567) (lf 1071931485487693832) (lf 4630814725)) (node (lf 90673421238057828838834188) (lf 954858784151683088) (lf 7674674293757002055728) (lf 90673421238057828838834188)) (node (lf 40136939708425) (lf 7896071250339426730030) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960235) (lf 76972793487372) (lf 16040960235) (lf 16040960235))) (node (node (lf 112161729912964) (lf 3473779) (lf 7305739392490930634764) (lf 112161729912964)) (node (lf 132504104607919) (lf 16912449552) (lf 132504104607919) (lf 132504104607919)) (node (lf 100949364644900102929432590) (lf 123157382692916) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584194609) (lf 85222218039318) (lf 7584194609) (lf 7584194609))) (node (node (lf 5838921751) (lf 878296495940796446) (lf 78072305451022) (lf 5838921751)) (node (lf 100617327796375) (lf 1135023662652096540) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108003719927611542) (lf 136352327729216) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1117028513516142774) (lf 1130533260654116912) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 10773348927599370608674) (lf 1135019267223158860) (lf 7674638250666331865110) (lf 10773348927599370608674)) (node (lf 8389107765) (lf 7527055302971760164908) (lf 8389107765) (lf 8389107765)) (node (lf 15101321425) (lf 9298240000213807661152) (lf 15101321425) (lf 15101321425)) (node (lf 3326211) (lf 1108016360619688046) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617434119) (lf 3260741) (lf 9002650696090946486284) (lf 2617434119)) (node (lf 8707709976289488486540) (lf 918834384642424848) (lf 9076861030542101807152) (lf 8707709976289488486540)) (node (lf 7047028745) (lf 11677581358) (lf 7047028745) (lf 7047028745)) (node (lf 139104396091627) (lf 792718756098211854) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 86871016292486) (lf 3178881) (lf 936825695286984716) (lf 86871016292486)) (node (lf 16308920467) (lf 1135001672419213340) (lf 16308920467) (lf 16308920467)) (node (lf 53331750363153) (lf 112162400469046) (lf 53331750363153) (lf 53331750363153)) (node (lf 111830139851395719213236274) (lf 747687708499165220) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1543675913) (lf 107213927071788) (lf 738671707312914452) (lf 1543675913)) (node (lf 66524279136309) (lf 8855211861385427648542) (lf 66524279136309) (lf 66524279136309)) (node (lf 1007709) (lf 117661166649416) (lf 1007709) (lf 1007709)) (node (lf 8121131113) (lf 1071957876786708536) (lf 8121131113) (lf 8121131113))) (node (node (lf 10847144912193109418018) (lf 1117024659922944112) (lf 8707800033984021921814) (lf 10847144912193109418018)) (node (lf 4228309023) (lf 9150404810258172526636) (lf 4228309023) (lf 4228309023)) (node (lf 1990887) (lf 1130480481410842632) (lf 1990887) (lf 1990887)) (node (lf 3375377) (lf 6493893499862860808200) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9740205138888510980100) (lf 3539279) (lf 6493929530858903093260) (lf 9740205138888510980100)) (node (lf 131403519221927) (lf 954873077803057168) (lf 108858631045188) (lf 131403519221927)) (node (lf 44535388872717) (lf 8264961099116549947444) (lf 44535388872717) (lf 44535388872717)) (node (lf 9298240007368016167116) (lf 1107970730014720014) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10035389073414974177288) (lf 112161125400592) (lf 6124994650483552600078) (lf 10035389073414974177288)) (node (lf 134702322573461) (lf 12080021532) (lf 134702322573461) (lf 134702322573461)) (node (lf 14295916691) (lf 9298276005921082507318) (lf 14295916691) (lf 14295916691)) (node (lf 136905641320629) (lf 1130537657895387172) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1302683) (lf 954862087988478004) (lf 828743702276407316) (lf 1302683)) (node (lf 16711622837) (lf 819741998834958366) (lf 16711622837) (lf 16711622837)) (node (lf 1728667) (lf 123158993305676) (lf 1728667) (lf 1728667)) (node (lf 1024123) (lf 936857584546742342) (lf 1024123) (lf 1024123))) (node (node (lf 11879637129) (lf 5234720784) (lf 792723698934480932) (lf 11879637129)) (node (lf 12953526449) (lf 7896125292435443646508) (lf 12953526449) (lf 12953526449)) (node (lf 7315693605) (lf 891797947497889800) (lf 7315693605) (lf 7315693605)) (node (lf 3440927) (lf 6789077433839769534472) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 90117) (lf 3227941) (lf 8781325793804024987656) (lf 90117)) (node (lf 12416589961) (lf 229392) (lf 9002803831672416895012) (lf 12416589961)) (node (lf 1663171) (lf 963864884029276204) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 1062934733338279944) (lf 15906676901) (lf 15906676901))) (node (node (lf 1006739467) (lf 3211609) (lf 8707538819708075819020) (lf 1006739467)) (node (lf 131404458745999) (lf 13422362640) (lf 135247849914436) (lf 131404458745999)) (node (lf 100344827939109294114947084) (lf 7896071253637961613364) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298240007367613317292) (lf 1130493676355878932) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5570207763) (lf 123156241842192) (lf 675618016410648590) (lf 5570207763)) (node (lf 134702591025301) (lf 12214255644) (lf 134702591025301) (lf 134702591025301)) (node (lf 1744981) (lf 7822320312737077985344) (lf 1744981) (lf 1744981)) (node (lf 139104933028053) (lf 91269867536422) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10478164998020038606868) (lf 12080930868) (lf 81370840334356) (lf 10478164998020038606868)) (node (lf 516147) (lf 900806792127774750) (lf 516147) (lf 516147)) (node (lf 6510321741) (lf 1117009263874179150) (lf 6510321741) (lf 6510321741)) (node (lf 2056427) (lf 1130533262130511942) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1597587) (lf 3457327) (lf 891787497708224520) (lf 1597587)) (node (lf 26941055131685) (lf 94563234840592) (lf 8707800041680603316260) (lf 26941055131685)) (node (lf 118210990497927) (lf 136350985551916) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781959) (lf 1130494775330652172) (lf 16577781959) (lf 16577781959))) (node (node (lf 42334217707533) (lf 3260777) (lf 747674510937079820) (lf 42334217707533)) (node (lf 62125695672337) (lf 14227767312) (lf 9076897092324469669996) (lf 62125695672337)) (node (lf 61028331806791) (lf 1116991671688085556) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129856946281) (lf 1071941933398343700) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117110136283269) (lf 109962102112284) (lf 7674638246268285353998) (lf 117110136283269)) (node (lf 65424633159703) (lf 1080976068271767580) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426780905495) (lf 116561118134336) (lf 65426780905495) (lf 65426780905495)) (node (lf 65428660084791) (lf 828759098861748272) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 15033958558) (lf 12886237248) (lf 6493992586751244533782) (lf 15033958558)) (node (lf 1400987) (lf 9298113863140357341214) (lf 1400987) (lf 1400987)) (node (lf 6510338127) (lf 9298239993616737894484) (lf 6510338127) (lf 6510338127)) (node (lf 8121098337) (lf 135250333057128) (lf 8121098337) (lf 8121098337)))) (node (node (node (lf 11074117765) (lf 3506491) (lf 5534662810227242549260) (lf 11074117765)) (node (lf 130303739125901) (lf 1135002771930857488) (lf 96764003123248) (lf 130303739125901)) (node (lf 4899528713) (lf 7822320302841473335342) (lf 4899528713) (lf 4899528713)) (node (lf 1941613) (lf 1062934733606715404) (lf 1941613) (lf 1941613))) (node (node (lf 43432789811215) (lf 3277175) (lf 9002839847275296391180) (lf 43432789811215)) (node (lf 1080969475564880044) (lf 963857187447488540) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 44535523155985) (lf 864791189248278582) (lf 44535523155985) (lf 44535523155985)) (node (lf 7583965233) (lf 1130517865746268182) (lf 7583965233) (lf 7583965233))) (node (node (lf 118208171532435) (lf 89620801503262) (lf 8781587005880947834894) (lf 118208171532435)) (node (lf 135802505322647) (lf 15033171996) (lf 135802505322647) (lf 135802505322647)) (node (lf 712777) (lf 963880277192065096) (lf 712777) (lf 712777)) (node (lf 2039929) (lf 1107982275759226928) (lf 2039929) (lf 2039929))) (node (node (lf 11611185285) (lf 138549404860494) (lf 828744799372115990) (lf 11611185285)) (node (lf 12953559213) (lf 7084360466799689891884) (lf 12953559213) (lf 12953559213)) (node (lf 942181) (lf 9298276037806919712880) (lf 942181) (lf 942181)) (node (lf 3178761) (lf 5534653800828964536328) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208302727) (lf 3227975) (lf 6789068428839538032652) (lf 11208302727)) (node (lf 26941189349391) (lf 12214255632) (lf 1107986671322300472) (lf 26941189349391)) (node (lf 114362699792520) (lf 116559910174766) (lf 114362699792520) (lf 114362699792520)) (node (lf 130307900154029) (lf 137998239301646) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9346855575561) (lf 94568939094032) (lf 1098955282677825548) (lf 9346855575561)) (node (lf 31339638464533) (lf 1008901980485435420) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085556937) (lf 8855392018564662329398) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577880243) (lf 1130504672546062372) (lf 16577880243) (lf 16577880243))) (node (node (lf 466967) (lf 11544059948) (lf 9076536755975767752724) (lf 466967)) (node (lf 66524816023605) (lf 7527055295275178770462) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827037) (lf 138551887888456) (lf 1827037) (lf 1827037)) (node (lf 991337) (lf 138001997414468) (lf 991337) (lf 991337))) (node (node (lf 11745419399) (lf 1135043456478969976) (lf 9076861016248450646038) (lf 11745419399)) (node (lf 12819292335) (lf 8855301941074556616748) (lf 12819292335) (lf 12819292335)) (node (lf 1925283) (lf 698140414741495816) (lf 1925283) (lf 1925283)) (node (lf 3522835) (lf 8781289765007005958152) (lf 3522835) (lf 3522835))))) (node (node (node (node (lf 1138821) (lf 3162407) (lf 7305658325498614562824) (lf 1138821)) (node (lf 101166882275464) (lf 900806791724777488) (lf 7674674287159932289060) (lf 101166882275464)) (node (lf 97926681115943860034904130) (lf 9150539918246993887276) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7449944167) (lf 1098963530357309448) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476770955) (lf 3440987) (lf 6493992581253686394892) (lf 11476770955)) (node (lf 8781505959783715651726) (lf 1117004865827602448) (lf 1107994367903989830) (lf 8781505959783715651726)) (node (lf 114912724082829) (lf 105565196386356) (lf 114912724082829) (lf 114912724082829)) (node (lf 110620845065368920025317422) (lf 1130500273425743892) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14161191059) (lf 138549404860432) (lf 6125057700878335901710) (lf 14161191059)) (node (lf 6936804533563976614036) (lf 1080969471201902620) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704470319253) (lf 109964048269376) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905641074869) (lf 936839992360697894) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10551816850382935736334) (lf 954863187500105782) (lf 891794097059708948) (lf 10551816850382935736334)) (node (lf 94905178124558540946620442) (lf 8855337962174994251806) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369941) (lf 1080987063388209230) (lf 8389369941) (lf 8389369941)) (node (lf 139104664527037) (lf 1130537660177088582) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1409359877) (lf 3244337) (lf 1071931485487398920) (lf 1409359877)) (node (lf 59927477755949) (lf 1135001672419213328) (lf 1071946878650482724) (lf 59927477755949)) (node (lf 1035937878814244998) (lf 7084369475098456277038) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 108807751488355205487820872) (lf 828747552983023628) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 112711552835723) (lf 3244397) (lf 7305703363693911605260) (lf 112711552835723)) (node (lf 11216124835161333678096) (lf 1117015860944044048) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 43435743043599) (lf 9150539922645040398388) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129856913489) (lf 738675561106538518) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 954862087049461892) (lf 117658683621404) (lf 7305739393590442262542) (lf 954862087049461892)) (node (lf 93696104730989123407757334) (lf 131948912164892) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804653068487) (lf 9150593972437638709312) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775538359) (lf 891809493645049904) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 319523) (lf 954873083104755784) (lf 7674584207470803320854) (lf 319523)) (node (lf 1548349) (lf 9298239963929923944478) (lf 1548349) (lf 1548349)) (node (lf 6375989279) (lf 138552693194836) (lf 6375989279) (lf 6375989279)) (node (lf 1729450434148171840) (lf 1099008061853302892) (lf 1729450434148171840) (lf 1729450434148171840)))) (node (node (node (lf 1006706695) (lf 3440961) (lf 6789041407241773760524) (lf 1006706695)) (node (lf 130304007577741) (lf 98961281417232) (lf 8707800048277673082928) (lf 130304007577741)) (node (lf 44535120437257) (lf 8265060175009817395246) (lf 44535120437257) (lf 44535120437257)) (node (lf 68727060930605) (lf 1107970729880502284) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 81605370651179753903570950) (lf 3219847) (lf 76972793823244) (lf 81605370651179753903570950)) (node (lf 3691405331) (lf 864785690750451740) (lf 3691405331) (lf 3691405331)) (node (lf 53331750412305) (lf 105565330604086) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507057660081) (lf 1130533258909286422) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 118209782210711) (lf 878297596391964716) (lf 9076861011850404134926) (lf 118209782210711)) (node (lf 9076653869361651925142) (lf 1135043453861691420) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 991317) (lf 8265096218100487585864) (lf 991317) (lf 991317)) (node (lf 66528440393785) (lf 891813891691561016) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 15369281669) (lf 1135023665269669972) (lf 936831191234412566) (lf 15369281669)) (node (lf 16980091053) (lf 8264952087519248678956) (lf 16980091053) (lf 16980091053)) (node (lf 106994141370981130044981282) (lf 137997836312584) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326217) (lf 630578719186059272) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355835527) (lf 3391821) (lf 666609717644263436) (lf 13355835527)) (node (lf 25841409253391) (lf 1008911876090232848) (lf 8707800052675719594040) (lf 25841409253391)) (node (lf 15772262603) (lf 9298167915131978907694) (lf 15772262603) (lf 15772262603)) (node (lf 139104396091597) (lf 85221681463310) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 44531361898505) (lf 100066497314832) (lf 5534689832924518449166) (lf 44531361898505)) (node (lf 93089501971846011145191444) (lf 900818886352863260) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 131955422757064) (lf 117659958689846) (lf 131955422757064) (lf 131955422757064)) (node (lf 68727597867093) (lf 936838892849070116) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 466953) (lf 95668451000366) (lf 792714902841458708) (lf 466953)) (node (lf 12416639157) (lf 95668115193886) (lf 12416639157) (lf 12416639157)) (node (lf 1810587) (lf 8855392030659290234956) (lf 1810587) (lf 1810587)) (node (lf 136905775554745) (lf 129752774836292) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 15503515783) (lf 16913031292) (lf 747687702660694052) (lf 15503515783)) (node (lf 4362575921) (lf 900814488709169196) (lf 4362575921) (lf 4362575921)) (node (lf 1876069) (lf 1130494775062216712) (lf 1876069) (lf 1876069)) (node (lf 3391773) (lf 6789068426640514777096) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138823) (lf 3309863) (lf 7674638242969750470664) (lf 1138823)) (node (lf 11745468587) (lf 1116979577059786768) (lf 891802890871013412) (lf 11745468587)) (node (lf 97926681115943859833552900) (lf 8855446056262632734764) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449927751) (lf 698136016963354636) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624500363) (lf 3514795) (lf 7674584201973245181964) (lf 13624500363)) (node (lf 35737416622125) (lf 131948912164880) (lf 1098992666073170000) (lf 35737416622125)) (node (lf 130306960629901) (lf 8265042163909842763828) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507192058031) (lf 85222083821588) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1220629) (lf 89620801110044) (lf 7305649321597894688782) (lf 1220629)) (node (lf 9002857884217955877012) (lf 918844280247222300) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269653364884) (lf 9150503900445091135552) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9298276040563618513108) (lf 1062940781927301158) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10671546511) (lf 900825489529700416) (lf 1062930883168501780) (lf 10671546511)) (node (lf 1548443) (lf 8855355976573503766558) (lf 1548443) (lf 1548443)) (node (lf 8389369885) (lf 1135043453861691470) (lf 8389369885) (lf 8389369885)) (node (lf 1139548160517701820) (lf 1062963871671484496) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 4630618117) (lf 3424565) (lf 936823496263729160) (lf 4630618117)) (node (lf 90671650296583557193433100) (lf 900815587817930768) (lf 9076861025044543668262) (lf 90671650296583557193433100)) (node (lf 44535120453701) (lf 100067235512366) (lf 44535120453701) (lf 44535120453701)) (node (lf 13282196226605860044872) (lf 891797947766325260) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 918828891447050372) (lf 3285391) (lf 9002803818478277361676) (lf 918828891447050372)) (node (lf 132503030849709) (lf 16107044880) (lf 132503030849709) (lf 132503030849709)) (node (lf 100949364644900102929465414) (lf 8855446060660679245876) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584194665) (lf 1130500273559961622) (lf 7584194665) (lf 7584194665))) (node (node (lf 2080563219) (lf 1335324) (lf 8781478919489890746382) (lf 2080563219)) (node (lf 101717107859607) (lf 1008922871206674460) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568553951430) (lf 9298239982621621616704) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 135805995245751) (lf 96767425970224) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1466531) (lf 954875282128011340) (lf 7305658333195195957270) (lf 1466531)) (node (lf 8389140541) (lf 138549069316126) (lf 8389140541) (lf 8389140541)) (node (lf 1843297) (lf 136353804124246) (lf 1843297) (lf 1843297)) (node (lf 3195139) (lf 1108015258960576620) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1543626759) (lf 3178821) (lf 639588119879991308) (lf 1543626759)) (node (lf 6936768500368374268044) (lf 12080021520) (lf 1098975073887125552) (lf 6936768500368374268044)) (node (lf 7047094345) (lf 1008901980485697582) (lf 7047094345) (lf 7047094345)) (node (lf 68726792233005) (lf 738675560569667598) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 96217938911371) (lf 3506557) (lf 891789699013197836) (lf 96217938911371)) (node (lf 16308936883) (lf 1008900880973791260) (lf 16308936883) (lf 16308936883)) (node (lf 62128917192781) (lf 109963377180726) (lf 62128917192781) (lf 62128917192781)) (node (lf 132506990543024) (lf 1130537656955863062) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 963870385950048390) (lf 918828892922937388) (lf 6125057704176870785044) (lf 963870385950048390)) (node (lf 1515577) (lf 7379472335485979164702) (lf 1515577) (lf 1515577)) (node (lf 12691900407449786155080) (lf 116561655005256) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 8121147497) (lf 138001058168888) (lf 8121147497) (lf 8121147497))) (node (node (lf 1368103) (lf 14362632278) (lf 891795196571336726) (lf 1368103)) (node (lf 4362592303) (lf 7084369473998944649260) (lf 4362592303) (lf 4362592303)) (node (lf 1876163) (lf 129752774959212) (lf 1876163) (lf 1876163)) (node (lf 3162383) (lf 8707493781512778776584) (lf 3162383) (lf 3162383)))) (node (node (node (lf 7305658333200028598407) (lf 3359055) (lf 9076464693983683182604) (lf 7305658333200028598407)) (node (lf 91277957943850287122169870) (lf 12885426192) (lf 1107986671322595384) (lf 91277957943850287122169870)) (node (lf 1679437) (lf 136351119769646) (lf 1679437) (lf 1679437)) (node (lf 139104127590573) (lf 1130534357884059662) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 44533509398541) (lf 109962102112272) (lf 8707529813608332689422) (lf 44533509398541)) (node (lf 101716973740181) (lf 1008905279020367900) (lf 101716973740181) (lf 101716973740181)) (node (lf 7718232147) (lf 9150666024534118629430) (lf 7718232147) (lf 7718232147)) (node (lf 112434528969722038816768052) (lf 1130533259848810532) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 253979) (lf 11678277678) (lf 8781442893991406600212) (lf 253979)) (node (lf 16711622839) (lf 9297969747952281223198) (lf 16711622839) (lf 16711622839)) (node (lf 1826971) (lf 9150548943038434689100) (lf 1826971) (lf 1826971)) (node (lf 16712122552) (lf 138005084799044) (lf 16712122552) (lf 16712122552))) (node (node (lf 12416508069) (lf 98959536390160) (lf 8781397866791225835556) (lf 12416508069)) (node (lf 12953575601) (lf 109962706092076) (lf 12953575601) (lf 12953575601)) (node (lf 7047258149) (lf 1130504670667014152) (lf 7047258149) (lf 7047258149)) (node (lf 3522845) (lf 9076464691784659927048) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204363) (lf 3457325) (lf 7305739390291907379208) (lf 1204363)) (node (lf 15772016811) (lf 810742494416699408) (lf 7674737337554715590692) (lf 15772016811)) (node (lf 98531217785703672605851654) (lf 9150666019036560490540) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6912794663) (lf 698140415009931276) (lf 6912794663) (lf 6912794663))) (node (node (lf 24740957888523) (lf 3342691) (lf 6494001588452941152268) (lf 24740957888523)) (node (lf 62126769446959) (lf 963886874261880848) (lf 1071986461069115496) (lf 62126769446959)) (node (lf 8707854109071898132620) (lf 7822338320538517733428) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131957436268718) (lf 936833944576983060) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 5704491029) (lf 107214061027356) (lf 9002749776382260445198) (lf 5704491029)) (node (lf 31339772698647) (lf 112155421147164) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 1116998268757852224) (lf 1761367) (lf 1761367)) (node (lf 9298262528114529304756) (lf 1098969578946330662) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 8191210140077751713934) (lf 963875884313002048) (lf 9003074038853966594068) (lf 8191210140077751713934)) (node (lf 1564827) (lf 1080950779504345118) (lf 1564827) (lf 1564827)) (node (lf 14832804045) (lf 8855446078252865290324) (lf 14832804045) (lf 14832804045)) (node (lf 8389599297) (lf 130852286480488) (lf 8389599297) (lf 8389599297)))) (node (node (node (lf 9463472261) (lf 3506487) (lf 1107960283043528712) (lf 9463472261)) (node (lf 90673421238059478307602444) (lf 963865983540641808) (lf 828759095439196208) (lf 90673421238059478307602444)) (node (lf 5436416071) (lf 8855301942174068244526) (lf 5436416071) (lf 5436416071)) (node (lf 15906726091) (lf 85221547245580) (lf 15906726091) (lf 15906726091))) (node (node (lf 1171471) (lf 3195253) (lf 7674674273965792755724) (lf 1171471)) (node (lf 12953460909) (lf 774706000279355420) (lf 12953460909) (lf 12953460909)) (node (lf 1712209) (lf 9298239976024551850036) (lf 1712209) (lf 1712209)) (node (lf 62129722499121) (lf 137998776172566) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 30238650327059) (lf 810737553727979550) (lf 1071934784022282254) (lf 30238650327059)) (node (lf 135801968418983) (lf 14227767324) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553853078) (lf 138551351017536) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1117028513516011702) (lf 1071953478740197424) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 10773348923200854310916) (lf 1135019269370642508) (lf 792716004769005590) (lf 10773348923200854310916)) (node (lf 4094009373) (lf 7895990184446622285868) (lf 4094009373) (lf 4094009373)) (node (lf 15101305041) (lf 131956428636256) (lf 15101305041) (lf 15101305041)) (node (lf 3350935) (lf 1130538762373087342) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764917767) (lf 3293509) (lf 5534689831825006821388) (lf 4764917767)) (node (lf 8707709974640019669132) (lf 954863182198259728) (lf 891813885987291192) (lf 8707709974640019669132)) (node (lf 114912455614601) (lf 8265096203806836424750) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507057873101) (lf 1130500273023090702) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 95667109314694) (lf 3211649) (lf 8707800028486463782924) (lf 95667109314694)) (node (lf 8929043885775664726162) (lf 11543085084) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62127843385361) (lf 1008906378532208694) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577896691) (lf 1130494776941264932) (lf 16577896691) (lf 16577896691))) (node (node (lf 3825393685) (lf 954857689941966892) (lf 7305649324896429572116) (lf 3825393685)) (node (lf 4362543159) (lf 9297933719155262193694) (lf 4362543159) (lf 4362543159)) (node (lf 778315) (lf 9150593976835685220424) (lf 778315) (lf 778315)) (node (lf 991349) (lf 1130534360702631992) (lf 991349) (lf 991349))) (node (node (lf 10847144907794593103878) (lf 1135039058432458864) (lf 9076734915458884042774) (lf 10847144907794593103878)) (node (lf 4228243487) (lf 100067101294636) (lf 4228243487) (lf 4228243487)) (node (lf 1892547) (lf 698136016694919176) (lf 1892547) (lf 1892547)) (node (lf 3408145) (lf 6789041405042750504968) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13490004103) (lf 3178833) (lf 6789077436038792790028) (lf 13490004103)) (node (lf 131403519221903) (lf 963880277192015888) (lf 1107994367903711300) (lf 131403519221903)) (node (lf 59928820162573) (lf 9150404814656219037748) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298240007368016167084) (lf 1130538755930636302) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10035389090457605750796) (lf 112163272884240) (lf 6493929531958414721038) (lf 10035389090457605750796)) (node (lf 103916265447573) (lf 864791188308672540) (lf 103916265447573) (lf 103916265447573)) (node (lf 16309215443) (lf 136351656640566) (lf 16309215443) (lf 16309215443)) (node (lf 139104664576213) (lf 1107975678689460260) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1269907) (lf 1008905279020367907) (lf 8781478922788425629716) (lf 1269907)) (node (lf 16711688377) (lf 8264961087021922041886) (lf 16711688377) (lf 16711688377)) (node (lf 2056395) (lf 131955086458956) (lf 2056395) (lf 2056395)) (node (lf 1007731) (lf 1130517868967493702) (lf 1007731) (lf 1007731))) (node (node (lf 12416508041) (lf 116553869918224) (lf 7305703376888051138596) (lf 12416508041)) (node (lf 869299194305118384) (lf 8265060173910305767468) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7852564549) (lf 1130512367248523272) (lf 7852564549) (lf 7852564549)) (node (lf 3473695) (lf 675614715459846152) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 548871) (lf 3260709) (lf 9076473698983914684424) (lf 548871)) (node (lf 101166882275492) (lf 774706000279355408) (lf 9076590807967389319204) (lf 101166882275492)) (node (lf 1728707) (lf 1008900880974069804) (lf 1728707) (lf 1728707)) (node (lf 16443547813) (lf 1130533257969762312) (lf 16443547813) (lf 16443547813))) (node (node (lf 5033287691) (lf 3277145) (lf 8781325796003048243212) (lf 5033287691)) (node (lf 7010555477762724118670) (lf 112155421147152) (lf 1108015258624950340) (lf 7010555477762724118670)) (node (lf 100344827939107644646129676) (lf 8265006135112823734324) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1957999) (lf 747682760227078164) (lf 1957999) (lf 1957999))) (node (node (lf 82814444134824463330082835) (lf 131952334995472) (lf 8707538820807587446798) (lf 82814444134824463330082835)) (node (lf 103915996881045) (lf 918839882200645660) (lf 103915996881045) (lf 103915996881045)) (node (lf 7852433477) (lf 7896107289032050409536) (lf 7852433477) (lf 7852433477)) (node (lf 139104933028021) (lf 137999849914406) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10478164998020038606860) (lf 13087703092) (lf 1098959680724041748) (lf 10478164998020038606860)) (node (lf 516139) (lf 7822320294045380313118) (lf 516139) (lf 516139)) (node (lf 8389402717) (lf 14227767374) (lf 8389402717) (lf 8389402717)) (node (lf 2072701) (lf 1071965573368102982) (lf 2072701) (lf 2072701)))) (node (node (node (lf 7158066364012550996100) (lf 3506479) (lf 936823494653018120) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 954857684640038928) (lf 8781587017975575740452) (lf 24741897609229)) (node (lf 127008023044231) (lf 138550008840236) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577781927) (lf 792718755963994124) (lf 16577781927) (lf 16577781927))) (node (node (lf 42334217805837) (lf 3309929) (lf 8707610877302113878028) (lf 42334217805837)) (node (lf 62126769446929) (lf 1008923970718318608) (lf 62126769446929) (lf 62126769446929)) (node (lf 44535523106831) (lf 12080234548) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584211053) (lf 1098963531162615828) (lf 7584211053) (lf 7584211053))) (node (node (lf 98966046916740) (lf 112163272884252) (lf 792711606722494478) (lf 98966046916740)) (node (lf 93694038668630720082395158) (lf 1117004865827602460) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804116164807) (lf 9150548936441364922432) (lf 135804116164807) (lf 135804116164807)) (node (lf 13798705064518622167094) (lf 1130504673351368752) (lf 13798705064518622167094) (lf 13798705064518622167094))) (node (node (lf 15033958558) (lf 918844280247222307) (lf 6789140491931134230550) (lf 15033958558)) (node (lf 2056363) (lf 116558836432926) (lf 2056363) (lf 2056363)) (node (lf 6510338079) (lf 131955623329876) (lf 6510338079) (lf 6510338079)) (node (lf 8121098305) (lf 138005219033192) (lf 8121098305) (lf 8121098305)))) (node (node (node (lf 11074183301) (lf 3350935) (lf 6051171644292049518604) (lf 11074183301)) (node (lf 97318390243469) (lf 11677319184) (lf 7674737344151785357360) (lf 97318390243469)) (node (lf 57729259986953) (lf 7896107279136445759534) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792478797) (lf 1130533258238197772) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 43433863553039) (lf 3342711) (lf 9076626823570268815372) (lf 43433863553039)) (node (lf 1466419) (lf 10603446300) (lf 1466419) (lf 1466419)) (node (lf 62127843434569) (lf 7896071254737473241142) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192107217) (lf 85222218334230) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 118209782145171) (lf 1080953531370700830) (lf 1062927584633618446) (lf 118209782145171)) (node (lf 135801968320663) (lf 1117024657037197340) (lf 135801968320663) (lf 135801968320663)) (node (lf 991319) (lf 1008916274136858696) (lf 991319) (lf 991319)) (node (lf 8121147509) (lf 1130538758212337712) (lf 8121147509) (lf 8121147509))) (node (node (lf 15369347237) (lf 1335374) (lf 828744801788035094) (lf 15369347237)) (node (lf 16980123837) (lf 7379508371979579588652) (lf 16980123837) (lf 16980123837)) (node (lf 876647) (lf 136355548954736) (lf 876647) (lf 876647)) (node (lf 3211529) (lf 6124949611188743929864) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355786375) (lf 3293511) (lf 666609715228344332) (lf 13355786375)) (node (lf 26941189316623) (lf 900825483422728208) (lf 7674737348549831868472) (lf 26941189316623)) (node (lf 13960290440) (lf 117659421818926) (lf 13960290440) (lf 13960290440)) (node (lf 139104396091621) (lf 891797947900542990) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 26939175854093) (lf 107213926793232) (lf 1107962482066784268) (lf 26939175854093)) (node (lf 64325255864357) (lf 1116988373152940060) (lf 64325255864357) (lf 64325255864357)) (node (lf 132505178579145) (lf 9150539923744552026166) (lf 132505178579145) (lf 132505178579145)) (node (lf 16309182643) (lf 90170355908644) (lf 16309182643) (lf 16309182643))) (node (node (lf 3825377289) (lf 13087637548) (lf 6789149498030877360148) (lf 3825377289)) (node (lf 8120639541) (lf 7895990176750040891422) (lf 8120639541) (lf 8120639541)) (node (lf 1810643) (lf 1008918473160114252) (lf 1810643) (lf 1810643)) (node (lf 8121032761) (lf 114359611818052) (lf 8121032761) (lf 8121032761))) (node (node (lf 15503581351) (lf 16644333688) (lf 9076870023447705403414) (lf 15503581351)) (node (lf 12819292319) (lf 9150449846254446313516) (lf 12819292319) (lf 12819292319)) (node (lf 1990851) (lf 1130485978969063432) (lf 1990851) (lf 1990851)) (node (lf 3408153) (lf 5534689829625983565832) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204357) (lf 3211559) (lf 747672311913824264) (lf 1204357)) (node (lf 101166882259080) (lf 918821190502694928) (lf 828752498369429540) (lf 101166882259080)) (node (lf 97926090784102505085681668) (lf 9298113870836938735660) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7986815079) (lf 1130537656016338952) (lf 7986815079) (lf 7986815079))) (node (node (lf 13624254603) (lf 3473755) (lf 6789140486433576091660) (lf 13624254603)) (node (lf 8781505959783715618958) (lf 1135019264605519888) (lf 9076861042636729712710) (lf 8781505959783715618958)) (node (lf 130305886871693) (lf 7527172400960118521908) (lf 130305886871693) (lf 130305886871693)) (node (lf 13503521126143666798638) (lf 828747553519894548) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 12013723795) (lf 138551552344080) (lf 6493992582353198022670) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 1116998268757737500) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705007206549) (lf 918839882334961728) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104664461525) (lf 1130517866820010022) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10551960965571011592206) (lf 1116992774085738550) (lf 936830093333495828) (lf 10551960965571011592206)) (node (lf 1564861) (lf 9298059819944828796958) (lf 1564861) (lf 1564861)) (node (lf 6241820701) (lf 15033172046) (lf 6241820701) (lf 6241820701)) (node (lf 1139548161054703836) (lf 1107994370387132486) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 2483101701) (lf 3260721) (lf 1107960283043233800) (lf 2483101701)) (node (lf 59926672416781) (lf 11543085072) (lf 1098968476817358884) (lf 59926672416781)) (node (lf 8486466154191170060422) (lf 7379517380278345973806) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282196226605860044900) (lf 1130504670935449612) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 112711552835717) (lf 3309933) (lf 7674638245168773726220) (lf 112711552835717)) (node (lf 11216124835161333661712) (lf 15033171984) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 61029271330887) (lf 9298113875234985246772) (lf 61029271330887) (lf 61029271330887)) (node (lf 62129856913457) (lf 747682760361295894) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 954862087049461892) (lf 136350381572124) (lf 7674674275065304383502) (lf 954862087049461892)) (node (lf 101717107957927) (lf 136347495546908) (lf 101717107957927) (lf 101717107957927)) (node (lf 122609976533143) (lf 9298167925027583557696) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905775440087) (lf 1130512369932877872) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1351843) (lf 1135017068199903304) (lf 738672809240461334) (lf 1351843)) (node (lf 4362575925) (lf 131951999451166) (lf 4362575925) (lf 4362575925)) (node (lf 15101321431) (lf 9150593984532266614870) (lf 15101321431) (lf 15101321431)) (node (lf 1729448235124916288) (lf 1130537662727225452) (lf 1729448235124916288) (lf 1729448235124916288)))) (node (node (node (lf 1543577607) (lf 3473729) (lf 639588117464072204) (lf 1543577607)) (node (lf 130304812884133) (lf 954862082686615568) (lf 8781587024572645507120) (lf 130304812884133)) (node (lf 7047028805) (lf 9150503890549486485550) (lf 7047028805) (lf 7047028805)) (node (lf 62129722466349) (lf 698139315632504846) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 81605370723237347941498886) (lf 3416479) (lf 1062926485121695756) (lf 81605370723237347941498886)) (node (lf 7717969971) (lf 900814488306286620) (lf 7717969971) (lf 7717969971)) (node (lf 62127843434513) (lf 900819986267308086) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507124990160) (lf 1071941933532561430) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 819742003734659206) (lf 864785697394393132) (lf 6493929535256949604372) (lf 819742003734659206)) (node (lf 9076626847213796245654) (lf 16643981340) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 794697) (lf 8855392028460266979400) (lf 794697) (lf 794697)) (node (lf 8121147497) (lf 1130512370469748792) (lf 8121147497) (lf 8121147497))) (node (node (lf 99517413499013) (lf 14228414548) (lf 82470351962134) (lf 99517413499013)) (node (lf 1135012671898681516) (lf 9150395803058917769260) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1892581) (lf 85221681618958) (lf 1892581) (lf 1892581)) (node (lf 3358987) (lf 7305541231908302716936) (lf 3358987) (lf 3358987)))) (node (node (node (lf 11208417415) (lf 3457357) (lf 8707529812508821061644) (lf 11208417415)) (node (lf 34637770711055) (lf 1080969471201902608) (lf 9002947957855609290808) (lf 34637770711055)) (node (lf 13758980235) (lf 123156980039726) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091565) (lf 137998239596558) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 44533509398543) (lf 105564055535632) (lf 6051198666989325418510) (lf 44533509398543)) (node (lf 93091568025198314593337380) (lf 918833285130780700) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 131956429430988) (lf 8855446061760190873654) (lf 131956429430988) (lf 131956429430988)) (node (lf 68727597867061) (lf 1130517866685792292) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1261038683465875464) (lf 1008901980485435427) (lf 7674638249566820237332) (lf 1261038683465875464)) (node (lf 136901614297269) (lf 7822230222052832739358) (lf 136901614297269) (lf 136901614297269)) (node (lf 1827027) (lf 9150539935839179931724) (lf 1827027) (lf 1827027)) (node (lf 16712122612) (lf 130852286480452) (lf 16712122612) (lf 16712122612))) (node (node (lf 127005875364007) (lf 86863432089616) (lf 7305658340891777351716) (lf 127005875364007)) (node (lf 4362543153) (lf 7822320301741961707564) (lf 4362543153) (lf 4362543153)) (node (lf 7315726437) (lf 792718755695558664) (lf 7315726437) (lf 7315726437)) (node (lf 3440925) (lf 666607516205088776) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204359) (lf 3326247) (lf 792708308187611144) (lf 1204359)) (node (lf 11611234443) (lf 1134993975837704208) (lf 936838887815807012) (lf 11611234443)) (node (lf 1630279) (lf 9150593961442522431532) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 698139315498287116) (lf 7449927719) (lf 7449927719))) (node (node (lf 7453250302387237781643) (lf 3162467) (lf 738667311682322444) (lf 7453250302387237781643)) (node (lf 26941189365777) (lf 136347495546896) (lf 1107999865462128720) (lf 26941189365777)) (node (lf 1062970472298815690) (lf 8855337974269622157364) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 131957436268774) (lf 137998641954836) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 29139004465171) (lf 94568939094044) (lf 7674584203072756809742) (lf 29139004465171)) (node (lf 9002857885867424645268) (lf 954873077803057180) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134154714497172) (lf 112163071557696) (lf 134154714497172) (lf 134154714497172)) (node (lf 9298276040563618513076) (lf 1130533259983028262) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12819095703) (lf 900827140743299136) (lf 1071938082557460500) (lf 12819095703)) (node (lf 2056381) (lf 9298077834343338311710) (lf 2056381) (lf 2056381)) (node (lf 15101305045) (lf 16643981390) (lf 15101305045) (lf 15101305045)) (node (lf 9335178535360133824700) (lf 1071971070926241872) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2483200005) (lf 3359031) (lf 8707800026287440527368) (lf 2483200005)) (node (lf 90673421184014633310388236) (lf 918829986595848208) (lf 828759093023277104) (lf 90673421184014633310388236)) (node (lf 4899528773) (lf 7379562416274619760686) (lf 4899528773) (lf 4899528773)) (node (lf 13282196226605860028488) (lf 1130512367516958732) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 112161729912970) (lf 3482023) (lf 9076590794773249785868) (lf 112161729912970)) (node (lf 12953460911) (lf 1135043453861691408) (lf 12953460911) (lf 12953460911)) (node (lf 100948774286038799349235726) (lf 9150593965840568942644) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129722695729) (lf 828747553654112278) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3691241495) (lf 1597468) (lf 891790796243107854) (lf 3691241495)) (node (lf 135802102669479) (lf 1080980466318344220) (lf 135802102669479) (lf 135802102669479)) (node (lf 999917328870719638) (lf 131954281152576) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 135805189939383) (lf 138000521297968) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1351717) (lf 1080976073842098252) (lf 7674593214670058078230) (lf 1351717)) (node (lf 4094074925) (lf 7084333445201925619756) (lf 4094074925) (lf 4094074925)) (node (lf 794719) (lf 138552827412566) (lf 794719) (lf 794719)) (node (lf 3219847) (lf 1130538762238869612) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617368583) (lf 3195205) (lf 8707502790911056789516) (lf 2617368583)) (node (lf 8707709976289488486564) (lf 864791188308672528) (lf 1107982273276084272) (lf 8707709976289488486564)) (node (lf 5436416009) (lf 1080959575597367342) (lf 5436416009) (lf 5436416009)) (node (lf 110016824881924623630630988) (lf 747682759824424974) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 96217938911367) (lf 3539325) (lf 8707754992490189996044) (lf 96217938911367)) (node (lf 12282388627) (lf 1080958476085461020) (lf 12282388627) (lf 12282388627)) (node (lf 53331750395921) (lf 7896125297933001785398) (lf 53331750395921) (lf 53331750395921)) (node (lf 1990771) (lf 1107970730551590934) (lf 1990771) (lf 1990771))) (node (node (lf 963870386419851398) (lf 918841537910636588) (lf 6493992585651732906004) (lf 963870386419851398)) (node (lf 35737953558581) (lf 7527046288075924013086) (lf 35737953558581) (lf 35737953558581)) (node (lf 778333) (lf 8265105225299742343240) (lf 778333) (lf 778333)) (node (lf 66528440295481) (lf 1062950677531951160) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 30239724199943) (lf 15033720928) (lf 9076689879462610255894) (lf 30239724199943)) (node (lf 4362592287) (lf 7527091331768779194412) (lf 4362592287) (lf 4362592287)) (node (lf 1876131) (lf 130852286586990) (lf 1876131) (lf 1876131)) (node (lf 3211535) (lf 9076428662987640897544) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1122313) (lf 3408207) (lf 6051207673089068548108) (lf 1122313)) (node (lf 97318524510351) (lf 918844280247222288) (lf 9076861034940148318264) (lf 97318524510351)) (node (lf 42336231399437) (lf 138550143057966) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307497500845) (lf 1098963530759962638) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 44533509398537) (lf 109964249595920) (lf 8781316789903305113614) (lf 44533509398537)) (node (lf 134702591025331) (lf 1116991671687872540) (lf 134702591025331) (lf 134702591025331)) (node (lf 14430150867) (lf 9298239977124063477814) (lf 14430150867) (lf 14430150867)) (node (lf 139104933028083) (lf 1071946881670430756) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 221203) (lf 819754099167117364) (lf 828743699860488212) (lf 221203)) (node (lf 12953526453) (lf 98966650126366) (lf 12953526453) (lf 12953526453)) (node (lf 1728715) (lf 117661435084876) (lf 1728715) (lf 1728715)) (node (lf 16712106168) (lf 135250333057092) (lf 16712106168) (lf 16712106168))) (node (node (lf 11208532105) (lf 100059182235664) (lf 9002758795676143108132) (lf 11208532105)) (node (lf 12953559225) (lf 918828887218683948) (lf 12953559225) (lf 12953559225)) (node (lf 7852630117) (lf 85221278515208) (lf 7852630117) (lf 7852630117)) (node (lf 3359007) (lf 6124994647185017716744) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335435) (lf 3506477) (lf 7674674271766769500168) (lf 1335435)) (node (lf 15771984011) (lf 864785690750451728) (lf 891802893152731172) (lf 15771984011)) (node (lf 98531217821732469624815622) (lf 9298239971626505338924) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577847527) (lf 738675560435449868) (lf 16577847527) (lf 16577847527))) (node (node (lf 15944059559941) (lf 3178857) (lf 6789149493632830849036) (lf 15944059559941)) (node (lf 62125695688721) (lf 1080980466318344208) (lf 1108015258624950376) (lf 62125695688721)) (node (lf 1062970472097464460) (lf 8265060178308352278580) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 131957436235950) (lf 85222084116500) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 5704687637) (lf 98966985670684) (lf 9076536752677232869390) (lf 5704687637)) (node (lf 65424767508519) (lf 954875276826345500) (lf 65424767508519) (lf 65424767508519)) (node (lf 7986667591) (lf 12885540928) (lf 7986667591) (lf 7986667591)) (node (lf 9298276040562678857908) (lf 1130537658029604902) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 15101075615) (lf 1080969474624847936) (lf 9076861015148939018260) (lf 15101075615)) (node (lf 2056383) (lf 1116979577060179998) (lf 2056383) (lf 2056383)) (node (lf 16980353237) (lf 9150593983432754987092) (lf 16980353237) (lf 16980353237)) (node (lf 8389533793) (lf 138004682096744) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 10000343173) (lf 3359035) (lf 8781713103371979554824) (lf 10000343173)) (node (lf 97318390292621) (lf 1008901980485435408) (lf 9076626843361478115376) (lf 97318390292621)) (node (lf 57729796874311) (lf 105564793733166) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906726059) (lf 76974069186572) (lf 15906726059) (lf 15906726059))) (node (node (lf 25839664226315) (lf 3277173) (lf 828739304229896204) (lf 25839664226315)) (node (lf 16174686381) (lf 783713199668314140) (lf 16174686381) (lf 16174686381)) (node (lf 44535523156041) (lf 131953475846196) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584161873) (lf 891797948437413910) (lf 7584161873) (lf 7584161873))) (node (node (lf 47832446984211) (lf 819744752982736926) (lf 7674737325460087685134) (lf 47832446984211)) (node (lf 135801968418967) (lf 1117010363385823260) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798001593970114710) (lf 918844280381472840) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9150697582724241866934) (lf 1130534360165761072) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10773348927598900822020) (lf 13691543628) (lf 8707655918795945803798) (lf 10773348927598900822020)) (node (lf 8389107757) (lf 8264925065921484406828) (lf 8389107757) (lf 8389107757)) (node (lf 123709958095056) (lf 9298276029010826690656) (lf 123709958095056) (lf 123709958095056)) (node (lf 3482023) (lf 1130538762775740532) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4765048839) (lf 3342661) (lf 6051198665889813790732) (lf 4765048839)) (node (lf 8707709976289488437388) (lf 963870381587218448) (lf 936849882932084792) (lf 8707709976289488437388)) (node (lf 13960290502) (lf 8855392014166615818286) (lf 13960290502) (lf 13960290502)) (node (lf 132507057873069) (lf 828747553117241358) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 95668115988618) (lf 3244417) (lf 9002947933666353479692) (lf 95668115988618)) (node (lf 1482805) (lf 864786790262095900) (lf 1482805) (lf 1482805)) (node (lf 62128917192721) (lf 1080963973643878454) (lf 62128917192721) (lf 62128917192721)) (node (lf 16443662547) (lf 792723704772952100) (lf 16443662547) (lf 16443662547))) (node (node (lf 188437) (lf 1080971124496269356) (lf 7674584206371291693076) (lf 188437)) (node (lf 66524816023607) (lf 94568603549726) (lf 66524816023607) (lf 66524816023607)) (node (lf 680011) (lf 123158724870216) (lf 680011) (lf 680011)) (node (lf 8121131113) (lf 1130537659237564472) (lf 8121131113) (lf 8121131113))) (node (node (lf 10847144912192639614982) (lf 1135039060579942512) (lf 1062931982680129558) (lf 10847144912192639614982)) (node (lf 12953575607) (lf 7379562415175108132908) (lf 12953575607) (lf 12953575607)) (node (lf 1892515) (lf 1130481580922486792) (lf 1892515) (lf 1892515)) (node (lf 3457297) (lf 639585918440816648) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13490004101) (lf 3244369) (lf 675616914483101708) (lf 13490004101)) (node (lf 96218744414351) (lf 1008916274136809488) (lf 114356189265988) (lf 96218744414351)) (node (lf 59928551661581) (lf 100067638165556) (lf 59928551661581) (lf 59928551661581)) (node (lf 8855504637150434525356) (lf 698140415546802196) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10035389090457605750792) (lf 10939383824) (lf 6789077437138304417806) (lf 10035389090457605750792)) (node (lf 134702859493557) (lf 918834384642424860) (lf 134702859493557) (lf 134702859493557)) (node (lf 14430134419) (lf 138550679928886) (lf 14430134419) (lf 14430134419)) (node (lf 139104664576181) (lf 792724804284579878) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1269899) (lf 1008905279020490804) (lf 9002839851673342902292) (lf 1269899)) (node (lf 1116998273120780468) (lf 100066161770526) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1663131) (lf 136353133035596) (lf 1663131) (lf 1663131)) (node (lf 1007723) (lf 108862053875782) (lf 1007723) (lf 1007723))) (node (node (lf 12416589989) (lf 123151744991248) (lf 7674638258362913259556) (lf 12416589989)) (node (lf 565315) (lf 9150503889449974857772) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 936833943771676680) (lf 7852564517) (lf 7852564517)) (node (lf 3490079) (lf 7305586267904576503816) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309861) (lf 6493992579054663139336) (lf 77978150488493595035746308)) (node (lf 96768164659336) (lf 783713199668314128) (lf 828752495953510436) (lf 96768164659336)) (node (lf 46734412161093) (lf 11543363628) (lf 46734412161093) (lf 46734412161093)) (node (lf 134156258156708) (lf 1071941932593037320) (lf 134156258156708) (lf 134156258156708))) (node (node (lf 80396297311661228071944203) (lf 3359067) (lf 9076473701182937939980) (lf 80396297311661228071944203)) (node (lf 8781505959783715651750) (lf 1008918473160097808) (lf 936857581124190278) (lf 8781505959783715651750)) (node (lf 100344827939109294114897932) (lf 9150449850652492824628) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129856700463) (lf 1130494775867523092) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10134659219) (lf 131954482479120) (lf 8781325797102559870990) (lf 10134659219)) (node (lf 134702859460757) (lf 954868679756480540) (lf 134702859460757) (lf 134702859460757)) (node (lf 5704818709) (lf 8855337980866691924032) (lf 5704818709) (lf 5704818709)) (node (lf 136905641205973) (lf 891803996086911014) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 85837127663780156267462668) (lf 864791194952532022) (lf 1107966880113000468) (lf 85837127663780156267462668)) (node (lf 417835) (lf 7896107270340352737310) (lf 417835) (lf 417835)) (node (lf 6510321693) (lf 1117010363385823310) (lf 6510321693) (lf 6510321693)) (node (lf 8389566573) (lf 1130534361642156102) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 1089541) (lf 3522863) (lf 74773770567688) (lf 1089541)) (node (lf 26941055082509) (lf 1080958476085461008) (lf 9002947946860493013028) (lf 26941055082509)) (node (lf 1035945575462789314) (lf 8264952088618760306734) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15503777959) (lf 792710508485935116) (lf 15503777959) (lf 15503777959))) (node (node (lf 81000833945388945089052676) (lf 3342697) (lf 6789194529629104635916) (lf 81000833945388945089052676)) (node (lf 11216124835161333678124) (lf 1117010363385823248) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 61028331806735) (lf 7896161325630509187124) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856946225) (lf 1130537656821645332) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 116558232961156) (lf 10939383836) (lf 8707655914397899292686) (lf 116558232961156)) (node (lf 93696104730989123407855638) (lf 1135019264605519900) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 118211661586583) (lf 117660629778496) (lf 118211661586583) (lf 118211661586583)) (node (lf 113038991888536552793096246) (lf 96767425675312) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1835200) (lf 918844288233209928) (lf 738672806824542230) (lf 1835200)) (node (lf 2056347) (lf 9150548917749667250206) (lf 2056347) (lf 2056347)) (node (lf 6376054863) (lf 9298276022413756923988) (lf 6376054863) (lf 6376054863)) (node (lf 8120967233) (lf 1071986464089030764) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 738671712145571973) (lf 3375425) (lf 6124958620587021942796) (lf 738671712145571973)) (node (lf 130304007577765) (lf 819754091852234768) (lf 891809490222497840) (lf 130304007577765)) (node (lf 5436416069) (lf 109962840309806) (lf 5436416069) (lf 5436416069)) (node (lf 59930564993069) (lf 1071941932861472780) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 43433863667727) (lf 3449251) (lf 891789696731480076) (lf 43433863667727)) (node (lf 3691421747) (lf 783720896249823260) (lf 3691421747) (lf 3691421747)) (node (lf 44535523123217) (lf 9150449851752004452406) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507192107185) (lf 137998776467478) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 100615985488007) (lf 10940039198) (lf 1071934784022577166) (lf 100615985488007)) (node (lf 7010591510958326464662) (lf 1135039055815114780) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794709) (lf 1080973869248528456) (lf 794709) (lf 794709)) (node (lf 66528440393833) (lf 101165472186424) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12148056197) (lf 1117009266760155220) (lf 9076626829067826954262) (lf 12148056197)) (node (lf 12685058221) (lf 7527082324569524437036) (lf 12685058221) (lf 12685058221)) (node (lf 942183) (lf 138554572243056) (lf 942183) (lf 942183)) (node (lf 3227913) (lf 6493884492663606050824) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10134610055) (lf 3342663) (lf 7305577262904345001996) (lf 10134610055)) (node (lf 61026184060967) (lf 105558351282192) (lf 891813888269008952) (lf 61026184060967)) (node (lf 5302231115) (lf 8855446057362144362542) (lf 5302231115) (lf 5302231115)) (node (lf 132507057823949) (lf 1130512367651176462) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 44531361898509) (lf 95668450738192) (lf 8781713105571002810380) (lf 44531361898509)) (node (lf 64325255864341) (lf 11677319196) (lf 64325255864341) (lf 64325255864341)) (node (lf 132506252353741) (lf 9298113876334496874550) (lf 132506252353741) (lf 132506252353741)) (node (lf 9224480056519836713138) (lf 891802896575283236) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 172041) (lf 878307492130979886) (lf 7674593213570546450452) (lf 172041)) (node (lf 8120705081) (lf 8855220868584682405918) (lf 8120705081) (lf 8120705081)) (node (lf 1810635) (lf 13690847308) (lf 1810635) (lf 1810635)) (node (lf 991289) (lf 10402725956) (lf 991289) (lf 991289))) (node (node (lf 12282290311) (lf 16644595832) (lf 6494001601647080685604) (lf 12282290311)) (node (lf 12819226783) (lf 105564659515436) (lf 12819226783) (lf 12819226783)) (node (lf 1990819) (lf 738675560167014408) (lf 1990819) (lf 1990819)) (node (lf 3424537) (lf 6124985639985762959368) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335429) (lf 3227943) (lf 6789194527430081380360) (lf 1335429)) (node (lf 1400875) (lf 86866653331472) (lf 9002839860469435924516) (lf 1400875)) (node (lf 97926681079912863791333380) (lf 116559775957036) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274567) (lf 1107970729612066824) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476787339) (lf 3539291) (lf 738667309266403340) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 13690830864) (lf 1062963868517335120) (lf 8781505959233624260750)) (node (lf 121510062301325) (lf 900818886755680308) (lf 121510062301325) (lf 121510062301325)) (node (lf 13503521126143398363182) (lf 828743703551475732) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14161207443) (lf 1335312) (lf 6789140487533087719438) (lf 14161207443)) (node (lf 9002857885867424759956) (lf 1135012667535654940) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134155184283858) (lf 7822338327135587500096) (lf 134155184283858) (lf 134155184283858)) (node (lf 139104664330421) (lf 91269867831334) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10551960982613777399830) (lf 1135007172595253302) (lf 8707800032884510294036) (lf 10551960982613777399830)) (node (lf 1548467) (lf 109961766567966) (lf 1548467) (lf 1548467)) (node (lf 8389369933) (lf 1117024657037197390) (lf 8389369933) (lf 8389369933)) (node (lf 1139548161054703804) (lf 114359612014672) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 4630585349) (lf 3326257) (lf 7674737322161552801800) (lf 4630585349)) (node (lf 33538124849165) (lf 819750793317302288) (lf 1107975676206317604) (lf 33538124849165)) (node (lf 1035945575395639430) (lf 7896026214343152943150) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13282160193960349040712) (lf 85221546950668) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 94567463469188) (lf 3162479) (lf 792710507210866700) (lf 94567463469188)) (node (lf 11879702701) (lf 1117024657037197328) (lf 11879702701) (lf 11879702701)) (node (lf 52232104501263) (lf 116560312827956) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584210993) (lf 1130494776001740822) (lf 7584210993) (lf 7584210993))) (node (node (lf 116560313360516) (lf 136352529055772) (lf 828740403741523982) (lf 116560313360516)) (node (lf 105015777091751) (lf 639004) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804653068439) (lf 123158187999296) (lf 135804653068439) (lf 135804653068439)) (node (lf 136905775440055) (lf 936845489918836784) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1368227) (lf 13423108168) (lf 9076536757075279380502) (lf 1368227)) (node (lf 4362575917) (lf 9298275992726942973982) (lf 4362575917) (lf 4362575917)) (node (lf 15101321375) (lf 123159664394326) (lf 15101321375) (lf 15101321375)) (node (lf 3162371) (lf 1108015258624950299) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617319431) (lf 3506497) (lf 7305550241306580729868) (lf 2617319431)) (node (lf 130303739076749) (lf 1116991671687872528) (lf 1062946276331290672) (lf 130303739076749)) (node (lf 4899512329) (lf 112161863598126) (lf 4899512329) (lf 4899512329)) (node (lf 68726792429613) (lf 698140415144149006) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 81605370723245044590043142) (lf 3441021) (lf 1107962482066489356) (lf 81605370723245044590043142)) (node (lf 12282405043) (lf 918828887084204060) (lf 12282405043) (lf 12282405043)) (node (lf 62127843418185) (lf 8265042165009354391606) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507124990128) (lf 1130534358420930582) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 963857191810515078) (lf 900814488306286627) (lf 6789077440436839301140) (lf 963857191810515078)) (node (lf 9076653869361651826838) (lf 16912449564) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 991329) (lf 9150539933640156676168) (lf 991329) (lf 991329)) (node (lf 991351) (lf 1130517868027969592) (lf 991351) (lf 991351))) (node (node (lf 125906229502117) (lf 14228676692) (lf 1107967979624628246) (lf 125906229502117)) (node (lf 1564735) (lf 9297969755648862617644) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 90170356359204) (lf 1925349) (lf 1925349)) (node (lf 3195149) (lf 7674476113383164837896) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13355901063) (lf 3490125) (lf 8781316788803793485836) (lf 13355901063)) (node (lf 61026049777679) (lf 1116998268757737488) (lf 9076734934150581715000) (lf 61026049777679)) (node (lf 15772246155) (lf 131953073193006) (lf 15772246155) (lf 15772246155)) (node (lf 132507057627309) (lf 1062934733740933134) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 26939175837705) (lf 107215269134352) (lf 6789068429939049660430) (lf 26939175837705)) (node (lf 93091568025198314593337364) (lf 954862082686615580) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728595) (lf 9150593966940080570422) (lf 1728595) (lf 1728595)) (node (lf 66528305913909) (lf 90170356203556) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1269787) (lf 1008901980485607470) (lf 792714905257377812) (lf 1269787)) (node (lf 12953526455) (lf 7896017198347805163550) (lf 12953526455) (lf 12953526455)) (node (lf 1827019) (lf 9298113888429124780108) (lf 1827019) (lf 1827019)) (node (lf 136905708437688) (lf 138004682096708) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 8486322024707295297670) (lf 94560953008144) (lf 7674593222366639472676) (lf 8486322024707295297670)) (node (lf 11806208975238779568176) (lf 9150485875051465343020) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852597349) (lf 1130500272620437512) (lf 7852597349) (lf 7852597349)) (node (lf 3473693) (lf 666607518621007880) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1335431) (lf 3375405) (lf 8781442887394336833544) (lf 1335431)) (node (lf 15772000427) (lf 10603446288) (lf 90166933356580) (lf 15772000427)) (node (lf 47834058006599) (lf 9298167914032467279916) (lf 47834058006599) (lf 47834058006599)) (node (lf 7986798663) (lf 666609718919331852) (lf 7986798663) (lf 7986798663))) (node (node (lf 1155085) (lf 3195235) (lf 8707601870102859120652) (lf 1155085)) (node (lf 62125695688749) (lf 138546787237904) (lf 8781713142954398154832) (lf 62125695688749)) (node (lf 990906280989769868) (lf 9298059832039456702516) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1080995317913796782) (lf 891797948303196180) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 46731190509587) (lf 107213926793244) (lf 738668411193950222) (lf 46731190509587)) (node (lf 1499191) (lf 1080973869248479260) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364884) (lf 963875879145553984) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9298276040563618382004) (lf 1071947981182058534) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 12819095695) (lf 918839888039215168) (lf 1098959680724336660) (lf 12819095695)) (node (lf 1564851) (lf 112160789856286) (lf 1564851) (lf 1564851)) (node (lf 15101305037) (lf 16912449614) (lf 15101305037) (lf 15101305037)) (node (lf 8389599345) (lf 129752774836328) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 4630683653) (lf 3408183) (lf 1062924286098735112) (lf 4630683653)) (node (lf 90673421238059478307651596) (lf 95662746484752) (lf 7305739412282139934768) (lf 90673421238059478307651596)) (node (lf 57729259987013) (lf 7822284274044454305838) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449976939) (lf 936833944040112140) (lf 7449976939) (lf 7449976939))) (node (node (lf 918828891447050372) (lf 3424627) (lf 828739301813977100) (lf 918828891447050372)) (node (lf 16174686383) (lf 16643981328) (lf 16174686383) (lf 16174686383)) (node (lf 100949364644900102929465358) (lf 9298167918430513791028) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584194641) (lf 1130504671606538262) (lf 7584194641) (lf 7584194641))) (node (node (lf 5838725143) (lf 774708756708950046) (lf 936826793187901454) (lf 5838725143)) (node (lf 135802102669463) (lf 1117009263874179100) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108007568553951382) (lf 9298276011418640646208) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1117028513516142806) (lf 1062946279485440048) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 29140078338053) (lf 1117004870861127756) (lf 6789194535126662774806) (lf 29140078338053)) (node (lf 4094074909) (lf 7379481350381815316524) (lf 4094074909) (lf 4094074909)) (node (lf 794705) (lf 9150666047623862812768) (lf 794705) (lf 794705)) (node (lf 3293443) (lf 1130537662861443182) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764852231) (lf 3227973) (lf 8781289767206029213708) (lf 4764852231)) (node (lf 8707655931444491223180) (lf 900819985864507408) (lf 8781713125362212110384) (lf 8707655931444491223180)) (node (lf 57729796874249) (lf 1116988373153202222) (lf 57729796874249) (lf 57729796874249)) (node (lf 110016382146554406048989228) (lf 1130494775464869902) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 783713206178758790) (lf 3383707) (lf 8781541968785162420236) (lf 783713206178758790)) (node (lf 16308953267) (lf 1116987273641295900) (lf 16308953267) (lf 16308953267)) (node (lf 62127843418129) (lf 8265060179407863906358) (lf 62127843418129) (lf 62127843418129)) (node (lf 7986913395) (lf 1130538756467507222) (lf 7986913395) (lf 7986913395))) (node (node (lf 7896026205551422750854) (lf 94568939372588) (lf 6789140490831622602772) (lf 7896026205551422750854)) (node (lf 3825655861) (lf 7895981169550786134046) (lf 3825655861) (lf 3825655861)) (node (lf 761931) (lf 9298122893429356281928) (lf 761931) (lf 761931)) (node (lf 8121147449) (lf 1130533261190987832) (lf 8121147449) (lf 8121147449))) (node (node (lf 10846928735012479320070) (lf 15033983072) (lf 936831192845123606) (lf 10846928735012479320070)) (node (lf 4228309039) (lf 8264961094718503436332) (lf 4228309039) (lf 4228309039)) (node (lf 1925351) (lf 698134917183275016) (lf 1925351) (lf 1925351)) (node (lf 3244303) (lf 5460875831733246869512) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4899086345) (lf 3457359) (lf 6124994649384040972300) (lf 4899086345)) (node (lf 97318524477583) (lf 109956397858832) (lf 936857579513495620) (lf 97318524477583)) (node (lf 59928820162629) (lf 7084369478396991160372) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127393965) (lf 1130537656418992142) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10035244958226898321416) (lf 112155286593552) (lf 6051207674188580175886) (lf 10035244958226898321416)) (node (lf 99517816152213) (lf 1135006070465789980) (lf 99517816152213) (lf 99517816152213)) (node (lf 16309199059) (lf 131953610063926) (lf 16309199059) (lf 16309199059)) (node (lf 136905641320661) (lf 1098968479434702884) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 221195) (lf 864790095440904244) (lf 7674674278363839266836) (lf 221195)) (node (lf 136902151184565) (lf 7527091324072197799966) (lf 136902151184565) (lf 136902151184565)) (node (lf 2056403) (lf 8855446073854818779212) (lf 2056403) (lf 2056403)) (node (lf 2056315) (lf 138005219033156) (lf 2056315) (lf 2056315))) (node (node (lf 12416589991) (lf 109955994845200) (lf 6789194542823244169252) (lf 12416589991)) (node (lf 12953559217) (lf 7822338316140471222316) (lf 12953559217) (lf 12953559217)) (node (lf 7315693637) (lf 137997836648456) (lf 7315693637) (lf 7315693637)) (node (lf 3408159) (lf 6493929528659879837704) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597579) (lf 3359023) (lf 828737105206640648) (lf 1597579)) (node (lf 8633859947400709554314) (lf 900814488306286608) (lf 8781541981979301953572) (lf 8633859947400709554314)) (node (lf 98531217821735768159698950) (lf 131952938975276) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911047) (lf 1130493675819008012) (lf 16040911047) (lf 16040911047))) (node (node (lf 24740957921293) (lf 3211625) (lf 747674508521160716) (lf 24740957921293)) (node (lf 35737416605713) (lf 1117009263874179088) (lf 1108019656671527016) (lf 35737416605713)) (node (lf 1062970472298815628) (lf 112162266251316) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 131407344877742) (lf 137998642249748) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 46732801187861) (lf 100066497314844) (lf 7305658328797149446158) (lf 46732801187861)) (node (lf 30239992635415) (lf 963882476215304220) (lf 30239992635415) (lf 30239992635415)) (node (lf 5839052823) (lf 9150539929242110165056) (lf 5839052823) (lf 5839052823)) (node (lf 2023543) (lf 1107976778201088038) (lf 2023543) (lf 2023543))) (node (node (lf 1573022) (lf 1116998271643877440) (lf 9076897043945958047764) (lf 1573022)) (node (lf 1466539) (lf 10603839518) (lf 1466539) (lf 1466539)) (node (lf 16980353229) (lf 123159530176596) (lf 16980353229) (lf 16980353229)) (node (lf 8389533761) (lf 134150821412968) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 11074084997) (lf 3391803) (lf 9076861008551869251592) (lf 11074084997)) (node (lf 130304007577771) (lf 1080959575597105168) (lf 891809487940780080) (lf 130304007577771)) (node (lf 44535120453641) (lf 7527172397661583638574) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943819) (lf 137998105378828) (lf 16040943819) (lf 16040943819))) (node (node (lf 43431850270731) (lf 3162487) (lf 8707691942095406694412) (lf 43431850270731)) (node (lf 132504104607917) (lf 819741997224149020) (lf 132504104607917) (lf 132504104607917)) (node (lf 53331750412365) (lf 136351522422836) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584161841) (lf 1130512368188047382) (lf 7584161841) (lf 7584161841))) (node (node (lf 47832447049751) (lf 900809546275553310) (lf 891790798524825614) (lf 47832447049751)) (node (lf 105015642742935) (lf 14362001436) (lf 105015642742935) (lf 105015642742935)) (node (lf 712789) (lf 7822338331533634011208) (lf 712789) (lf 712789)) (node (lf 1117028512710705334) (lf 1098975076504469552) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 88255274414894044026257412) (lf 117658683621454) (lf 8781442895090918227990) (lf 88255274414894044026257412)) (node (lf 8389107741) (lf 8855220876281263800364) (lf 8389107741) (lf 8389107741)) (node (lf 843877) (lf 136354475212896) (lf 843877) (lf 843877)) (node (lf 3514795) (lf 5239505895649074839560) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9597689991) (lf 3162439) (lf 6124985642184786214924) (lf 9597689991)) (node (lf 1433647) (lf 1116992771199516688) (lf 101162049634360) (lf 1433647)) (node (lf 114362699792520) (lf 9150539919346505515054) (lf 114362699792520) (lf 114362699792520)) (node (lf 139104127639757) (lf 1130504671069667342) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 95668115988614) (lf 3277185) (lf 1062926485121990668) (lf 95668115988614)) (node (lf 29140480991253) (lf 900815587817930780) (lf 29140480991253) (lf 29140480991253)) (node (lf 101553901350691461298454544) (lf 12214452278) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16443662515) (lf 1130500274499485732) (lf 16443662515) (lf 16443662515))) (node (node (lf 3825393673) (lf 1116987276527599660) (lf 738671709728833556) (lf 3825393673)) (node (lf 8120639543) (lf 6715398556030482104350) (lf 8120639543) (lf 8120639543)) (node (lf 1007691) (lf 131954818023496) (lf 1007691) (lf 1007691)) (node (lf 66528306077753) (lf 1130538758749208632) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 88859811120685952352403462) (lf 16107462768) (lf 1071939182069088278) (lf 88859811120685952352403462)) (node (lf 12953575599) (lf 7527136367765052981292) (lf 12953575599) (lf 12953575599)) (node (lf 1990891) (lf 698139315229851656) (lf 1990891) (lf 1990891)) (node (lf 3490065) (lf 7674485120582419595272) (lf 3490065) (lf 3490065)))) (node (node (node (lf 109960357789828) (lf 3293521) (lf 7674521151578461880332) (lf 109960357789828)) (node (lf 131403384971407) (lf 1117002666804314128) (lf 1107999865461932100) (lf 131403384971407)) (node (lf 100344237589254090412032012) (lf 7379562419573154644020) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9298240007368015970476) (lf 1130485979774369812) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10035389090457605734408) (lf 116559171977232) (lf 7305586271203111387150) (lf 10035389090457605734408)) (node (lf 101716973625493) (lf 1008906378532012060) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309182611) (lf 7527172407557188288576) (lf 16309182611) (lf 16309182611)) (node (lf 134706483601589) (lf 1130500274633703462) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10478020865789331144716) (lf 1116991674574110772) (lf 891794094777991188) (lf 10478020865789331144716)) (node (lf 516157) (lf 105563719991326) (lf 516157) (lf 516157)) (node (lf 9224371956932425629850) (lf 138552156323916) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2072827) (lf 138001997692998) (lf 2072827) (lf 2072827))) (node (node (lf 11879620745) (lf 136347495137296) (lf 792723701350400036) (lf 11879620745)) (node (lf 581699) (lf 9298077842039919706156) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 85221278810120) (lf 6778560549) (lf 6778560549)) (node (lf 3178789) (lf 7674521149379438624776) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p36508 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9940ed540b84be0382a04c86527f2076aa03c1612355501602080b88c2f0ffc30b851d0839500e4328891114a1d8c31553dda7ba2052a00c16722b90926124823d07514ffe09c841ca7fb21dc43053fb860604aa9fcc89110254fc643293f10c554fde2f68630a7eb18743a093f38bbe1a7a9f8c89111494fbe9bc889ca7db099c0ed53eb8bbe1c4a9f4c3fd0bf61414208453ba22a064c0a845398a7215b429d53e780e24c5a9f2c4f50a6d4f8e2838410a7c301049d453df86464f129eec845114e18b29edc3f9033d4f6601680292125148e30b852308394f5e020801b011649541d453d591221f221a7c62300ca10b21a6c34d072e0d3a9e9c03b01654f460298083000d4dae0d4936aa78b06ac9e253cf83560c740ee93870c654f360d5826503b603249e5c80f0faf23043eb53c9801a00240a653c78012053a9e2c61100b207725e7c6db0ed61cf2213c401084d2f0e035842a862b071c0918311862a0e3c188415582aa32241de8bc282ab0ecc1d683af179d05460aa801502a11c7608381248e2f1bc43768b368d071c742e887168cff1a0c2e7867e903722d440d4d218dda1bbc69053c38c1e18c29e0c21104e54efe1a2833704094ef631c8696a777022405752938db61c52936c3e3068d1d86936876125254ee6083814ea52749b493447618ec24a4a6b2c4cd09ba135c6b253b781462c829dac845114d06ee0d48031046206ea936c7690eba49b29d9c10702554ec636986390d014ebe04480d681670224059524d820e0224012473f8db61c6239dc73b0bb21cfa925d24b249a1a8c92453ad835e07be31281ee890f0f7c2434839918e20e29d5c25504ba085405853a9811202c29d3c17d01614e9604480d8a4ab0bcc092523da47a49529d1c1b1042a00929c5c05127154e8618e81dca73f186c9cec3ff08354e6e1ff805d083922f645988bca73306bc31085e8a72f1a6c3e1537f887e4dfa528d39714a21bac52653978dda1bbc550480180f2200446587c4a72b22849c9c8c110554e46317938f83b64e1e34d889c90ff224443f4829919220a29bfd37f270e01e29c6d37910f54e2e1ff841b271301e442f938791921f0a994c01526514e1610982849d4f3d741718ea6a70717a43c093818dc215fa9bfc3ff0356202c42f81dd0e4210729bec3fd081d4dee018803920c910661ff8418a6f3232442f5377835206ea9bac06100fd4dce1428698a6db1e049b6537187fa17c4224840ea6df1f44401536d8dba15fa9b5c2e30be600d40de53698be2113431853678e1e1e4205cc107024d02d605a800b01714d962cd8496a6c705cc1ec8135031d4d860b983db018e06429afc4e50da54d7638686fb0bd1121e10982b1051512062408557090d4d6e6978dbb0f3e37023c9c59f0f254d663bf87910f261b6c30085e8825f0ae436741298252003409747b5800e1ed43d953578c7e11c29aac06f26a91f9e46387e6a6ab10042988623085d495691d875724a948f63b4875324794d4e356860b0c654d462f981baa69f1b2406f534d8c4a1dca9a5c60b0d5218ca9a4c7270b8618c29a3c193029e4ca600d80d8800b00140009328a68b0b5c1d45343859e0d229a0c1932682035a937d34324d21d4c93753438ed21d5c94a53418036053a592c8c911392b5e5458b2501462b5a99fc10702a54cf61fb83a8a67713d42bf48af919222ba99cce731ce215fa99bd333113d216e448885aa66b064c0a6801b01ad4cce4658800a663064c06e532f85ba0df2996c10726330114184812a9013064c98c47bb8f762022995c17d01294ca62f8863125d21042442c8b3110910a62008428a64f100421553258c3e4c8e3138286a62f100498b5321a5ce39620abc01b02ad4c7e611879918494c761ef83faa6371ef43fd531981b2006c0a653178c4e10aa98ac1af03dd4c4e1e083faa62304340a6530f820e0532986c213055e0a2a985c59b0a214c263119307880210ba982c4010c4e10ba981c1af0c4e07ba980c59709c6125a97fc8570fa323043e8487391ae21ca455c8c111554bf636d8712a5f7165c24b48dd9182237297cc59907924bde3bf879290ef232c42a47bd8f7a21da40cc8cd10314bd615a83faa5e7216c4488806a5e30f0c967488390aa232c44152ef9066231c3f652ed86f61dca975c63125d32154465889ea5cf05e40be80d8a5cb0a9414d8a32a5c718e433d48cf9066231c46752e1891215fa96fc213050d4b761098675038a095296dc5cd0e714b662ec85df0d294b5e2e685cf0d294b5695588d2a5a7187439c52d1836206cc1d452cf84260962966c80b1192214a965c77f079619dc3ca482787a2209a964c7bd0fba03ea3f5c8490fbf23343f547bf8f7e1f7a963c3c704260abc0e092c509220952962c1c1078e094a418c8cd10614b0e20184050afd4b0647a88f300494afe245857ea57b0ef42c992a8a577192c11b52b984260f1c1d452b782e2164c0c1489594ee031c5054827858e0c9a34ec7ff0d37232440540df8d36175c34e40dd81ba004c06f47c18f82209a3d8c7b1112a172a411c8b51045207e46b881ea56b041c01252b389ea144a958c05f01b14abe42387f591ae1fd23fec8930ff94ab61e38254a5571efc3f852a982e2027c0c292a781f62ff63f588cd0fb52a2e5458bfd014228a2545c09f014a2a2a952c46b0929) (ReplayFast.packedGroup 6 0x48843b487530eba482c91492270a62188c453c337179d104612e81070f9200f491085f107fa10420eec61103564db40ee42f985f20ea240ac10727f5097640a94ae84af095c1c8825c902b1f240fd91ab23de52bc0ae915d24421f2402c820323fa18440d59477222a09940ed8815108a229c9109489290951de29d87c9007a019491086110356080c8fe807f086248542f894770c5e227c44e88cb1192215440581db04be52d606d94b38f9200f491085f107fa006c04490930066104620893e90a064fec91353d9889a4f62a58c623264d52be8d58163241552b631387c929570194993425184a20ea2a54c03727b1529609294a1803602baa4fc065292f187c993541f8c1a4db49ef453ba91214ea9ffd3fd273914ee3e4853b27fe45740b4820324154ffe91093ff283d0d0e1a181950299507ea4f91ab020e1f24030922124361104a4b8b258c1e507c59293c28a77488490d84410c1e47f4a509497244247f4a4f91ab243611040d5860f07fe14eaa50c8c9113a51f2a4fd22124361104a4b885f27ff17c490a485f8356183c1ff93c3113a2324405885f27fe0772a4bd2212436525c21b92148fe31fc41c588931085525e8f794a5292e07ec3e454978f92457490d920b02c646ac083949f10ca2244452949729424882a4ec1072939529e16e812aa94b1f248f781fb02d2482aa51c8451029507e0d583ff1016217c0ee941f08395286307947ca93f1f2403192210882183c1ff841d0c2e146c914949d868a054aa4dc03d26e9526619683a8a92f07e48fe538f83564d4c133938ea91f017c03f548d8016036a9c8c1ab04ce1ab49c8545da70e18baa15c6bf0c5d14ee405885f03ba076c20e831704ca146c29d54078db61d02a00c03726d24ba49ec53e38eaa4e849b6d3870c614d1e0309346a6931d949e1500988ca4c9a3e4d0092442116417d441b80e24c9a17dd00927c647bc027922127c647bc308841b05f6146c8049489291a45749b691ab0a6201bc9149349062e4c3c90a922107fa17c40179369113e2294465889110aa1f240c98411222a140ca1553e3a91e51729ecc3fd0be24f8a20dc2fb0a364024910921b07fe183c028841d10c22194465889110aa2294a429221242a17c4017854b08210bee17d91fd20124884a2e9489280e106c914860d27b2500403781f7267e47bc18b81ab009e0774a45d48b10295006910841b24521834a4490092436014430b886511222294a4253d9a802402220dd4072912517417d91fd20123bb47758337291a4574083933f02a2004c004804900de01b40338195243647bc88a841b27b2495412480aea91b059c80447eb8fd60fba9b6c161201114661ff8518a4474db42bf810f0a01106e0d592210c1e0ffc3e587c9108a224443388a71026106c9fb863303b6488c350825f2919231630688c4a92b0ff420854938d5218baa48c1ab03b9512e0d58611289550c631e9430a91f0bec0fb91fca65f0fa499754098356516c1379408a91b1a1c91294838c3a4ef2a15d40527b3424c9ec93d781c601e20f7c06d035e0d140f753498c2206ac0ee8815108a231645388c526910beea2e90092906146ca15921b0802488422c82911dda3bac10381af00e205848d58531066648a4306875302ce4574083930f032a064c88a804b01d2523403c802727b200949eb82fb0e39523691087cb291721144539484a9131d8c910542ba44211641ff860f00a21074432885f112223240b5816102ce22943e1920b235645740839479244e0c0ca1580ef2126521e0208124a90b4da490a5483a0120a44a2e8207280205848d5806d06664cfa9f6c1ab27d95206308940ca8ff17c430586ad0c5d51f635f8632a8f703bc03c54798bde1d649e154778d7e4882a3ac63b0afd51ce0389304a8e30dd40d353b58f964ed4317546fa76a1f2aa1ac5ed0d6a18ba295c52b2869226e40a85cb108a226aa35c40128d551b6200806f0a6210b2a35c431085551a61f4819e9153232c45447d391921f4a458c8c11161511611685f708fa5112a33c829055151460d59450a8cb064c0a7483d91ae20f41c5546388e602c2a30c78717fd50360d5940ca80f501c804545f8db61cdaa2ed20b02d64022a2dc61309624e72a2cc31b281d146628f841c8a2b14542b28518a8af05a48ae9455807a01faa23c05d288d4f461e182528f731cc429c47b38c3601740d583ff010609949e887b90f6e1ecc42288911196219c40987d5083a077c09f80c8a8a703343eb8862a8a3076c15588299052202aa27c3910509513601d807e82af055c06b544b86360772a24c375033d0bce17d82f30751511e30b93f9274306ac9d0440f881e11f491154458c6e195aa21c3030251510628d873aa87f0bec1d4543d83260362a1dc5db0bba0092a1cc3ff0646148ca0793f9a7f22192a1bc193274950d6292857ea75f064c9d7543384be036aa18c275047e023c10f542f80a2185a1a0c6df07510cee19d8341075150b60c993b8a85701e40b5816102ce009c90591ab22ba0c0c38e48979196225c2e55429919222faa13c08901b508f6020808b047a02baa12c1ab009e4e8630c93a0a84718e433e542187fa00bc208541f8a36507618b8152a8371b6c39c5419a7d619e2a0bc7df0fed505610d83a8a82700bc9f454118356186419181dca81f06ac30d81dca81b)) (q (ReplayFast.packedGroup 6 0x323e1019481014e025453b946d007601fc0098d4302723334a5783e5068e066c16785af191e351426e8d4705820af468091ab06c2456c9ab91e8a2b748240ad915aa95f067c15d80aea8db039c3e8909128da4232a56c203012a46a48d691a1234a129488a935726f222741af94a98d7a18d2a52c521240952762f8915ca91729ec09c8a56a9130e341a854858c22186c90e4a5d826e297292ac26524a94d9e0769366a9030254a189222a8fb1da431a5479a34a46b48d1860f0ed21b04a3bd39d27de18d2981d1a100aa46a498191a2a8db0c6c9ab545ba40e455c906875726d9516628393cea8af15b42de54458b7e4df29fed3fd08394ffe2838a78a35f183c252805700664ffc9a051a7a35a46948d391af234217c402a88cca873227431ac6350b7e18ca90fc4a7094a487aa18c06508511d5e3ab92110ea648328fec75523f950be236932a9dd33b9c774857ea81f11e49be540981da039c84553e3800e214a053d3750076009c0068061012a054c18b93e32812029c88b9113208a4444307934110a621dc34d889f1dd64e3488586c103f24432053d409012a01849ba803b001a054c18b93e3007a029c252935714ee1f4607680e7211607e48444315a11211e48f540a7804e4874848921322b6039c04184792682215c3e880a70232046c5248a7906d60b3c185831524120f043858a6506ce29faa04c06108515006974938ca7f74e1c9c653e38852488a9e7d38d0be200dc44f887729294f368f691fb244e18449c8869b113a4f2e9c69212a73f183c9ce539180aa52029c7c61103b521fe43f88a4a71b17c4317537f8c3e10b29bdc60f0d824e749c684dea6cf015413281db2796033a9b0c6c10d6248aa9abc8bb26a34fe4775534188f24dc299ac7750db61dca981c61b04ca4b7691488baa59717bc3af86348eaf1d5c3b4922ea577183c9b644198c1e1b04319889d26f24e7420c80570a3a4472954d1150c3609949145255819a4f2c0ed522990ce528c0ed5227a3f61b0490e5225862e0542911c45308764872910c6270859486e30c937ea42b4b0c91147b381ca1eca905c055279947f630893cea3df0eec95451ab808252928aec6112721237e308938e91af1844a3e48cd8c224f8a465c613281123260339334918f019c9a0480980ce2022461c3bd25752306036949c91731104a3c48b78096520245ac6a7288922ce027940c91330174a1c452387fe148a449c05d28b122460849254911f06a49a8488d8efe4d9a0c1c1710305062e0b9818a832305cc0c847898ef21e220dcc1a9037106fe0d481be837b06a40de418582e206120c3c171030d05fe0b8817e830305c40c0440b87fa102a206c3fd0819104e1fe8412904f0d54413418f82e6063a0c6c1730319077e0d581de83af06ac0eb441d87fe10720edc1ab03b507660d581d890df0abc96e441f87fe107a428c44d29511ebe42887ae8fe721443f94845912621ba417c845105d1f2e42287ca8f6f22443db486591222192436c8b510d91f7645a87dc910f231c4434833918e20ca3f1c8cd0fc51f3646687cc90d72334435483f91ae20fa082c8d70209021e46b8086906b235c41a488b9166237a444c8b3118521f6460887c8f9f232c3e740079192001a36cc8b90db1221e45b86d88b9722642e54561911e1582421c88b0ac121064468560907f221c2b047e3911215821c5c84307151f86420838a8f9b20fc1c541058fc204123d7c7e30209021e3e68086800f1ebc00347b78f6e001a88ac61b00ba12949ce50938c3e109a776c05728b53bae02e940e869f10041a74bc3888650ba45fc401178506ee2fc81ba917701749cf4855806a4dea415c40326ad1e4e3bf87928f9316ac9b0411182f60442373c7810dcd087e0d8821e88e3100c23841d1835a0742320c7830c811e463bf87908f1f1dfc3c7478d8efe1e32216c40108590b6e0d982da8a031014280419b82f2066a3cac77f0f291b56311946c8a7706c4a18452d80e24c0a217c59f2595104602b805d221509761cf83990691025604a921b0a7601748f78057222a1f2412e806108222024215c14b03c20372208c7c9012a486c29d8057222a4d1c12e440f89ea14ca04ad1ab0f920974030841103f6482ca56816922ba00f40fc922126aa48a43068627080210bc29685270a36041c0d78025242a17c42188631113e227445088cb1192230442a88bb117e20ac2078727062e0d5c1ad9303261e0f9c21588092126086412f91fd1dd64454145809501ca11bc155850d8d421a52215c25d1dd63bb4a02808d0a0615fc379850d244d103e12e84110c4e10043e48061085e14b42939355245207ec90594ad02d2457408381af007a009491092150be20ff42188eeb1dda1b5436b9227085615fc237808d0bd2424c3008033081d202e183871c8857143405c4411a4421f242159215086247bc30881ab04ba0184a00936922ba227c44e88cb1192215440592252416104400081db04be080c8fe8265296a4452912d221242a17c42188611035609749aa9229063a4f8c0ec805504be4cc488a442ba3de10043e4825d00c210ac2ee861f244a515c90592210c2210043e4825d00c24fec88a9215089a4da4a00889f22ba232c01e810710aa52cc01254578f9209740309456a7f7488430881ab00aa09bca4581daa6db1134a0051ab84ba) (q (ReplayFast.packedGroup 6 0x48743b4920890c711dc9b8485f8b5e16f20efc13503bd21662d981a08faf16643c647d18a822a423abc0612771104630f930682130164a2540cf8606143a065c5f1283d000e053807b00fa10c404a80cb040a104488b91f123fe1cf490e922b242e033c3ab92eb23e21cf490e922b080209940768055281a4d9c92a880d03120204001887727d248b4084922f0c462f3c191c36f033d04268d691f10e3e0c8c2908a5d120228ec0ae802507c6457c08483508eaf1d5c3048619245e0cdc5e7875b24591d5e07693670312053c9dc810f0a96153c2a28a9b154a171e2ca8510819f10c488b91f123fe1cf490e807b2456099407680550b8e46b436185b709be21ec3e9869b019e04d40eb473d80aa4aa22e3c07b25d6445c91591f123fe03b41029367031205441b98a948823025405380cb040a10443b184310eae171c885911300b21cf442f45c780a6171c8f391ed0d8212943e8475780f610c43ab910b221a444402c861111be17c49b49119283e0774451861f223a0c5c4428bcf10b2446a3abc75723ce1f5c076887e8eaf014c308875723f217c49b4941f03ba228c9028317110a188c5e7920310b314142db81390aa5104604a80a701961d8c208480b913a4e32379d3910d824fea208c20508621bcc405910b221a444c30886c1082218d446f889d0d364de477581db04be0c5c88c861727ea4472405c5c723ce47b436084a500ae1f4630794768b8f1d5c2e391fa8de701ec03e84310de643dc88591110c2217c49b690ed020e4cfc18b836b03ba04ac28180048de71bcc8d091e70fae47ac07686c10c6a227c450887710fa214426f91530b664cfc1b781a68de71d5c37991f88eaf4e44360869b28711bce30880550be24da49b681dd113a0c5c34d939123464cfc8aa40cb81961bcc101816324191bce0658203014e10c4379910b221e016418d92190e7b17c488846f38196029c04a86f30406058c8f446f3840610c4308873d240e1f443ab92090de644523abc07b26121d5a3e8c203240e17c4308807b086218c4a0f889d24224de488a930924111cf6029843128961a6c44e87d08197029c04a80cb21ee442c88b82030e7a443a3eac16921d91cf6308807b086244443b4936d26d243b444f810710ee054c6a28317208a4c0c00285032809032e10180a70862025406591ad2342469439e91a9222a4de444e84310fa31da4a54473d840601ec2189309234d032e05380cb08b91bce9bc889d0d7a4e322e3d115062b4de418a40cb8196080c053807b00fa10c42e391e9241a3b84771920700aa17c437981072772054c18b83e503ba1d5c3ae833d241e202c11e83a88de74834308920722ae516c428936d0c46214c3a1875d0d36483ca4886db062e1cf22e3c0950b8e05a48af8107277204940a98195059e4d541a445c78fa23b6476d91eb0ed205a42f89153020e4ee4a028125047a054c0ca850305ba0b3c1d48249060e02d48fa84730816216443b88bd113e1bcc2e393688fa301543b481690fa217c43ea93028fa31f448ac8317267d1f5e25393070c3e47ca3eac8cd062e054c083935522c51f4630894910d360c5644e94a88197080c053807b0862025418a87d10faa218c06591ed235e47aa065c1ab01961f5c1fe921290c74244844908f222a17c49bc889d26911f5e0418055290a032c9098033191d1f5690491e9019642323e8d21d23e24254065c0550106039c252911526ae218c18b87d702a2062406543158406029c03d8431012a295c6a181072772054c0c48317062a47a4906908d00aa18446a292cd29210c5618a87d501ce4f2c3e847d5a79a47c484a8055010600cc3ea80cb2457129c983861f24551f563ea87d710ee203c9be85bf29214f363b493f9279a42229fcc5f11a8a21dc44f863125d718249834d439a8605a48a9905d22be18446a285f10ed24baa52bd20702d2456408393b902a6062418b8a56a79b01549814315862a11e49e5c055212a4c0e2f892198ed2077252bd21723d6423c02a86112922039c041880f0fae295c0654d43a3d24834308935528b5323e6a288530d36001ca4881012839295e25393070c3e486243fc6bd0b6e137c43f8634814f0254053948114ae323c87b80632442444c02d81fb03f2445c887910d0c1e1b04a3e889d26f21462647c095014e520452b8d4300c648840fd81f926061294647937f82c647da9a0c5ef0ebe18c2981c1632411351601993409a87018c91091a900ae12940fd81f928f117ee2fd9494991f03b453b4a5794ae029c87b910b2902445c647910d012a50c4889861100b208146a180f3208a00ec03f80150a3e057420e90ed26f2049444e83031a89350e05394812862350c889515ba9224fe420e4d459172446a6a1d0f71a03147c53d4ccd82721072647ca57222e029ca40809521ee442c64791130c220164101910f2896204c4328518991f0164032834f26fe447488c86ab23fa080c8874a57a8625204053809514ae323c25293cd2439323e6478053040a29dc07691ff23f6479c30788cb26ae445444c9201062e4de4902889d0c3a2f3c90185ef0d7a18ba647d1a9094a4c0a52bd4312902029c04a8203295a014c64784a5243e48748f692090c22512c18d869b113a295c26693ca94af29ec52b8137069a282c30e83e5068e066c16b85af0e6e29f43a184c90c69) (ReplayFast.packedGroup 6 0x41c8ab4a7f84864a34029929d14fe080493a4a7f94fe07d49194a7f8ed21104030805d14fe46740838b250be24a1253fc60f0ed24db49424a11913a4de476d851b0839090e88592590486009c01f803d00764a14918919d21d2141c113929d0f6711348d64315886246b2121c0530486452c2008061221649643d9923326ea10c422d9285253a4a642f886110d8218bc18a889f21d221dc04491a710a248c48ce81ad25691ece030807f03f649d40d7840100c2442c92c843108b64a1494e92990ed21b0431a889f10ee21446a2919d249a43a2121c0532216496405d93750862116c942929d253217c453f86c1246607ec93a87690c6a227c43b933310a2467408381f521d9014e94e8053251a019412187b321d200ec508923300fe29fe21890f6942329fc8f14053a3c6090c8a580530a3e2844919929d03f607d4307844124ea48c420e87690be6444a508c51f00a6442c92c8265253a186c2209229083921f63b4927484871ecc87491e3142248c48b1843110fa48cc0fd9275253a1da42f98243251a016c28f860f083a444e9f793c2848706bc218808900be00ec2009113250a469c30592a10faa0a04121487d88622844918887d251a4a1494e91130c22469a43ec0590112017c28f861b083a219ca51887ca2c71ecc874805f2899445e28f843b0839284610091168f67478c3d9914b1422458a8f4c03f00fd458e02f9162a35f00fc12b51ad8bfe4ddc979949494231ecc8a5843100be478c885925914fe48cc0b19275040248c494e8031044e17cc308888f0ffe4ccc09e889f251a18bc22d86c125311ece8f1910b24b2020c07287b3031228449198a7f83f6445a508d10b24b2482c47bc61125391ece53f843122164964072808323c6014c47b928d0a72147c0b18a1124ea04cc8d687b303f648ca8d6c031040248c247bc09708b64a1494e929909320ff401984791a8a23dc50688530266001a53fd10b24b2039453f51a194f604dc5054a7fa3c646848d68a7b0a8a058ca458a7f06e649d28d6d431251a110494e51a1a3c614e4032916380fe00f40ae919ca217442c8d050f788b643da88cc1bd2461442e1019275221644648ce81ff253a48c4308936b0be646b2885c4312216452c02a9119233a4a742208611251a019410181ff24ea48c49b587ff0d36076c13794972541446601e910b229644648f18061020e458c946805700fe10c40fc820303fe4a74919927524621da42f98b24a3534ccc0de516380c2442c0fc807f246610c422d90f725394466101911782c649d2885d29d250a11348d7928503fe48c494e911721d200c42f99163040649d40fc9119221646a401e92990d4246749b5880710b64df423984eaa35f4a14218807d2231458e30891a0a233017c03f81f9253a48cc88b91630c2243a400d9119113e227443b8aa71a8a4a3422d9298a2c7445c87481f9246618448b192991a8a21dc44f9118a2c7445c87481f9040607fc91880310be648cc308927500be01fc22d928d00ba458c09e8769164a478a8d6d333113e1d9431851a9806217cc919861124ea0c549c69299113e227443b9333292a4dac0de8503233a0b7401e91a9003604aa8d4c03d00be2a9c946911d88b601fa88bd11d2532445c0fc81ff246648c430892850892469a88ec05f0076447403f51a7807217cc317889f10ee4ccc9be937708e608849e9511d8112017c88e92a10c1610c422d928d22c62a9c8d0c1f92465458e44e9118a2bf1aa49505157a6da467288ec27b01b5446610181ff24ea48c43b485f30c61444e02f845b22264a6288bc05f22271aac36092a124b2443e13d9426a21700ec87486bd062943de03e9299250a452c24f925900aa17c4308820324ea1da4981936d0c620c6c8ce889f23c621dc999810703fe43b691886f3807252540de8503294d127e30886f2893312642b3849e9db71a6c5538eeb0036507209ec61b00ba06ac1ff869b26f22a9c775841d010204f40034c8f8c36017413384a325b92a9e30d805d0d3621f6a1981da8fab0a0428cc62126290c56a008d448487009406b82d507ca0d2a053c60f113e227443b937926e2130c9ce40038006018c12180a7260a444a053c7d50486000c0538431012a07ec0fc9117221e443430786c128fa22744519379110a106418a90f68833016c28c4315a21e1da4079904508620c5488e84190a3a132c2a9850302d221f2548c6f50bd121f6a0290ec8fab090c00187d521ee07ec0b1910e8fab090c76d800303f6443c88b91130ed20c5488e851d0ee62a9a18ad10f11821f52121c00303f60c5210fc2430c7a087a26fc3dd07f50c5688584df00ae02542528003014e10c443e80ed23fe323c3078315273921fe02b8eed04d2514a43ec87d241a137c04a84a50006058c8d68a910a3a05a491788c122bd21f604a84df094a029c218876310fd21ee36086ab24011f46167830a89bf000c0fd800300c6029c04a84df22321884983845c89bf442c0538431012a3b6c90e91fb244e21ec0768635114221f426f809501da1f428a9c21b0bd1446e9748634a2334c1490f51118a421c9a885c1f90005202e9bc880a9db7000c0319304843f022c10f4d4387821c72647c76903f647da552c85115374ba43154a5d8e16143a52bc4a51521237e2fb8083006608b405492ff26f922f6287812a90f7)))) (q (q (ReplayFast.packedGroup 6 0x3740c9915e845f4a74029903f005a223c112822f044217cc0de82f70492496413d81b501761a147d78fb303a6184410487e10d36227431786a107f20b0a3f0c611009e4e3ca4882c707ae09cc41187e0a23318442f986c10c5d23de03594968bf714242fd4891820e186c029903f009e09240c99465261e146c18b915a84934fec9818053207e452c0259285005e224403c93d5114a1f0c34d8249246623dca06949124b20c5c94e85f10c621d0c88c83f906f944669fd930300a640fc8a5804b250a00bc44880790f8a4ccc90482dd05fe446247bc24911ee48ca9fdd2752606014c81f914b00964a14017889100f24f54452824924664a749fcc6110ed24da2903c5df0e3122468a58053207e03a492c889107f2481a448d14b00a640fc07190e9241203a492c823d00823ed47d8819f243e49d444892eb0e3a0654a1f426d8be600b4308804b0f8a1f0c999869b111e06f445b938f29220b1c1da826b04da20f440b8236a7af1b2434c45b78056113c3d944e18b6e1382124c249253948ae1d486df8dbe0b6a124c053207e092492c914b01d20bdc310804b24564a34038946b250a00bc2f880790f8a4f5443b88a5292a1afc9cac54b0c694d9e03c93d5114a4a8635f938ca457014c81f84450c1e452c025824924b203a495087c326f210648f1806d083a146c9b3927506664cfc915536780a640fc12492592296012c074844525424f544528769267b1afc31a52a180a640fc03c802d02d64d9c918441b8be6458a19fc60f088a00b413cc5f326f5092694e82f70c42452c029903f25420924218844508364a32124c2f704f21884029903f00963ed47d893cb21d207c4918802d00f203ac94c86c925ba478c03681f7262a49d419f833902ca09248ce82c3047a4cf2950d2a103e248c2950c2f70c4217cc0fb927525424a34038946b03ee49d49ea88a5272a4f36350947ca72b0bdc13c934981be0bda950d3d5114a014c81f8445269118ce2ef85cf0e310bde9eb92dd23c64c0c17b90e900a640fc45293d52796452c0338633009e4f34919463380a640fc17b90e9260622949ea93cb22962274950929d0c6648c49f6939524b14fb62f9860b0d5a20548b153d7a5424c0c94e8633246217cc3059492a79700a402593d68c674b748f18053207e4a843199233009e4c0c17b90e92416452c9e587c30d364a749c7825f266118ce94e92a10c661ab40f892588c674f2c9ea88a526064a8494e860b0c661da49b353cba5ba478c029903f27960124027804b2466452c9e6c19300a640fc0b3816b233a49d4199930ea7974c0c029903f05ee43a4014929d254201e407180ef229649649ca889d0ec64d2a9cad2dd23c64a8494e860b0d362024998831704ee5244919537ba76a01e29abd2e926f94c0e94e805308b240fa17bd29d00a640fc22c82f6a55311cc9be515f82c2478a17bd29d05ee48c42f992a900a640fc96e91e3250a48ac121c041280a1c7428182dd0486525217bd2a900a640fc17b919d22be452c025930300f20594074927503fa4962981d15f22964a8494e860b27aa4d5c45292590d5a0c128afc2f7233a457c946806b274a4846029903f02b2484217bc053207e010c8af928d080206b417b914b00d60224012810723c60134954930300f21f0c34d929d01b6097c9c7815f24664d9e0f99274a607010c20081ad00d60224012810b1f6a3ec49819299274a4afe04480b10332123c95f42f7a5524d9c17b9258a6cf014c81f804b25424a7430586ad01d201e49ea88a5060b4e3494242f79f6a3ec4122823d23560c1417b91f50752478c1f98195033d4d5e029903f00964a7495087c30d3607c4919930584de4e3a981c053207e03ac07a914b24b209149dd52ff820e4bae8f192dd80a6058481f522f85fe04928afd2a1253a182c9178041250a4674a2c915f253948be029903f00a24a8494e860b245e452c4658eed096248cc430886526662294954938b01d249640f892310be606f4318836503ee49d2966c5f124514aa602992a3207d48be029903f245e4a8e0179284a45f48bc94251a98c161aac25191a8a49b21dc44f9492a45f022494e85f12542182c029903f245e518c9be522f80a2214c43b9379113e10742a29368a45b019ca1e522b82ce4672914d49526fa21062c484f1090621b442052278c2a4fb2347c51b260d1a3630a88b28b8b1a342e2868ea43f014c0b5903ea43b17fc9be520b8c2a00a4071920aa43317fca075213859e0d2a908c19323c5483e0c980672749483612f92dca41348248ce520b84de01e49cb81daa413014c0b3903ea40f05ac93a51f580a640fc0af815924ea0bfc8ce51f38b66069a8f8d48d00fd47b6360843d0c5d47ae219873ca353500c9ce51a7a6fa4ba431751638062089c9bb515780b20c6ca485113a352227a885c2a9272a18d2876c5630a6d29fea06938726d12056999889f0c5d1bce252937a848721743dd81bc80a7014c121928d14fe1bcc94e47b38a0e5252379d2310c1e11042f987b3102a49d43b48631113e21dc999936b233a041c37992848f67442c92c8027007a00ec942919d21d2141c11387b2902b17cc220860f221649640fd923300ba43b43ae92a3250a43dc2818507102a467287bc0390be61ecca4a885310ee1a6c44f81db052e18ba876c05d0882183c0308b25250a) (ReplayFast.packedGroup 6 0xe8c12c857d02f615ac0be81ad004a1274793847d12aa249404f88fa88eb11d41c983a304b24d9c0bd817d129608a41168e1d035a0094116856b0afa127471083a307364b9c1428e1312e20994329896892e338841d18393073615ac1428e1304ca4bdc4b84dd3a72e01e24a5c393074609649b384750ad615f424e92e7129525660bd817d12a62554012495792ae11ec23b8e2e92af38dc23e8f6492970e8c0bd839b02fa05e414294c5127200944ab89371296254a49cc17912b2255449c894b818e398423e8e12922b4b9c142447582f605f423a802507260e8c12c81ad1de2390c11389150afa15ac24e89530142238a23ac393074609649b38e430d0a3e5c78984011f02017430d8f6b0066374c1d1816f073610dc2f894cd10b62194a4a937d1a8a4e7420e858908ea13c42d387e310ea12dc05d8265050a246c052894aa99b017430d817d02f2204c9c881db281639ba9b3c57d02f615ac0be81af004a100424e94cf1c863dac7c08033299a3bc40fa8e031f2e03bc22880510c1e4d9aa66c2272999533e2b5857d093a1004a6482290bf22554a678e2f1c6600e471d86b50c1e10dca68c815111d533e1148917014208a447254c98802532411694cd92aa245ca65c0a111c953260bd8e2f1c6638742fb81f303ea38ac6eb8e3b005e114435a860f0c5e227c43b94950a0605940938e14a98f391c72185ed07260e8c12c8e2502f60e6c0be8e21050e099ca6282291c3a06b40128e2f080238cc02e843722b953160bd817d1296252401254c384523872a60c03f008a375c70a816503e638aaa5fc137031922362ce83c9111952f60528184a9771a4c993465b8cb6199c2f454b9897e160c052818521d2522aa5bc6010a1d52d62d88731029614daa59c839109552be3c1863f0afd52b60d881af050952a62c39162a94f050c0a48024a9270c24146548d84320a2aa45c5832545521633286590bd152062ec85cd0e3151f62c394788477108422e423584760e0411a54798776027c0c25477a4fa40cc21c9286a8471b14a11546d84520bc2a31c63b08e123462c788d1257d514e1d7829328a5516e2ef871a851b18140e84289851a0e641445453842208daa25c64325ed50fe278883ea87307841a654378b324bdaa19c7991ac550b637882eea83f13f4088541d878a4bdaa07c5650a6d500614b82110c9a029411b53fb8daa48841a4534987ba0ea23e0c2730f8212da903c79125ee1804903867c8dc31b842805303866601b49874825904a09ca97fc7cd106e0c92412c7fd10494bae95f92d5030d4b761088297046d4afe329858f0f114ad61c182eea547119c241529d8e0a1e4294cc1b5040d172e3db85caa51b19a432e85e8a3eb0f2c8fa52858e0648ca93ac56f093549660f38346a4670f2c918c5990f2147d62cc91f4a43f0704186521189ea14d2904c467096d47d633692f6a3c74c6c25b51b38c3a1cda8cec623084d458e08c8182919f233c177515f873209528adc55b09052d1e3298b4685c30f7c145423985c208e2887c3b50b12029408f818690f343a40c347c18f8221e27fecffd02d943a643687eea07f188ca55500b88e215fa468c8d110da120a7fec7df0fc93fd612982170cf13ebe0228fae9f6b1a0c30281d10e2a011436e85109f6707841424edb80de10a2448c7dd0ff521f643e889100ba016c7fa489190fa402c02c8ffc90fb01340278051236510ae2ff9162860b019c95a42f78c36076a124d16301de2002117c51b02ad014e12482f700a640fc1178049009a013c02891e324664a3431082810a5a10ac983422fa412224494682f70c3e0924035946b045e48c4029903f10fa43a4014830527aa3ecc92c921f03fa49d2182d29d250a17c4448928d060a0bdc30f824900d651ac4528eda90fb08bc9188045035a1004124806b01124bfc0124305a53a21f4117923111224a3417b861f049201aca358053207e07f492c83051f6a22927d9c0531f6640fa7dad3d5250a00bc7d9c0791f6603bc8744305a53a08bc91881f3246618440fe925911224a3417b861f049201aca3586bf06093b6e31886350c221a84919828126912246029903f2546014c81f929d088a183c117923111221f0c34d93791db610723eac0690fa9055e0c9806702ad3b6e28d822f24620924029903f1f6a443c8f18edb03e649d40b2942d23393b6e12492331dd60c5c0a8933f1db5443e029903f02be04e493a8eeb03e648ca7dac24900d2019c91991e302723baa448c24900a640fc03c889124b203bc07a90e92532010c7da801500ce478c8fa8159024a46727dac2490112010c7da8fb1287a03648f1921123ea467495f8faf82160492448c24900a640fc0fe81f124ea48cc0af816523c646740338890845f08bc124806725d53b6e908919c845f014c81f929d1f5e4a34222860f00a2092488790e92296456c919822f0ffe1a6c9bc8eeb083a146c09c8edb23c5456e029903f00a211148a5925904920bdc3ea828103ee49d40af91e30856231a8a5c02d01de200420d510f80a606d4124910f05ed3ebe0da824905ee014c0358faf21d2443e044910f040e0a0406d4fb3849201ac96e91e3286e09227d7d29d05ee187c124806b28d6014c81f802d036a3ebc14880ef0836083410388070faa4f541998079009a478a7d7c2f70492014c81f925904f6)) (q (ReplayFast.packedGroup 6 0x13c78d94431d093b4672480ef00f201440b0817b02fa06bc0f98ed11d2e011c7a14ed182f23b42724ce1528863922768d30302520c0c768510b82f60114093412da632375c6f8812d0c12182c30686111c0e383c6f48335262a1f540f9825f1bb6379c07282270d7e442a096c0330be205ec318936d113e377c43b9333292a4fa421585031c16379c181804502594c662f8817b26ce18c49b6889f10ee4ccc0b58dd71bbe00cc215949527d2379c28193191c154d9e9b393ed913e4cf29b3c6110c1e05ec0be8877266621440b58dd71bf237a46ef842b035e379c0228f43880200925e3c639273123164628393073605e41fd819e918b3ccc0bd817926ce053c0a6831706660cdc77e8f43118a50ec5dc875303ba3cfc027889f1bda21dc5e348c58af215cc29984011e861d4c308851b02f605f40bc943b004a06b476e85f303ba231402a94a31cb2502c0ec53679d624fb49b380cf82f615ac2bc8127019e0492a1dc44d1e4d4fb67588f23007a4d9e0ae8e889e473c8c7584f3f8c1a1d4c3184f2382c237b25e3c03d1e4e21447444bb98be23c9a4b4c7030f21255e0bd817d2875237e2eb868088eb1e4433f424982f2053a0dfc2491e4e09247128f3708ea06fc1188edd007e01146f681671d111e5664d8119163906fe2b5857d093a09247128f3708fa11d41c983a304b206fc01f80451bda3a243ca81651e451e563ca8e8906022ee45e347959d1215ac2bc8f3f0a2e25a20dfc56b0afa12741248e251e6e11f42fb8475004e0e4c1d182591dba06fc023820d11be0c0c3ca94611e7d237e23e85f70252140c209885d0f7606ea0dfcedd159e009c01e8e89023206fc403885b298e104a124c475004e09247b589571c0600fc01e93671de23a8446f8f96a76b287c56680a117d14dee9738e6e92af092423a8f6b004e390c4ab8ef10b6f01142db49579f2e10ac40393d501de11449e5807927da39bc0278fa712960a0478949259c0616de0b38ea0849311d41c983a304b215f42b585790b6e09249bd822d276a00f424e851129825314492895708b651baa62c22d08fa2fdc51094c701ca4b9c72654c18af215ac01e85110afa12749bd822d298a11f45fb94c72982525c74b54c782362b3aa62c925292e51be7b08f670bf21ad4307844128dd530e04180e5015153062be856b086a12745f453b588ea09249bd857d0ad637d423e849d276951be40a81baa76b11d41248393074609649bd822d25ce376c0728a2092af255c7b280f314414dee0138dd7007e00f471793671c3a385471d88df911e201c42d93d8849316dc23a802704924dec719861f1c761ad42f693b526ce387446f9333264e227c21886351c5e152c8d653b5808a059c70a537b849211d49738e13004e03a448d8e3a91bf4d9c9bb8e1c849316dc23a802707260e8c12c80ef0492237c48d8ee1a5ce39aa48dc0510d6a17b4222860f26f5237e48d8f6701de10e446f491b8d6a17b4222860f276a4f2a124c027049203bc116857d0ad6127448d8f60849303bc2be856b0c3e4c9c218849d04924b9c116891b1cc10926077804b11be3d9c1248265271e4e5c9e5424980963d9c78186b50bda4f2c12493d51dca22940f986350ed23d1a49cce6512723c1a5dcc119159d25a62848bf692b305f40bc89398502038246fc47d11bd22b6456885b26f924966fa803f1dc9246e23e8a208b6f0e8c1cd85b7122f4b9c14548fb86664f22309c17b02f205940ac8ee11d560ccc0a645b787260e8c12c84750b6e184c9b388fb1c3a17e4353802702f24ddc40193931296384c1349469054d23ee2b5857d08ea12741c983a304b216dc30986a726ce05f40bc88fb0376200c4559393116a245c06b8e60922f09a407282a891f705f40bc8ee508fa2ee413480d71ca5184e9b38ef50bf2391c0dd880710b6184a414c0e12671184e72380270afa15ac24e8f6d08fa2b3c9be84130c26381c01e811b1d45184e2288f9a8b6f11d41c983a304b215f42b5803f093a16dc7b68e471c0e11f411680ef144116de2b5857d093a11d41c983a304b21a9c022803f004e071c2db822d0c2637d474980ef11f63c0c1338615009e0aa441481da91f707cc0b28f468c2708b423e85f7116a2b3c5e388ad10b64df4209811f1bbe114474e45b7808a00fc7178dd71c2a17dc2db94c11c4116de1338615009e076c40688770b6d11d61c983a304b215f40bd856b02fa11d449281ad036a23ec012849d122e184c11694c9298e38ea309c4010ad615f424e83a30736390c7d38f6b1f02184c1438f1304ce25a4052891a8c27184c01981f51c063e5c077843900a201e4356946f2719245e1c983a304b224940be817b035a00942b5857d093a256448b94c507260e8c12c856b0afa05f40bd8925093a06b401288fb036a11d41cd94c9050e24e2492c47507260e8c12c817b073605f449294cd26ce530c14381af12ca0092a62d4cb1c85530e9b3817d02f2531449c8fa704d2035c7374939a98a05f40bc80e102f605f44b881af127200929b3d3672986390aa66c57d0ad612729b3c227045a3bc24b8c97104d2099478b49718afa15cc2b585791caa099c99c494b82fa05e4070492587260e8c12c857d0ad63cdc4928e2488eb0e4c1d182590afa15ac23a8f371c4a23ec492c49d1dba08c44ac847d1e4d23ee7128f370726) (q (ReplayFast.packedGroup 6 0x1ab4703861f2779104e11686b5055104b620a809d013615cc2bc812d1bd201b46f185350a3e104c52b8dfc8827026c0968de900da378c28f85730af2105429a8dd71bda0e8c1c981790826097c1348e070f9e0964701822d16ae031c60147cf8c425312209c12d1bd2104c0f1809a8827026c0368de30a3e15cc2bc84150a6a027451d412d882a02ec04d81d300e637b430d8dd701060274024940d24aa204c34d84b110ca22747039461083a185c28d8e0f0c3a37fc45c8e0b114e37c43b288d6813b0274096841301ca03a46eb4413825a026c2098dd71c26019c23ac1611c35107e0bd802b298e48bc70a4413825a027404d804901de376c035806900ce37e46f48de30c36147c20f88672946104a20fcde90c36518420e441382f2076c099c25f01b904b604e809b00c2019402f8133025a38cc0728e648267386c0728e4e825b05e40cf839b0726147c1fd809b02f2067c0318009026604b40ae8e84825b026c0048179033e15cc099809d00be01842bc80650a6a0e6c1d18063050a04b40ae8e4c826705ec1ba8124825b05ec0bc80e504ca2d940ae81351c2a30bc1b48124813b026c02483a30ae60e6c2bc81791c4a04b472c80e31bda018403180651d623bf41428f2b0a6a06ac30d851f013a2d940628b98813b0ffc04180c30182107c5708861026602743da412d80be019c79140cf82c23ac204dc7cf013604b40df807d0afa0e8c1c9839b0ad615e40bc819f034213a498083fb0402033c1bd837504a61444a70412d81360e4c1d1812d04a6070c03f412d813647a423a809b118a05ec2bc817d1296104c09688e313de2394012803d26163a4c08d8a248827225401988c50136252c23a8adf16c217fc239842b100e216c2a4841296c311347774adf82f615e40be92c1143e00f4096822726164ffc740494b912a11d423988c501ca252c98c8f43007217fc72e842a9297225446280e525ce39842268e6a912b11d404d87cf118a38bc70e889516c238bc01c85ff08e64df442e87bb26ee0a8c03f8e2f0af205e401e8e152616068428384e71a99225604d8e2f08ea05ec2bc817d112a2b7c96089f7007a3854985811b14f122560bc894b1c262d8444a8a3296c3113471d4adf87460e6c56f828b2646537a56fd49729bd11d63e781bf07260e8c04d94db007e094c23a9423118a05ec1cd8179033e0fec0fd836f050e05344a5897116c22b7aa70d2070cfd2d8604d94dd0ae615e4a7086230a6e50c256fc179185a2b7c5db8a3316c204d404f8e1a88eb06fc04d87cf118a0e8c1c9839b02f211d436294e3033e0fec0fd92e7050e25c462354e38b9a538699394dca9bf38bc71d84371c6511d60df860107260e8c04d94db007e094c2b58474a9bb537c22694dca9bf3d842208f66a9bb10d47be54db80fe026aa61c0a113693976979937c934f3d842518f6c825b04b471749a58afa15cc2b585791c66089c77449179cd6099478748299db2099472947cf8ae615ac0bc85bd034116fe2528e52892f29d44fb80a5143d04b61138ee481c306b401f80248137231409680e10b7e026a206c57d074615cc1cd856b0af205f40bc82871051045e9739338813715f40bd856b02fa38ec6ff8f8f1efa00a472e843f07fe014448b87cf044e3bbc0d6849708be3d9c58989a5134e026c01280451d3a045c3e28078822f21dc3da811708191f3e71d8dff1f1e3df472e891700a210fc01480790f8a1f3ca618ee0922f11e47b345bf918a04b40708dff0b7e3d9c0be817b080206bc01280271c763e3c48b8eef008a3a740f981651ea1245e2258916a9b31bd437354d782d63a32a35c079272e489a9c4c6f50f214cf60b38e84922f10ac97992188b7f038409688c51c7637fc7c78f0f1ece013c077802908f2112c03c87c50f8621dc34d937d0b7e22cc0ed933d1cd5038609688c5271238ec7cd8dff005203bc070891729ae3c3c0279227101a204c99993d500f210c49918e6b28d6255c0228f6708563bbaa6bc40102f605f40d78627004a01147b38eef0856201c9ea8ee128d751ac9e54917825a37fc0b38e9c81c304b49c483a307363df448b80e0a9ab05ec022922ea9a723ec76240e1825a37fc9c48f9b118a38ec0be8179088621fc0708e6aa99f388478b8f0710fe3952a65c029005e38ba536c39307360fea518ca312992287414b8a6ca9930a4c14d8a26946328645188a3ea6df0dd40944a31854228c2054d36f01511a7634e81daa98f00b40148e1ca9830114a49546f8d3622cc7355389837e04b446294c11c7618e4362946f01de00a49c4861d0d294e2636286391f462f0c9b38f7c978701449c48bc2a98b1b149de54c1825a37faa37c431292e50f46fc9461886a37d2a1ec44f08863d82a1dc431292e11642208df8825b04b422c844d1be9502e0528a18a6470e8c1cd817d02f2038499188bea7db1a6c45b53678c3e1a5299ec25f12954c669738e52a6073d8419f8ee49e874b9c7304ed18bbe1a0272ec0f501de38da19fc051067d21fe04180e5096221fa096c12d1bea23143b18e2f267a03bc014889f114a4ccc9ea841b00f23b940b5804f1e8e07cc781412d918a1d8c0964e4980a21072096c12d27aa229499e412d825a4c64724887727d9392601785f102fa2144a4a93e90a06392471593cb02c23974a1e8eb49c93392407780791da2) (ReplayFast.packedGroup 6 0x326004804900e201bc03580c902f2068c4b88a07146628dc2118a3b055a04dc72742ad883e129c3e193ed1e2d03267348ec11c6e3c2c20f80290106099406441a3802e038431c86030032187c2f4806b00de01c402486c1034639547278e130c2200a403c87c327aa1a6c45293df0c5e39e42f786db1ce9068e36080490012107c3e3939301c2180c0048179114e15cc2b58179055a0fa42de81a2883f01e49e5841e9233026c0358e591e663894797845727961f1443b8d451e4d23e61258491016923c63558d468b6f12449d34277872615ac33f867d0c021e420dfc61d0d31038607082771f2606fc701845b1f023e5c3078f6b0b6e3bc42ff843102f605e4478885310ee4de444f84191e7e4f0c7648fb10ed201847aa8337029923c607081bf1c063dac2db8ef10bfe00e4218817b292a1ecc2818ea1048700f409341bf81c201d42308f6b0b6e3bc42ff803901c210c40bc81671d4205840b58ec91eaa067c037824307f206fa2dbc8f1007e16dc70148f19f2e15ac2bc88f90a1e442c13b8f9301c223c470188f91f561d747b5845b1f02183c9b68ea091f323c470182011eaa23e40b48ea091f305ec184812491e306b40bd817d11e23e04200802500de300a478c0e10d3b01d40efc41508c1073612f81cc81c303847b541cd8d36076a08ac0292796020c064c0c90f85038607081df00e23e0447c80e103be01c47c080691cde04540e68f3700c6380c074802f009201e43e1937900da106476441df839a045407081df1c0600bc4788f371e26380c34e8f8091e3073479b8f1303be380c08a80e107460e6c0358e6f050a09940748a328d3b012430d81611d92019c73780e9048b374c45941df9e26073479b811501c20e8c2b9839b0af2017c03280611cde0a147c08ec90a6a099428f8c44839b05e408a80e1009215cc2bc81cd1c06017c031806500c239bc7898f811d9214d430d851f083229ec5c388670182528c0ef41cd839a05ac7aa41cd82f24f6a08ac1151c0611447cb411581c2019421a8f8081c33e5c7b5844d048a390c7cb8f6b01c24b9c73780830be200cc1fe856b0afa12741d183930d3a380c071849713ee23c412d8045039a3a84524811f022a525402593e28d3b03847b5856b0afa091424e8e4307460e4c2bc803d007e1444750825b0a0e2c5469f80a517d903869738f6b048a390c7cb83a302f60e4c0be8e6f123210dc2288f811c061004a4b802501c2096c34e4919848a390c0bd817d2582038c03f8e028d3b39bc0d78f1307460e6c7d3828f04de239c48c809f129109167cb8f6b048a3e04a4b8fa70d3a009c01d80411c063a8422893d90c163dac2f8924c8d3b3e5c1228f81292e3e9c30584011ed617c40bd817d12ae02bc2e48025117e088478981ad1cde3bc402a826f00721a72122cf971ed617c40be8b571bae38bc2398925015e08841228ef11e4700e472ed21d10ba1eec9bb4e2f82fa02c4492c03b008224926ebc4371ed52d5e7cb8f6b086e2d947b584731e6e3e5c5ab944d1c052d5e2f8802f16ae4df25b2c3a3072605f405880b5008609525abc02f00a221743e5807901d24dea47cc60f1f2d17260bd817d035e01c4012427b807602c213bc4bb0ad615f424a8f6b04f639bc2e48ef104ee390c47c93a7044200ec70180eb0896012c400c5ff007220049bb427b96ca09ea34ec69d26ed09ee97380691e262d5c79b81791bae09ec06e4dd79f02186c02e92e700be380c21f81791f4e128c90680dc96cb09dc72184bb16ae3cdc47c817d02f201ac15780d696af172413b8e4309760e8c1c9829104aa23e62be856b092a02d22e4c2771c86010c25d856b0afa12549d34277812e17247378b5711f209dc78948f99f2e23e470180f10052013c03c87c510ee35147b5427782fa05e403481bf04ee035a5abc8f908aa380a4f7c04f00f123e62e48b571cdd03860bd817d01c1172625d857d0ad6025c24d817b02fa039c2e48e0313de129c2528fa71f02100430f8065264e3dac23c807d11f200924f7c0e7097615f42b5809709363dac23c8a848b93039c25d857d0ad6025c24d83a3072617245b2809b04b201c44f78f80980705847644b658b9200a422a81f127963bc43e2887724323daa2e4c45527964e5c04180e700963c4c2e48ec900524f2c3e180c904ca3cdc5b293c51f2d2d96014831b1eaa3e5c0fe8ef10d7a09e22e4cf13009611549e587c316ca1a6ca4883170b912d963088f968b931f0c9bc817b02f244547c0806f029903260d587d30d36076c0eb80c90b9204ec003427988ae184413c49ef894a27ba5b0c5ed0c5d2d5e02f92e695c33cbc7ca92271e152b7e0b08ecc95173cbc2518f2a94af3ccc2228f2a9447239425384a51f0927fe42483ee93df27e451180a51509252e54589fe91cb15f42b9856b0af239a499c84a31cc91bce21e86f2918b05e40cf441382f20682154c26728ce489a096c09b025a376c04e8dd70552097c44a42a99bb601a46f68dff0416376c0348de9009201ac6fc861b03b6203c9c984131c062034999841b1bce180c00481790552229e110944903a10aa66ed80691bd201240358df90c36076c40793930d7e0aa244ac17901b904b604d812d1bf237b40388de904ca0e6c05d83a3050a375c04e804902f237fc3089391101e4e4c2098e03112a51a4a2848958d42))))) (q (q (q (ReplayFast.packedGroup 6 0x14430780a7026601e43e293d510ee4ccc452811505522ee431786a104ed0aa623984911e5e4dc4793411581c20884127888f1db9029e028813301c205f405380b10b6e02bc2398f2f0442093c79393711dba2174066c7bb111d029e3078dd1012e05bc0218bb91e4e3b7405380b50442223c3ff880726f2216c9ce841d26fa119c2d384c32599029e7938bb90c1e0384239849126fa3cbc42980a726f24e34266939c819301cc03a80e1019203347958f3b00a20aa4013811485533cec0be80b10b6e02bc5458f2f08be19bc47841158c1e374404b80e102de010c5dc8f271dba46a47978491016a088444787ff100e4de442d939d083a12b425492cc819b03842be85730ad615e407480f5019a045499c8f95019e16da08ac60f01c21ab408a81bf274e02d4013804304423b942f994d0822b183c028809702de05e4017947f0be2227c44e887726f24df49ce841d08e612b425493a7259a00249d28dcc819b03847c28f79092216dc05a802700863d841108ee728fe4cdc44740c980e605ec0bc80c9019a04541548f851ec251fc2f8889f114a21dc9ea949500f2140c024804d1d7a05341998f4b02ca501474b42a9812e05bc028860f271601e43e287c327aa21dc9bc88a5083a0aa46ea8f6d081b169c30785f123da4df423392288553038435684a328fe07340219302839b4e9c0dfc4911ec90456070817d0002009c017802b1eda1ab47b093031d26093ca4980b71ee212442f791a91ec9033606480cd02660452066c06925cd03261d1839b050e032402780cd1e563cec46588951cb104ce0178f26819f002497340cd8192013c1d1839b050e01cc04b816f019a37540678009004e010c03c8ef504da1032067c0e10b6e03347c2857d0ae615ac2bc81791f2a1cf406e9338819b184402780e102fa099c356922722ba0aa440788130b8217c411088b127aa1a2c03c8027016e12444d38f64819301cc03a80e102fa3bf47838f1700a21ab419f8ed90c06093c021820b03a202dc18084911e363c2c2f791a880e7026c04e8049019201cc0348067019a50f409980cf1c423c1c75680290c1e1a6403c40cf813601cc03480cd019250f409994cb0136019c024809d00f21f0c34d938f037e099c06741bf8136019c56f41338136012404e8f331c763c3c7cd802928d50336064943d00e6033407086390136019c03480c9009202740e681331c663c1c75e802900f21f0c34d938f27be097c0df8f8c8267027404d8049019201cc034806701c218e406681cd08ea05e401480790f861a6c9bc87c71d5a04cc9c741cd9efa38ec7878ec50052186c44c80791f461f0c0e681be819b038431c809b00e6019c03480c90092027435086c5084610ac0668443013a2a0c064807508c510ae04d807300d2005c00c807501c217a430182068847038436286a10c3a108c7be8e331e0e3af47bc8f8d0052115c6e993de8847108c014842b08863c3c76288991f4510ae22280790f864f549bc88a50c6a10ac7568ec124363b52215c6090831108e71d8e1b1c42392c2228898883f1a6c9bc8ccd1dd503367be8e331e0e3af47bc802908ae01e43e193d50d3622949ef86351f1a1d6436d8f8880e7032421180731efa39947958e3301c221fc9e587c30d364e4478393d5114a026c024841f0c7218842158f2b1ef21b04066441f9c6639947c2887f2416107ca67487f88a23d8220fc6ad27964f5445280cd8c6a07cc3b48f4a80e7032404d80490012027406684450c1e01cc036841f005201e49c587c326f221fc20c8e4e90ff026c03680e1094a12c43e38ec11d9a18e4310842a8f8f183c20c441f8c1e11147098e1b083e1a663e193790831107e70d841f02be38aa039c60f088a026c02480e107460e6c1428073005238947098e21116e232c39e88131c8e38dc43286390d8a10740df851d1c9501ce03a809b00e6183c2228049013a05e403c87c30d364de420e851b0d321f1c72a4699888a183c04d8049013a01e43e19379083a146c34d839b07460a1403a807302f21a6477e87c7a44a3baa34cc60f088a4e2c25280e12722533c78586c501bd1a362f8937c819b026c024809d1e6638ec7358029088601e43e1869b019a3b140368f0f0c3622ca066c0e11e6639ac71d809b088621fc7cd8639013a032403a813100e6188406685bf84be1a7a066c0e1088621fc7cd86210c72012401480790f861f4c04180cd094a3e3c215c6c503c61a62211c0c90136012404e83a30736531ca1e80790f8a4ccc215842303c60a12215cf7d1e5626944478ee68847026c03a820703d6027402494c7019250f403c87c326f210ac307938b0b7e108c19f811522961ab472345bf80ea038431c86990d421b1419f85bf05f510ae04d809d0092531c064943d00f21f149998f331dde38ec2158f668847394c7768ef4822b295c7958e591e663cec30584b12715032604d807500e2081c1cd809b00d60e8c038828500de0124004809d00ea038410580c90346045479d8f271dfa39647998e2508a2482a08ac115084639c47358e55293a3982211c41f0f864f5434d88a5055a22dc3468f9a855b3c3c78b947f1e05068e31c861f0d8a1a62064c075013601c4105839b00d60e8c142806f013a2464064811588b23b14a6a81591d390326035806f00e201240648e3b1d8a39ac78789170229) (ReplayFast.packedGroup 6 0x396208aca2311ca04547bc8f9504f3017446542779bea17c407084910b6e02d402182211bce068c999889f2855045e13b80e102fa02bc127811684ef15f42b9856b0af23c5c7b68f951f0a47ac99c411792e20e8c1cd8287022e06fc13681a30ffe1a6c9138ae101da3952136cf6501da39820dfc09501da394a0d1c0390bfe4dda0acc17d015e04ce33780b0822f05e406e8a37144623942588f78822b3c2c72a84a71e2d03361d1839b26e503260be842a816f01a49d240a781c205f405880af08e608841278edd0bfe3972039c11d023627ca026c04d08b201342278f66809b029c7998f67005e013478780b71efa01cc00481330c36013c03c80cf28de1f0a039c0a7009a3c3c02780731e663d9c017807501c2032406680791dde1f14301824f03a221dc10582ff06023a742fd8f9e816f029c0268f0f009e01cc7998f67005e03840be8115001201ac06480cd1cd601e477787c50f86093c43b869b016e50342399444822b1004053807302f605f408a8eef035a010c012411580e601340538f0f1e66013c7b3802f026601e43e2933310ee17fc0669495037a010408e8e9c809b029c0398f3302f2045420085c900e2010474e813302ca045c7a8804d29a504ce0748ee0822f029c0398f331ece045420085c900863bbc2ff802f00f220043e2822110ee4df423980b4822b03840be8f7d022a3bbc1278043015d04560288f6702f2033400480411d3a045407493a51cd504562ff8051005e01e43e288770f6503367b385ff005e03840be80c900f220043e2822110ee4aa405b40c981ea16dc7c740a780e601d407080a70802032406680a700e6038408a81170266068c20085c90082059c749413380e6029c08a84010266172402080431e4e3db43568158826701cc0668115022e3c0c973804f1e4e398407480791e4e25c4099411781c206fc00493a6822b0334053807301c2045c08a8009009201ac2db8f2f04ee3c2a08ac117019a029c0708115034705bc785804f034609b497382779cd203a46e988b684db03840b7c3a3073605ba0d1c0e107460e6c797816f922a068a08ac1170be203340398075022a3cbc0b78043040d05be2db80e0822b4b9c4b88115009604cc074807882671f0c9ea869b114a4e3c15641159caa0454027915c822f029c20080730b92010c08b813300e201d41d1839b02f24b9c145852d06460832099c4010b920104038895902ce3a240748e4c822f01cc05384010b92010c02080710be20334070826d02ce3a247408e9b28fe1244751863912b21b14726804b1002088413b41158afa15cc2b58579022d03360538073019a04540048041008604cc0b782790d820aa44ac81590be209b4a3f938d0c6a3bd4751860d0e8605947dc8f59066a4eb412f885110ae21749c987bb05564cbc0de426d801205e444f88a510ee4ccc9ea949500f201341368e7d11f6535a136c26d0c2505660bc8ee51d2617cc7b6860b0c5e227c999936b02b23d1c47d8eb885531b04004816f0086010420080e105f63b947498e610be6012c03c87c527aa4ccc45281bd0c5e0ba4306860b1ee23dd41548f6c85f71b04004816f0086010417d817910ba21dc3e5889f00f24e34025804d0c1a393c73c834527910bee2f886c1292a0bec44f939485f717c4a4a933305f622949ea80790096394c1368e4c85f74ccc2f894950a0603849c686350c1a1d0c17d8e811d5206f416e86ef1d4a180439f42fba71a1834a3f93330be2525420080e10bf609b477a8efb1dee0aa631c86db0c024e6213cc073019a0454004816f0086010476e8f2717723a240e68e59009601e43e2887726665254136c11d037907360bc93a482df05e407a80eb274a3962099c115001204cc07a80eb264104ce0398115008203340998079009e4cf2099c073022a010c020800f019a029c04b93d5114a04cc0e6804f02dd07369ea88a50f8a21dc20080e11dfa3c0c1568e850d8218e430f85fb271a3c6c30686011e3e1b6c2f4416f8be61f1499981bd111e0ed49ea88a50f861a6c0b7911904f24e3c6e886ab042209b43f041339dca3b7476c85f10d8218443174115819a029c200807301c205ec0be85c9026611cc08a81cd05f601e43e287c310ee1a6c15493711dca3c0c0d688b7004a01ac73042fb82f605f4024804f004a06b476c41cd814e10042e4807525310456070817d01ea02bc08a92f3055104ce9d38072819b029c200807300ea0384064c027005e00b401585c91dca3a4c301824f03a20bfc10540a780e603840be80c90c72029c0668027005e04cc07a86c108e904ce0e680e0819b01d4070817d084604cc05885b7015e1034110824f10ba033417d440d88e61a340df4133884603d409987c500f2012420641338d8203d404b80e10afa15cc2b5857902fa21dc99984a326e211cc05b8221049e223c0998ee8894703840be8475a60610ae12780ae884703840048041008610ac05a8473084621dc3468f61037e3b9407a86c1067d10ae02180410012025c2be85730ad615e4110842310ee4ccc4478ee91dca04cc0749318884710340bd81790f8a218403c80e90846183c20e851b25ce053c72681591c9d108e9738e64881b05f40bc8051009e012c49c41338be20ff40b780510c1e01e49c587c327aa4de4452841d081a1dec3be8dcf03521ec2053c0e11e56)) (q (ReplayFast.packedGroup 6 0x18743a04dd1927236326e7c4cd1b9d362e2618d8a9b9f2564061881c9b9b08dc321864d0f2635e26ded417065136e696193589ad31e946dd4d5581424a9a6a3cdbd0f4a36e2694c4f5295d340626680fa999b19ac3c94c8f87620ca223ac0bb08e931161ea8958988315942ba849c980711f492e4bcf872e0c2a18fc1730fea207c18f883c909f213c07e481da5921fea3dfc7bf10392f0e5de88fb15c52d5e5ab8bd694af1114934464f858a20f22e5c3db0321128606a8a56859734a43cb8d2a810f03141eb8211052a0ef43bc81710b26027c8f788fb0fd21fbc40f883d0fba206c138827305960b3407b8237046618540ea86890942193c01680870b95246606083db12312ee604f88fb170f514c5b0c81b0fdd2d5e47d8afe96672b8c1948c4a95c316ac9b144958b3612524a1c58f0ca6250a56fc63904a92a2e020812694ff0e7c1c883a3146d29ee26680fc94af034c01242d385a61b9a51dc2d1004920963e483db10490c7e138831f0315213e3df884e946f4b448a983a89447010c9dd4a078382081a4d3cb33065235a24d2d2af07dd25c600d815292d7119422e8065260d256606185ab0321255e3cd879f1b6d250e051893989864a8a472c65311c9249605180fa923316a40c849178182245609a818a920b211c1f748fd8f3636fa09fc13f0b52063a47dc59328f123c62f488e903da0d22474c72b0e5e17a2472c0a3046d232e25d807501fd22e615b86d2908b211440e48b7912a229a459c1c10419073e1e382b3039e22c61098254914f0adc36748958d221a4c2f448938c2229fa191c437064509b622c826c822b10f408a46f381da1bca443c61116c121fe1dd94b890cf110c5e145c985661722096c5ef0259218614c94c890bb12fca45485b8b5252fa42bc3b722c520a61e3921e901f019ca3247b3809e4c123d7c039235900de01b87b28ef70154a06417582ea1eba082c17502091b663bd86d882ef1dec443408782ee021a405c3bb0f8d128e1e484a2893f0efc24f48078072487217bc05d05ed200622794128bf700dc2fd47e1877a4afa291c05b0a451f3e1e294368f9701c491047c78b2252f23ddc5910fd652f23d8c1e700be081a3bec58b02360efc0c1473f83c249b239ec72b0e5e196a355c59709ce16f234cc3af053e0fba345c58d28f10ca62c883288c2717242f4878105a64ae22e4c1e50d264b7a2e0c191112203f22dbc5a9026e063a2b0c2a323dd12b61f18fb2894b119c2c4856089471c143c7449f8b26061223ac4bb01f510ae26b80fa8847164405080fb0fb21f6c3fa886b22b60642206c06927590cae33b8792865302840c243238c1e00bc2f883232786152c2a293fd29290c8e017889f113a21dc9bc94950a7e3922156c32b07060ca2154c77b0efa1ec213bc04f271d09b62f894130eba2a6a0e6c061267d06fe2a8854f0a8a35520b7c63926cd05663009418825b18343a38630822b01748d440cda8ba076a064c75d0c61029e18d81dc809b029c02680cd1bfa03246ed8ded1bfe1b0422981151bf2129402b860f273a202c6fa4115809a029c0668dfd1bfe114c6f680c91bb6100408a85c91bd2127c6fa41159bfa37fc2298ded001237d4232849f262e37a2066c0c9009a029c09680e107460e6c24880cd022a0a141458dff02b237e420085c9004e01040218df52876377c6f380b50a0e08848d64159809a029c6ff8ded025a11043078276822b045402680a70192376c6f6812d1bfe056470382690d5a182c0b78df9080217240208df51bbe1134a2c416f882a110425884611881056608a87cf01c10456066804d014e03246ed8ded01c237a41328055022a37e417b881310ca37fc22088cb0c2e381c70786c5290504566f48ded02de37d47038dff0be211348ae40cd814e013409680e1001216da064c04d014e04b407080c9001216dc02680a7019201ac6fc80671bc601a46f4861b0ae615e429a80491bda37f421d8c8f222e2264703886710ca383ca5188a50c3a3bac44983171be22f3c70588b91bfd032602680a7039a04b2053c2ad01c205ec0be8323013616dc05381af004a100408a40a78646026c0bc93a50646026c15680e10192033421893a7014e05f4057822108e616dc1d1817b07360a140df81591052239c474802482b3033421880e1055a0c8c04d85b701924e9c239817d015e088405381bf02b205ec154811708023d9c7b280250d8224120dfc26d022e06fa191c07b019b15cc2bc80cd0136027403280610a6a0c8c7958eb129ba3402191c0cd013602741cd80630746017c142832300ca15cc2bc80610a6a05e4a6e91a11d5a0994727432380ca15cc2bc80610a6a28cc2a18a3a819b0ab407085730af216dc06480cd12ae0194031805f00c214d400194dd055305f40578221274e11cc07080c9014e045c15440cd855a033403f4115a74e03840be80af0cc6088423980c902b2537405381151dde3d9c08bc5ff1e45033615693a701c205f40578663044203240ac85b700920194031805f29ba033408b80a685f7187434f42ad801200ec04d42a99ec23d94781873d1cc104560be80b108e602bc110817b12ae045401282a90be23c8c04a86c1120e4b9c0df42a99eca1b0448392e704d904569738114814f3b747938039014d04560d7839b02f252b4066811512d623f44a189710182) (q (ReplayFast.packedGroup 6 0x31b404f8085052a32e41e28211077636ec08c817f0fde206c6e6423385be08ca569c8470d3123f61ec88350fea0c940c581d301760a12465c0c310b5021e0d08087034d1fc61e88698810f021c6e0422385d6088c41e45199f5e143a043c08715a61fc428c8b42918700fc14647f187c21fc228ccc1915a6146416083bd013e23ec3f787dd103631b414a82110466232c11b4519983223ec3f7881b013e31b414a82111d8909760f0825d0a3250e23f8c2b507f60e3c1c8873f0a33064c2564087983223f4042808711fa2b4c3f883bd18622bfc5ab82950422027c3f7881b118608dc1198ced0c8606d416085190d9d1fc616388fd18da3ac41088b43077a1de40b887f111f523f660c88fd1e2f021465c48fd968623f41ab8cf099df515483348cb8c8606d436988cb041923f66778ad311f90e2e111838a91fb0ad447d87ed10661fbc40d809f010a046447e8f071e2e0ef4a368e429e2f0e1c1de8787047123f647d87ed10660ef408c88fd05dd33be0428cb91e2e30561ab836519dd2b4e1a9837b06de3c5c0428ad317ae2f2c60a83b71dfa046416386ed1de13c5e0428cb916860ef447d87ed10663c4e6788dbf058e1bb408c82ee9e1f105c7e64e2182323882785c11902fd09c61ed82709e0f429c8d591689df73bec4134f03823e50b277ec59310ad3beea5983ee9def1c1c3ba4cb7876e163408f8182994300f4092413f87b204fa579c5cd0e2925f63f6883305d525ee15c931c810f32dc4bd897d15e631e46138bcb010e328277ac2c70b26046442b8ef1a5de0bba469c8d32556215a777c7070bd1390e2c983bf1c86127a774c45b0a693b9e00e800f01613b963108694837b17cc0de4ee1875e08da042c1a706ea021276ed3a500d6017c22f4d8b8ec642f2478c009024d021604283df11e20f2497a4d6589da42b46b28d8b1aed3b561ef92f49b3b007c00880ae8247048c9854d4b9b3a352c2a58d5a9d7b4f249ba48f191e23af404282b726b53af647882b5010923c675e80f106f223c275ec37511e13a8e143828904324ac274dc4f5261502de14580b7050d38de02f93a48cf7180c33d4c6783ca0a22478cc67034d1be616787090df223c26fcc783282909f613e926c9bd313d46f3c59b0a1d34be06184cd103a314a696c5d70cf5051e0a381410049319e04283c12639314e1ec89588e8f1d1c862875f21c91d1e3a587472179312e07690dc92af0f2494e42cb92ae0b2c69644818b364cea078c4811b8103ae71b80f101c603ac8564bbd82364182571c09f276d269e05d8de8810b51c4042481f89fa15fa138c7f5103e062c138813103a60d1a4b7c3e51bcd25b6253904a924b0c2c302830e91fb1ba43ba47d387ca0d22327c06f02a5120647e8d2e88130f946fc423584223ab209dc4c312490416102820d00c64c52068d12704624432042cb431d36021432783c915c622343c787910c86167c4d38c18810b3a6c5de8c5318ce0a8c04f83bb12de25b432783c915c60b74446878f0f22316c32185810b3e1a2c62587e90fde135c3ee881b10da158424180ff090208dc11a89390aba0214025802d08120e1c0da8311061a044c1678c31037a1ffc3e9800701a204ec0824c538c9e0f24571888d0f1e33343218c531d46269e1dd809f052a08444d38e4f96c208da629cae30c9e0f243c885810f1e190c666888d1d362ef4625809f134e1fbc436893918a5193e3278b42982f180c9714c138296393a5e1c35b07dd193e32781a69683019c0a6464f98da0f045718e9b1d7a304c32782cf061a0c3c0da81131daa305c5a083bb17853b5660983bf256e1fbc40d8c19013e0844119464f98da3af41e08ae31d463704108809f07763a6c60981710ef223ec3f487ef103608cc46181b519da0c341eb864e978708445e1817e9d9b16c40cd4ea587c23a926b4cd691a5d2b8e0d38ae30e1e1c146df854b1b3d3b2626d80fe95c72d0c6e08ae31d7a3a8c04f82111d36304c47d87ef10363b164618dba9d7b0b0475e4ec18b62052c0cd4ebd83420f849894eb98c461ce2571c1a107c20f043748e9b1d4a2b8a758c3d719e13ab634388249d53130c8f74ea585820fea4d3c3bb0d16269a751ce9b183131ae312873898270a7414a8c1297872d841194ae398d62b8c5de8c671786164c1df864b1c871fcc7214e25813e3892750c6010d992d0660b809f168135a66b48dbe9d3b130c06280fa9d3739d40d3476f8c4a1dba74bc213055e0952749cbfd01fd3a062c68e809d1316341d88e818236060a73cc05f00c60a1273ac3c71cdf0aec1ba8e599cb20fea735d15f07f539a61ef82b107f5108e26b84229ccb02840c04e61877e0ca272ec3bf256d39661f081a085a713ec39486f905a529ee0618a7a9cab10dc8174e5386ea0fea727c2cf068d392e26b84829c8723543c441338266094a078cfd9209203c48914e379fb23f1c07390129c6701840a64e2f8fbe127a712c49f17fa03da710c3bf1ffa4ada709c8350fd1383e03081529c1700ec1294e07841a081403193ac8a33083410280630a31380e01e83109bfb07a41a44df9828e49626f6c3e72571073e33481ce9bd304c40cd4de78e62052c1a54de3826a0c9a6cec5510a9236726efc4c701f9375e0898dd69a8f030c2d585c092af255c6a34ddb879233326ebc09702fd37563f5817e9ba7) (ReplayFast.packedGroup 6 0xb64752522587460134321839304b12c9602e8b24a40f166490350f78c2243da3ddc3bb0f75488603793fa9b6f05ec6db4c3387a60f44619521f8776061290ec3cf0751486e1c6834aa4330f542db520d80da4ee22e5c0c10b95482e6128e6115b547b607580e901ca03b47e751eb81ea03cc7df51ad80de10b28d4c013001202ba8d0c6270bd1458e2a68bf2a2bf0874320515d872e0e34186410b8216049a8a5c1ad2295454e2c391eea29706c412a51458c061a0256ec64300992b2e56e8acb05322b1a56ec29f052a2b72897c60127d61a0288ccb111a2a028453951178a8e2cea768c5d11da12aee0d681af041125260508aba91c72524473829311c5252614f82991291237e2e688dea22b52dc3404c03980649aa56cc3b1075e0ecc56c4ac18146027c560510b8a9e151c2a68d4ea1bb028456550c5852a30e251dd2d114760ea2389c5d90b9a1c4a7fed00f02ce45a252ac35f14a925c6009897091a3194c1de88d09fb332dca0b813e9ddf1bdc77745e58bca174c38c4c698b3a31a2571c0a50c9a2b8a086c179021a066a7dcc6ef18310cb61d4832d0509378e1ec8de29f67181438a4fb18ece1d8c8974fab86de0dd416d4fa78bd200440e84fa38c0a1c6a7cfc60303a1043608683a89f37035c5a04f978d521a948a2433d92fa3e22086c33d02193e5635990bc9aef0f446bb4c5b8016316a7c9c00b0012036206bc01b002a035a211c3db0182108a7c7c6730e021e3a7c6c76323fd04360868f898dc60b6a7c2c6b30f0e494a7c0c59d25ed3df6300871a9ef318e456948fd826a23f27bac0a11d260ca27b8c06d26213db606085c09ed716c49f24f658e62053a7b0c3c518db0f746364f59858e30627aac3c512d13d461d682ee913706ac44d81d89e97506c36d8af2919f233c7914f378e523cda7a3c8090a713d0e27d857e9e771ca427d85329e6f1cb432d426184c20c92799c62327053cbe39787729e5700fc9ba4f2789a203fa6f1c7f91072378a678c3d919e10ed610883b50f99378e16383571bc53c8e1dc87889e3f17649f94f1ba98208223dfc7bf046d3c5e1ab82ee9e271cc43b84f0383e6094a2fec1c30bf936f66de89589df70f2c9c44ec587960ea26e8c1c504ad35de1aa8efa98330edc60c8cb6982b0244238497d8036005406d432786ae0c9a372d2ef10ad19de1db811912fa215a2fec0ad04a5021e04381a68abf0edc65b92ef1e05021e04381a0885f1b9427e82da810f17f404382af07860f7c2af8dcd0efe021465c8b43076e084c0bc8d77075230541628119085e35e42c880a106521fbc3f6886d10660bac0da8e970c863742217c3b70cee10bc12c86e9012e3b122afc08519720f0c5a18d7719e20d5c754855e9de30b5c1a44eb1855e07841f192de9d4b13fc3734e278ee636fea0387749b6f1e0416c83a89b3f006c00680b09b37006c0584d8d8386081a6bbc3c3055e3272676c3c31d5110ae14e842a8bfb17f40d0432b87960caa2fec5fd034d32ce0d681af040932a6398877298db0dc41fd49698b3a25a22fecf170bfa2d0a46dc467098612da2fec08707860aec46d83e10bfa373460a8221076e32a46368cf11b7e36346bc82c70232031419485910142119c26187ef0fda1f74436883301f211fc17782eb00ee1bbc3d74ca9810e0f0c1954c19823e3bc2569c1c3015a095a285c50b025117f604285fd1971236e04388c385761f1e1e18c9c8bfb2d0c04382bb078632741f083fb06f60d4c2afc119076e370478992ef256d021e0438c18890b0f1464e43898fea2b4a16fc01d001e02ba111c59f195106de10288c30415021e0d38b43010e0b7c04287c7196632e41e2897b06a6027c1dd8f0b0fda20cc75481b71b7e04641c183bb05de1ba437787910b3a367a0dbc3bb013e0f146668f0b0fda20cc3f7886d12f60d4c35083e90f0a3aa4111855f071215646bc8dbf0f56046446d8ced05de0bac43b8485090617f437781b709a25252111c2b9078a32741dd809f199a3c2c3f688330fde21b43f4897b06a6046404f83bb02e233b46bb82c7044535de66b8cdb1acb164449c4ced8c8608a43c786e905e132ce04383c50f8e333405a82df010a32e41e282b9013e0eec0428f0b19660e147584cb3878a25ec1a982b9013e0eec04287ed106632cc1c3811905de418437481290b3a1e42659c7ef10361fa471383bb02e23a94119883c8f8f0eec16f83df010e0f140428f1b1aca0a441518c9d07f632cc6bb8ced1d520d4c3e382c71b6e1fb408c883305de1ba437787910b3a366a6b2c08705be3c6c05a809f056a359278dc3df078a027c1dd80850b3e1e443748cb9056a32741fd8cf106a60b1c08c8ec59de205fa760c3c51d530f7c15a8dcd86f60fea6ddc3c50f2132a633887010f192a462cf87930f22197c3388a9085bf0b7c0d04c9d87ba0dbc1fd4c698e061e3262dc00901b50b7e16f81a6984f02ec5abc3e51d812cce0628ea895c74b745b087c685bf30645a18087078a0b7c66680b5010a0eec5ab83531b762b8c6138b3306f60dbc3f6811918d230c441982c705de1ba437787910b3a316a571c3bb15c60f14042829504223a947628c9d02361f1c6548dcd0fdd3b1604283c515c60a541088eb182323a961dd817f20c21fbc0948dcd90361674a2582369b770fe45abc087078a3a9416fcb43010e)))) (q (q (ReplayFast.packedGroup 6 0x3f4c2f6818709d21a840d18fcd11ee4f9c7df81b91f89068e01584e7016a1b1401b8fd30bda061c350860f03463efc0dc80571f8a08ac3b1862b113a4de420e84190c2e146c7e18fd5068a0542115c037005614620d1c02b09ce02d436280371fa617b4350822b04da3f1414081a284db0174066422b805600dc12f81a38a32037201bc4e7016a00ac0c386c509d21a84a4f81a304e608ac01b90d5214a433430785f10c5e0a4c44e40378bda02d4115805f04da1844317889f113a21dc14990c7006e33ba149c05f154e002c03f426d89764284149860f04d90aa6114937684e7068c274949f09ce02d401581870d8a08ac27380b509d212ec35082730be60a4c30881b90c5e415444f8229266600d2149c5f3214a4284114860f102a00d2139c6a104e6429482a81b90be24332139c6a10bda09cc850904f037301540dc42738bda13a4350860f04e6411401f862f113a4de49ba8419208509ce30785ed09d21a8402b81b904db422401f940326ea106483b41b984ca03320d1c4e9293e139c05a802b030e1b14350806303ea08ac136860f0346411484b80570bda1d8c315908f113e227443b9379083a146c20c8617006e41d484c88c120b9068e30783ff016a12ec0d485f30c5e227c44e887726664de415480350452390482a8057273e107425584af219a00e4a4a8841100d00d65f48acd17d606e49bb81a308ce16441db803510f211fa136c1f521aa413c8488763045218d450f8beb114203140fd939321720fb4153422b8882113486341878d9213a47e3949f2156061c21b90a8830f1b24274949f21561a8436290b10bda061c84d80632092015c11586210c1e1a843b1862b113a4de420e86170a3642d40fd83451b7e1cea031c063050247c2115c60f0455061e0c3949f2156184413687630c5622749bc841920f24dd40068b2484db0184115d0790ec64fc420c4187a93e1104855402b89ce02d436286c909d21a84136802b215e426c85884590d0a061c855949700de058483c41878c22013c443889d0d36524445293d526f2227c2f680cd035612ec1ff88bb116a061c03c802f2151061e2d383d7115217b406284f1042209cc3e088230aba119c2348655112e1e1c16687230db100ae13684e70d8a13a425d833f088608ac05a8293143e29dc53a89f708ce0eec191859108fe4334438891b0fe600ac0c3429386460b2414c829285930c8c1648be9159a2fac5ee84670b2211fc3e7887117e21fcc73042c9852a0a4e84f82f70d3622743b188d6845713a427386c5016a0cfc221826d00ea1b2486f90a30b7608ac14982c9052a0bdc406881310ee219486588b50bee14fca1042c9a1be2f7410582070f9e0dd41bd8bf11f6a1e1c8714293853e2fca115c0b52146186c86f83ff00ea287c53a89f7045208ac32386530ca2202c1058a810fd21fb41a992f70f9e1e3441a883321960f2453286e9005e2924149816110ce209c17682c911350cfe27380b5067e116422790ca867f09b403a84e7016a1b1436484e909761a8419f88f311ea287c53b8a7513ee119c3f186531502166497b87cf0f1a0e341c883c914ca29241498a33040e1a44349828529824d7447b9067023e29e23f1c591090621c43f9880a867f03a419f90d511ee415219fc0e9067e23dca4b806f02c2410a19fc0e92142434c827804f0bda033412f8295053203740ce8bdc84db139c05a86c50d9213a49f392dd04da42ac86a876308b20cfc0b590b8867f1f8c074904f0faa0dcc0f9833f17dd1f8e50f81f304524242136c4e909ce1b2436280b50d424b74307844504da42c42f6862f113a4de43f18e490a36014430b841902ce42d483c9061066a01b499f47e382d6429a136c4e909ce1b2436280b50d424b74222860f00a20ffc25d868504da03a43f185ed0c5e22749bc939f1c9213c414f829510ea0c8c826487589d20a0406e819d18691f8e19190cc89e3169c317889d129e2fa456682a908ce164446d817110ea1f7c43587e31cca11fc27893ce867f0a7c1148295208a1f54140836f186909b622286a1067e287c53b8a7508ce09b40f99097123600bc847426d888a29d41368a6525c6246c01783ed216d4b8e1f690be84db111430786a10f9e2a0432988d104da433296ed3e721be434c22192dd03e605ac85e52dda15e01d410690950452287c07490530faa0a041b78bb705322f7228cc4e7016a1b1436484e90b5e3f4c2dd8518a59b1844316889d0d361dec17b8fbf11ee3f3228ccfd10ec64b341058fc5040e18447e5936d1f820bfc09494c10a314b363b18dd902f24f9c3108fcd0c1e11049fb889d26f210647e181931f7e015c20e86170a363f540f783450d221d044b8847127014b261bb897aa5874b0c558865315114b0e326864b15194b062f8843727854afe3088630819b18440664235818e08d294ec3c90b324a7295cc5bb0afd00a6014947a916b186c9cd48ad88fa00cc45688b4a56f0e341c786d50f960d1a6b5cc090ca635aa958c5ad24214abe2ca94570a1d45761e0915d07f523c600a88f09cd70f0c73552a987320fea94cc3c50f1d49662ca92b2a4ab52dc33c878328e9494e72e9417031d16de42b94170b6d49363358c68a45f0f1466651e3818e478a756c0c71d5939962c88e648647014419146f380ae1bca7c7c3cb1f1d48a61db94a89d4b) (q (ReplayFast.packedGroup 6 0x7d40ff82010206061c031889f10ee00dc30486110352068a01bc1f503fe080408181870d361e040ea80372722076ca48825f062e08ac14982cd8c460b26298874085274de434d922729220c5c0ed825f272215ec3c085710ad215dc14987410c3a232499c42938a3610744648e6684570c5c100822b04db232472f422b82061a6c9d088c91cf500de0ea81f503fe0804081818726f209b4784841d0a3600dc1498783074a0e7430e822b0d3d00de01b93471cad0a4e0fa8f0902064de430b8f2084db07d41008f0103fe040c0c38063113e21dc01f839d074209b41a481a9052605a4743429380c20734210807e835307d4200803f0f061e042b48577035a17a4782860503923c742fd81a91d0d09b620087830af60e9c2b88569035a1b54799845b0c0618147828f0d1e2a04f478e41d583ea07fc1008103030e018c44f88770d361e0c2bd8781074e15c42b481ad0002075413684010c4614c479987410c0a0c5c1498f0527d23c72149d39103b2097c4638e6327d239da136c00103ea07fc1008103030e018c44f887704da01747b185f1292a140c42893e91d324cb47c5426d83ea08040ea800103fe040c0c38063113e21dc1d2839d04da0a1c782868d0c3a3c1478480571cae01843c18781035a064c9d280d90d2a388c00f889508fa180c78a426d9e12015c9988e5683ab07d40ff82010206061c34d81d504da0a4c78480571cad0a4e9c8805d1ccd09b61d0839d04d907560ea828187420e740fa820104db0d2440441d584da07d40ff82010206061c03188a127261a6c01f83a5073a0a140ea8281272239ec18e8e5e85033c0472b82811e1a116c9ba42818d8203b41ad82aa83ab0754149426d87420e740fa8201069200040ff8103030e1a6c3c183a504da0a1414082932722099c1398e7285271e0c72b826904e63c62140c1d9185a395c22d8f0d01da28ba136c40107420e740fa8201069207fc081818700c6227c43b869b0f060e943c081ad04da076446482870c3e23dc2f4845b1e0a180c78688631e2909ce30f869e84db097c1d0839d03ea08041a488c8830f1a6c77f8f250c2204247598187113e21dc1368f4527423c947a287551e52000401f936d000a4fa474585031e820c249d9426d8d363c940c3889f10ee042475993790f0615ec1d385710ad206b41368f2d08021b54799845b0c0618147948f311e7204f47a0426d9e4a042475982f71dd622d412f83170a364fd479e8279268e396a081c20103fe07d444e81031e6a3bfc7928187a7f23ca2081c89d10a608040fa80631ea63c440818f7f288e061a0dcc7830f0206b42f48f690c0a17ec7d0418783ea07fc100889d00c63c4442981031efe186c02e81ad1f4a061c0ed881310ca22d428d82730c3a06e413642739e22186c02e81db1026219445a83a5073a0a1c7ce82791cda03740c9851f1d8d09b63c18781073a0e843a085e9068e3d4c1d28395073a0fec1f6896704574d1c14241b983ea080444e80631ed23c4442981031efe186c02e818703b6204c43288b50a363e9401f8781073a15a41d085770b9a18140e487411f420d1c2fd8e9f0353041c45e41879f4a07d4788878304be099c17d8f9c827b17d428284770815040e0fa8f1103fe1e0c1d2857b074e15c41ce85690aee06b42008f6902063e9479985eb0c0618140e2850f1f323e8428293e9081600cc23984771c7e3e449e9845b050a39b41328c42820707d40ff82011ed20ff42008f111ea61e0c3c0839d074206b438f8619063a0d2408185e90bd6180c3028f991f421d2c36b813d1f3a16fc788831d0c3201940ec881111121a3c393413d84ce18dc44d41039e220c741d2839d0c3e0a1c7ce8267185a1084617852102d23b1c0e68e9e80c7018c3c181031e023d24308947f271a3d6c3509366820710043c1857b0f020e9c2b88569035a040c79985e90c12187c09e8f6f1eee1d549a9413d8be251fc31887551f75040e30186050206184478a8f1d0d6a4b2a081d43526823eb2031c78300c6068c09e825f030e06a47828103271a187428641a983524a847b141a98f02017417b881310ca22d428d92a10d7e18d48fe874323663dda0c3c1a325423d2209ec1a3030e3d2409e938c8347183c3088f08830f1e0c0c3861d279a1a5a0c3c18725423dda0c3c7550c6a04f635080de82073c247828f210eaa4b02031c0631e9a3e1c3b4935280c7018c7ad8f6f017f1d949604063a6a651fc3b28f48806f4de434d93911e323bb478440359efe3da421c8e00805717c42f78f72800f12ec27484e70d921b1405a802b006e437c8578e3d1c723f44a4f90d307fe018c8298057027a42540d485f90452061c50f8be9159a2fac2338591095e030c06280bf16a62edc2dc819d07ce2f740cd83eb06524dd401a87e9004e00f43ff883f000e040c8354187816a10d4865413da15e13a4865843503ea428c01f90530c361dec409886526ea22d428f908080c700dc27380b509d200ac7e8949f21a61b2485786c521be12ec02f8063219617dc09e822923d2425209ec435016a428c02f8187212a00e401a87af0ffe140c283813d154e41ac840800b0171061e02f91e8806f00ac27380b50d8a13a43508187006e068c0dc8fbf11ee08aa0dccfd30bda06e4115c4411f9906e69f38fc504ca1d8c96641a38056139c05a86c5006e) (ReplayFast.packedGroup 6 0xdc700817502ae00d4788804f03fa3cd4053817710264f54014920f1c7d05de02781771f4a1864a488317101105de3c187810c3a4b4c34f831704be075a0bac157006600dc7008f11009e07f479a83a5073a0a1c7ce922710264f547b4802f13de03a4736933102c23b1a0abc03703aa380205fc783074a0e7430f88f7050a1a7a01ac035014f3b1c01b81611c0100d6019837306f23c4401b8e0103fa3cd47b4802f006a113c05389ef01d2202473640a7880200dc700804f0f061e040d687c50f8621dc34d92271f3a187c2f481b90bd6072c74f80a7284100d67008f69005e3c4479a8f7f006a186c4048e6d0ef603a440993d513dd029e28193b281034ca44074033834600cc01b8e008067061c0538037073a0e8410581a31bd637dc30885f1006637ec040800100aa37749aa83491c221d5418e80bf257e18b421882c911ee382205fc0371c2217c430887810efe227c44e88770d3650a40ec825f02ae146c39386d7089a4db470694951bc218141364081806e00cc6fd86110f024fe444e869b274252447088317059900ce01b80bf0be210dc02e88cd1c220ff430881ab1b9604c43bb889f113a229443b869b26f2076ca48841d273e097c18b83190a36169c9fa8e0904f212a43448ddd112e019ca138aa709e6376404080330f6e52549be8589094a210c0ba85fb02ed09b628183090e35091e2008f32834705ac0c3cf491e0200dc6f980a7030e3d3430d843904163d4c0d18f5b04f2397c14980670872186c0278a10834717c401b8df30872186c017804f034618bc066889f113a229412f887726f24f54346939f00f2130c9a78f4e83471a8412386b31ead061e7a98f01035a029c01b8df3009e061c7af861907420e741a4840108a2082c0d1861f1eb609b4149d38d0d421a8c1238f5684db013c44e869b03b61ecc12f826c834717c430c80371be600bc1fe804f03561e0c3c081ad0bd2180c30281c91eae3d740d186d7113e227444b88770d3618dc43181db1eb63d3c12f93d6830f10043c1857b0f020e9c2b885690daa14c43118f3308621d0439b85eb062e1d0c0ee8f52814f00dc053818683531844027841f1139068e3c0877f0be21144318812d0e863ecc7ae40a78352029c0d1833f0352029c0d182ed05260fac12387550c1a068ca12869b113a09cc1ff43eb8eaa18340d186a107d618d431684510b863c1418e94251022222439243eb913a1a6ca12829285db029c0d481a305260fac176804f23fa115c0af8ecf0d923b0a1f5c2ed048e0fac2f683ff82be3b2a1f5c7550c1a18b444e869b07d650941ff8f1887d70a4c02788cc85db1d5430686a1048e0fac78a8eaf1e3217b41ff8631113a4de429182ec87ff1114176c2ed1e110fae35082470eaa183402793a10d3622740af8ecf1d964fdc22282ed1d7d091e3c1877f048d0bb63c19366834700dc7008deb1bca1d540d182ed0592382430f8dfb08822262176d3df0d3622744088889063a1d54308862d0b864442164c7830efe1a843518e05048f091c33d41a3a7be1a6c44e8611006e1e0c3c081ad1bee17c4960862d1bf61a8420085e90c06381435186951c11029e1d0839d068e00dc3c081a3014e38046f58de51c22184408486230d361ce444e8df704571d0c9b440a78526029c311822a814f013c20087830f0206b42f485eb0c0a0b2419f80a705da1d02053ced71f7a1d7c05342ed8c22013c3c085710aee14dc39c8743014e18c475d8ed305da227a19fc15f1d8d0bb643b8800859311640eac44f1ed1068e1d0839d068e00dc0ea813d10fa1e040d182c91c0237ac7088df706361ce42f8874303b90b260af81a38f023b1c76b8ebf1d76068c3a087390a361d0c20e93ef2581075601b81d51bd60a4e0af8eae83ab00dc0ea861d1c2208ae0af8ed683ab00dc43e83a1073a0d1c31481d5063605ac6f241d58ae215dc29a81d5045509ce2f686a30c5908ae01b8ebf02be37ea0eac73b0e861824a48869b113a00dc139822b0d4207540af8281888238020eac0370c6a0752139c7431bca3b1c7678445269508ae115815f1c1108ae67b86a903ab057c70041a9806e082a0c3cdf302c23ada09ec13d1bee110c7b1413d886a113c6fd406380aa224a01bc063006e04f4220844d1ec5018e01b806303fe3cd41008f5307da07d478882011ea63b1c18d839d074a07fc01f803708620e841a3948f050a3cd47368265072a0fec615413d806e019421891e882071e0c139406388623caa01bc03700c604f47bf4063806e040c34d82011ea607d478881ff1e6a018c763937900ba186c17b8eeb116a489c3bd825f062e08ac28d93f51f3904f601b81030d3608047a981f51e2207fc79a80631d8e1e0409e8e6d04ca01543bd81d72742182418b82c91f4904f60fa81ff040200dc79a81030d363d4c78880631d8e4d5414040638f0601648ab831b244e18240eb85bf1f3900de081869b040207fc0fa8783073a0e840c38063113e21dc01b8347035218449c881d50f0215c42bb8eb71ca2017c1498ed7027a3afc29a805d0e82489c30e8ece827b1e0c2bd83a70ae215a40d684010c463ccc30186051d763b2c769813d1d86116c45f42938ae215dc38f831d288e14dc0ec8ebf04ce104476741d580b2455c9ef81db244e3d6c7af825f05f506a601b81f51d5e08040b18f00806f))) (q (ReplayFast.packedGroup 6 0x21dc9ea868d00f2057c239804900963afc01593af1ccd040e3c1878127323cb47a68395073a0fec1f688ee82033e0c3c1857b0f0215a471a849d115a08b423e8f8712aa4e62064c071006e00a40028f83014e00047bf85f103e23cb43c18781035a07447d380430c4238d44568f86806f02cc00081f1000a00a47bf81f31e9a029c0198037074a0e544598259017a18d444f88770132057c28181651d7e501474c4071800200140148f7f03e63d3401980a7005e07c401b87830efe01c444f887701321a340af850308e6059475f86811d3222cc0e193b280e302cc038800500523dec00081f11e5a3dfc0f98f4d014e1dfc31a947f017a3e1c0e086c5182d02ce0028029000207c47968f7f0f061a843568ee51f0d00d6038800500523dec00081f11e5a3dfc01987830efe03bc71a80350d421ad47c18603092219e201ac029000a00040f88f2d006603bc71a8f7f03e63d3405380370f021dfc01a80b3116602f431a889f10ee02640af85031d7e1c6ca028f8b0a123a6205ec7810efe1d0c3af8fb31f1502ce0148005006600040f88f2d01de38d402180e92776399a01ac029000a00cc00081f11e5a03bc71a804301d2399c0538f7f0be207cc7a6802f0c0a07147c580b30ebe11cc9ab8634805306b400080350c0a180c31380a7006607cc0f880291e6a3ce405e87830d421a8c34a8f3c805300040f98033035a00d43018605014e189c01440bf8ebe18d444f8877013217ec0af8503025239fa014c783005202f435086b50d5a1a547d440bd805e05ac7ae875d22364fa2053c033000207cc0b58f4880e3000401b80510976189c038900880a300cc002800103e605ac7a640358f061e0420091a08067001400081f303e200dc3c18781035a38046fd84010c4e17a43028df31c1a1d7c6fb85690aee143c2828def1be60e541ce83fb0eea0fb468f402b874a0e74059828a800b00dc0028df7000200dc002802b1c0207cc6f98769082a15a42bb846100661814706850f0a0a1dd46a74033806e001400081f3082a118401581f1035a37cc70087691bde1e0c3c08395073a0fec1f689951a124d342f4402b806e0a04002c005000207cc014c16b1ea50016222860f00a200040f981f1000a05ac7928f491eba00a40e381c1254200bc44f88a510ee4f54346807908e603bc0748e2d0166397a014c6050f021dfc7d9871b0e86140c96092e901310016222860f00a200040f981f106463d249a0889d26f239249ce851b1e921e0c0b2815f1d2a3aec460806d020e4ee40a9880f04ba07a4731869f09623dba000c037006607f401a80011dfe37ac782800506463c22002c40108a21e0c2bd83a70ae215a40d680051e423ccc30186051e2a3c7435a88010eba446a002c4510be200bc3c0877f0c1a1d4c79f936d113e3a1c43b82ff01324fa42818fa31e39000601a8037005200046fd8441005200dc01a802b113a1a6c01981fd1bde00046fd805d244e382417b825f000a187470893df1bca18449c88ddd017e0c5c9bc822f116900163c1869e800302f40148037006a00ac44e869b0c221e0c3c081ad08020324000861f020617a412f8df70c0a076c00285051c19000601b80350c2200a401981fd1bde00ac44e869b017e0c5c3c08e09244e01646f28001059a3842000c029006e382401981fd1bde00ac44e869b244e000401a80c9014e1c7c3b681571bed03260148037025a00d2053c037006a1844014803303fa37bc015889d0d3602fc18b80bd26f2227c0538e0d0bde04046fd80c9025b11346fb40c99c1a0c5c0968e110dae100443b81ab0f061e042b4877f0aee06b406485e91bee143c30183fd0a0a381444b8da70c8a102a064c61f019104b63c08eb8820301742208617116a510470840c99bde0e941ce82871c12099c63940bf83b23bac12f82671bf6040c70440bd806e00cc01480350e86029c3ac8e0c814f1e043bf80a6805700a401b8df7006e00cc0fe80291bde00d430885f1005638343ac92c10c6218b46fd84310d5a02fc704404f8eba4da2015c0350c2200cc3c0877f060208ac7d9402980521a6c44e880d10ee00d401981fd009e00ac05e80c9005e11442a5949481931d747b940bd88b24afa027c7810efe0c04302871b1f66140c3a18099009e3ca204cc5f108a25082027c45911ad00a601a8459006a00cc0fe87810efe026402783011f661d0c05e802911ad02f60178156809f013c01981fd006a026491393910c22524418b827704be02f401480c91f6e39dc0818f8b119206a47694029809e00cc0fe8035013222949ea8029113a489c9c8827704be3dbc7318e31011204049ef8ebb00ce040c5538f6282033dbc3c182fb1eed032601981fd006a026405e889f10ee504a05ec02b009e489c3089491062e09dc12f862f0c621a843a180c9025a04040178277053a0a6c4f787c510ee02f4a1041018f023ddc9698f6e8193037c7db40bd8efe1bbc3758d3b06ea330204cc611009e09dc0d58f29005e17c40ab8f41019217c401783fd113e229443b93d50d1a50842fd807908e6140c745804505fe04ac08087b5017a026472d93e11c51055e2f887810efe0c04302871b1f66140c3a1949525d24afa053c3011f6500d60ba8157006600dc7008f11009e07f479a8783074a0e747b4802f006a0a14736869f01d2182412240358066) (q (ReplayFast.packedGroup 6 0xfba34bc5990d56139c335927485c738541718e1c8d1f003c0d881ad003a067c05883f904a50e6e381877484d70c344c1893303620c6c0d98021001e0c34092839b02323a441d483b702e20b1c00b86970d1e0f3c0d791651d1e0f9c0cb897321de09ac13287cd13fd1a5e34b83e113451a5e00b80210d1f05348a78135128d1a361ab835b12ed0e6e1ab830d13050c6e0078017004205e4186812507360534346831b127604d475a81691cf90c6e010801702f20e6c0a6831b1d6a0574746431b835e06b434782e31d560c6c76c468f9d0a0c6c73e468d8042005c0bc839b029a003c1868125123e25d408c867b9d1a058c73e439b873605e40d78017004206cc33d430d801e00840d981ad061a0c2c3858126849306bc00b802103660f8c936834925a21cc412441e9856607a2344c9270186244a33dc3471eca0d2232dc98106c22682193c2c7064d195e1aa8f588ca3130490440eb81d647b48f58fdf01de4142323c0a301422b6a322d2c31442289c3248a2a8abb0a2c2ae82848c63021453e40bd82ee02f2317c175204518ae00980090161038607083288973169c26384170971189e23384c30fba1ef407c869d0969186e27e81430a6d1866707800d26e9185e04f8e4f28f9184e2cc8703094917ee1e487908bf3478c3e44241848209341d440118112010400845f587963bec7c792f70cc20ba22f7c06b0851103e31c861f05d103de07b8bfd03090c162d6840e8023004418245e9802228ea2f2c0111ddd051e00881468bc3004479b45db80222a422e9c0110df1128600884a08b87004451b45bf802229fa2c2c0110c2515ee008873c8abb00445e3452380224a32290c0111129146600888b68a1b004447445098022529a283c011290913ce008865a89e300449d144df80224e62258c01126b10ba600885e8804b0044012428187820a02173d3270bae11c2172c00105ca3b8c77c82e71d050b9675382e505d23a42255c00109563b7c71482311e710336032944c80ab09bc02a80cc895f0ba470c44ab800212bc2558ef2895f08a41138e44895708b470f44a99b1231943438db0894b13d4287418182360602234c3bf014a4baa20fc39f07220c2a200d22301290c3e80d901f087a4072115c00d278d00662a38c0e8023006400881a682bf1cc418740718be201c2008c0110032275c0af822b083d0bee1ee846882cb0da49a1402387be0ac496f40118032008c15f83c3080200644eb816500460afc00c80110cda48bc94c82fb07864eac1808e58880b0b0464e43a7878a100a011c01900460e9c1e284030032008c1d3922f078a275c2a78547139210142ce944a874f00644eb841f0032275c011822b9eaa0e9a011c01913ae057c4f5801913ae24440b28d9d0ba6008c0088585126a2594a3c809f077e1fcc46a82c106f639641e081d1024a261408c822a88fb0eec740446986d2484a222c2c106f6083221cc3c51b99107e4f387a313c1106616086d088170b04367432f874a0cba202c9b7125e258443f89c088070b04200c37b1cb10ffe4d2921887fb49a492e843724c90fae9249241086e49120edc3c103b50e9e2a389ce867f0aec459432f80020952191c3bb15c50c7600083a5072a0ac412a4319878a0fea0c8c81d032106a615881a8861f0dcca1c42a987820aa217fc44520490bee1e582770cda3e042f242f787964bda176c3e923e50b362cd851685930f6c2db42a986ee0fea14dc3db1ed90a4e3fa85ca85032f3c1fd4277879619b43c7426d8422031c412425d89824a8a122c59d045f19b4a0e422ba0c6418482e82e504521e220f4c66d1161076e1b484de83730f040dc41d98b3e255a0ebc59d0a2106e61678369061d0406167836907ba0d1a070c8db10e61fa2059c0c301f101e6329887e803f0ac49784019926a1004059845d0b76118403c84e30bc2174c00c801f04f603843bf810102f20e4c04d92f70cfa0aec0cf40e1880202cc22e84e308c2007c13d80790bc2176c2e9867903ae03840808395074a000434a825b03723e647d48e450d52530c48340e1880202cc22e84e300f2118400f827b03ae17842e9867900320e4c1d1809b01c206e40ff825a83af17842e9867913ba26ec48680a103ae040407086b31c75075e72286b31c7d0756833906520d60c8c7e041cb8b5a14ca059c0b31361072638d8774837306e44da865312b906e6324864b12a906ae2d6853483530f7c9c241a3a48e113491f41878b32055e2d685bc8167055c21880b282af055c200817788861164227927882af10040ab8175886a1104813416593ce1e644f5415f93c21e744f54157a04604b622690308203100c202810082070b046e641018b7603262dc857e817f114472a40bd817a408c21d9024817b111c21a902e81670064008807e814f0f049644079880213a422e40719a8a112454d40518c1a11342f887531549013e1979498809718e431e828a809317342eb867c806f17e415440358b3236ea019c72d0a6500ae9f492e9009d00a63c08625066a1ce2002c6370d46195a000c001000a10c49f38050800b001400081f30066029c0148f4d1efe02cc0158605039607247c580bd017e18d444f8877013217ec28193b31d3100ae01a80a7000200140148f7f0be207c479681f31e9a00cc0178071006e03240e3810102063e1ca3f889f114a) (ReplayFast.packedGroup 6 0x1cda3bdc70f23ea1d7c18985990e1e4bdc365885f28d11406280900a8e1f1d7c387477789ae1d966aa8c8e8bc7178c2ea87cf057619f23afd29d01b11d2e0d881ad078a094c04d472782f21dfc393470f93be1e944f246f9836606b41e3830a85c70f9460942258e1e27a406c86f9061a0f1c4b186f9044a16b417189328df31c3c32dc37901b10d76a0785bc86430d8c1ae897484b7096c3658252844b1c3c06c822506a60c341e3838d126606bc00b8021036627a44b1835b13220d1c0a785af05c70b8c65982b712e6243c5dc86530d5626f2112c70f01b224cc2ee81af002e00842f381b3044a1d041b6830d071a0d1c0a789e913a616bc29f865a844b1c3c06c83790042005c38780d90df2054c499830d078e274c1d881af035a27a44c889630ef2164c1e88139238e46948d88321044a0fbc148849a844b05c44238849107a1f7c112921e8df306bc1b686f906991c3e4f4879b13c9126e4878cb30626026c1bc80d9034d0dae3d089e8862732cc1b5849b0626258c4c883af02260d4c3f888490fbe24cc257c09f02fd0c4e3a5875f0efe12bc1e492d1036606b4189870f0936026c0cf83e711c6003c00e80af126627344b1809f17791d7e4f48cb306a60dac24d875f12be26343f888490fbe23ec496475f8f36126a391c72313c61e944ed47238f361e7c4ec468d835e003c00b81ad0d1912be1b58cb301360df21b5c36b0937026c4d141dd83ba1c8c4bc436b99660dac255800f004200744b18983015e24cc092809f093512ae14f896289370464830409b81360fc465942df93aa1e644f2409b92c60b7c04d800f003a126c05784ab0c861d7c4878983035a24cc04f8e43095e387a3afc77f1302242c498809f023238623aec39507f50b7e04d83951ca5026e65981b1002e06cc1fa83a905be026a3a9c75313c6260437789ca8ea71d4c4bc86eb12fd1d5622491a68ea71bb437889c68e97003c00b801d015e026a39ec1b103660f0c8a58add07511c9e1f083c525a11c961bd877482670f0c00781b1035a007415f813322951c8e08c89288df306bc00b80210366053c3e981528d130b8c4f4449b801e0084092431b81863402172c66f093509260c4819e81b303642ea800f036200842f381b304920494344871b0df20fe41fb83f306360ea417289828df3092436cc37b19651a26010800f049204940108017033a0d440a786888daf13a436846a3a29e059c7fc46898bba06bc2f381b306f64bb465983f3068e1d021a8c59509ea1442124c9830d12092406c800f0042268c1d68361033e0d4409289cd0b2a4acc374893313d23bd44c8468f8dd20bba344c0d90d1227a2346c07f040d1a26499819f0492268c2d7865b939a165417185bd121e274c2ee800f002e007435584e9016226f498389c500fe26bc05080771e1d092606c85d5001e00842f385030e3604ac0ee819f0d12196c1a8868d13060d8437882488d1b14fc4e8465b81b2067c344868d0cb61bc44c1465b81b2067c34485af1302196c498890b131e0edc2c68e8907a21fbc3ef886d109215241f789ad05220a944ed84e90d561b4c4e189b90c86028449c468d9306264432b89328d1325dc49089a10a7e266c1a889870d1a157e163855e86a306bc0d983e502961cc41a842e38f3e277a135c5950b7909261b9917c83bb046c08e891c81b3260c0078021024a07740c486d705c6036408c877f036206cc34e88ff049238540cf83c507520f741f8826b1315092604f80a112b60cac4d940d9876e047c34e81890b321dfc74085490a7e1fa43fa819f078a1f3c35185ad0b7a1a240c48017003a036412489a88d13067c2f185d5036206b427184e90cfa094c34783f306364b42124c5ab0f924d8c34488e711d60dc41244689836206cc34446a3831206c400b81b3003a240406c89bf0d13030c4ac8e4d24390b8e47081dd031200840078125130616643bf85e30baa06c400b81b3035a007434e82e3125204742a4853f124624ac2d680d90d1216f40cf8e4d09c613a41e287cf0cfa0ea41f9825285c73d540cf41dd9266243c010800f024a260c0ee82e30db21a740d881ad033e1a8c1e282bb04a51b664c1835307360674346835303660d844c3899912de14fc4cd46a386a6178c2ea81af033e1f3c01a867d058206da171c1dd035a1a7419586a305c616643bf81b103661b640cf8357078a4d2449e46d9801e005c2d7819d0b7a138c03f83610232264c03b8fc08d47027c1b08937033a25320eec69d0b3207741cd811920c6027c05089bd065624dc36c85af0d2f138c2de41dd8dae07721e7c4e90b79077634b869d076e1dfc0d881b3035a077404f80a11282254c4d98179079632dc1d482530fbe06741e7829110920fbc4cb41dd8d2e046434e83b70e86178c0d781ad003a417482f817f20ca21543f685ff0fce1a8c21884710df201d4101816d20c20164835861121ee00ac7ac81dc8df31a7437c837b033d1be608c8fc102c2416c70a85990efe00842f385af0afe140429386f88d470464007801700fe3f0403b893f135606741b985051326195c4c446978d3a16642ee800f002e0cac34b86a30b5e16f4271807f264e1b5c36c86f98232075236cc09f12a215244ad46d78e061452351c937128a046404f82a327b6418234ec00f003a02bc1958ee687130e244ac469b854a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fbc436819d175223843fa87c71181224e6ba8aa91cc21fa43fa819d11262ea44728c10912739843f7881b112523962f288e387860afc64e48e19b12250c60848c199d6314c6c44893916e3192420c3c3108117966758c6507b2245a2adc89b11262cfc4608d751b622aa473087ef10da1fa43fa80a10b26135c4708ba90ab64d8c67583710f6619fc05a85e51821224e5548b3f118235d40508893175123863248e4a81c316ac06180e091af046408d8ca6919b162c3788f22918f084414a8236918306742e948bd87ce066a45dc4e90da522de14a82110e4d22d603b8f2691630f6409a811b24a522b603b8ec8913736c43cb8db2913303040618c50912736c46ba84d71b6231946ba829d0b1e1924433487d912203e243ac45d10d7188c4b54867818203ec3ec87db0fea21ac8ad85ca8ba736bc6da887d1b5e36d443a88931b6a06842e98866912f23ec7308bf88ba70f8459f80a7196248a43f7886d05722aa46c4854d1ab2225c6ba89430ba6304244bc4e50da21a4c4b5433f86ea0cfa449cdb50342224c4338db4912721d4449889587c2174a449caa918ca2cfc60885e31b11222615d8e6a910f0a7c862487d8f42349a43ccdb510eb1e746d848678f3236ca431c66f26bd1f3617d920d02c909863fb87f90f9a20e413048538b56214a2eac5d50ee5020e32980828fff4a740f08373040a06dc3ff87d70cca0742429c687018e1f2498d8650908b378c9b14843870a2d847704841857e31b241ac70b1bd120a6332929883731c2c0dc482785ae5362412c72d0e52026a411c63b25ed207616383591f710e261b083d5071120562d88133033520463b9836b26bd203e15881da88d31bac23447c38b5a4f923bdc6f503651d4e3bf92e118d11cf603793268e1f1c0c95746f98c4622fa259c4c109651b661d883610fd6215a34ec71f02721cf234bc20308c91a363e185bc8cb74ad41f74631859e25ba2fac5970d2d179e2d892108bcb0a8c04f864d101642c43f783f90fba42fc0b580fe8bb7176c06280c11735176e62a80c316cd03c607885db0f421e9c6e445db81e2176c69d45e196ae1cda2eec30d0335176e3cc8d388bab0af40e08e068ba70f0c081432790ae384c19345858cbe026a2bdc35706b6321a020c0411b36049a291c2af09590c7e1d9877907aa0d6c18f89048a4319bc00f45198b2247ba286c2950422250c42287268a1318c464945079aba1e746b144f384324caa258c4b10232047458a44b195d6046c64844ab8c0218ec04d44a18be618b2007c00f0bb500460078010881f003c207449b801e17d21fbc00f0bc9091e0078246828f003c0a3436b801e17821a0c00f0ba50c3600784a085d3003c3bd42df801e1612112c00f0af5077600785228367003c29041b1801e14620d6c00f0a1904ce0078508822f003c28340d9801e13ca054c00f0961026e00782e8804b003c012405980b25042010c3410f2100760ae8169236d005e0ae81671fed003e407830d001e005c36c836a802f005c007c30d093606c40d6800f07961a74129400f861a126c00781331021003e11281b3001e0dd4054400f8baa179c06c8715061a026c34684310366126c110800f004200740588225024a11cc2cb80a907e21c3c2bb8517022d026e186849b0362026c96281dc83670c3465940d9861a126c0d880210366036432d88290df24b143858a8a802f0c3424d801705be27a200bc30d002e12ac48185dd121102a647680170151077606c83f6822f17542f38715001e008409281ad03ba1d4c8b081172309026e18681b1035a4f4404d481387921c62041c0a5170e202a018c08300611c8e2d686aa87ef1c8c4ce89a10f2e267a1b5c36b13a90c3640789e907ee243c18680870f3a277a1fbc2c110250c3640983f907ee0c344f287970582277a409c80f06d62754408c22513450f3e2ca83ce861b0c3406c480f802e243a406c3e70d110dae1b589a2900f071474b45db878a176a400c6d10c721b4a3ffc2b70fe3082c01f82048fc70b54a0f47d38ade15b49b28dd726151f16381876c8f8716bc0cf47c189ea52d23dbc2b3259d1ed6271849482a7003400481528ba70db42e945e38996178a120c0010481033622d80cc830316340c044698b2211a2221c1791bd905d62218174800b17b400240bf889202fa11ac297046909ce305827282af16540ab461b8b62186a3d9c3c31cd105961ee8164894b165425245bf873216fa197c395065d1e3e22d949e863f0f5c18f477b8efe36e22c2c1cf0b090cb61f1832c8ebf0f1490345d387c6174a3a5c6b91f091cf61d68d768e4f0ef447245bf874a16fa255c3cb09551a263bf8ec481531a244d14031806202a49bb470f8e7a026a255c66d229507a61e581e8802f005c25545e3852a03148a94017802e1c9c0d045dd8f46277a255c017034d0c8616081a686270edc19441af86060df200bc1af13460c8434e874b062612ac00780170bc6138c03f8aba895706c43bf83c503661a743a583f3075215cc1a3c5990b790c8634e832105821d2a190c1af13450c4e1fc874a835f0fa43af877b07920c4c1a98321035e067a190c321131a0d544bf43138e1e47d4255877b07920eac38791f50ebe0c4c15b834707de21243ef893312c6260c04f8f0a868f0f4c4b941af871a1d7c2ee81af0bce06cc1a483470296) (ReplayFast.packedGroup 6 0x12fc54c49518c46118a4a7c121261525363888de6928f13d4299806f27c9208e2a78d7c85d3208c17449238e5a248a48dc3cb0aca13ec3c8891b25ed2036109880c928b1c6c3b649219a260284586404380864ea233aca510ce9207e1d983b1169d19d633a8a9e8abf05ec40f44d386aa157a055c92101560092039c07313f6046452644c989a6132425f8a8889a72a4c2698a84927f0d9c52a42d985b2507a49dc63f182915ee49f857b1276331a486c90d174124fe2bd893e9283070415e92ac927f0d9c1b08c7a927b0d6c67c493b86ca31da49bc937190e34dc3788d1e926f348464486eb190118c61b68630926b151c55149338aca43b233acab50de2293a2bdc35f0af5198e33a86630135248649080249263084c1578252822b17cc08a492f9a3a031461e42ff89e21a2205fd477017e0bfc93b492d807a118226ac4cb09aa359a2eec3e70bb924ae27d853692530d6c1b08c7c924f122411f80ea924713d41fb8de6924313c4a17491fa7ce23dc96f41eb884a07ac31446e789f61b9a48ec01b09fa402a48dc6730e31245e33687b69227153c2a38da89223019488e490f84260acc129431d83ba0c72486c6f10dd62dc2485c90b156a1e8c558490b8f3a1e645574909975a1e745d94907956e1e6455c490589e20ea2481cab90f3a2aca480ca730f422ae247ac06b0049156e08f88f5057e02cc1e28c9d11ea16cc2ad80b3023e08bc2ce83c5167e39bc6d98d9919d6207465848f58ea6156e42c811f01660f842ad404f809e224c0d9828691831a4c36848b583ca081a433c3f106ea48aa42fc54f1b651ffe00a800902551d4e6d987a31b61156e15d8438823f067c05981a70b32047c2ad84e710bd156e0cf80b3034e047c554875323ea219c8fa855b05220c7c2cc8d1117c22c2468b83bb0b22202c3f787ed10da20cc49c864304521e3497b86e90792320c08c82f106ca0d5c69287ff19891d4e0d385af155202cc08f91f5016a22d405985990b7a2aa405991f509d235d418f8b3f191e1fbc3ee8752916b0c7c6888be11612345c460880b09861fbc3ee88b51a0a13a415b90ac9183156c6888be1161230e468b85911665219e14f8c108ea735d445a8d58823f047c6d843b586c204646ea436386c61a2c7dc87df070627fa08fcd27076a02cc08f832b10ce2aa41528b3f1822027c6c48dcf1751197e04f8dce823f349c4808aa90166069c1da8d27023e16bc0bc82a50b324a74111870312d231a419588f50d1a0e34321865f167e304425d8753013e13e428a8113024a05fc3f787df0fba206c42480fb1dc202ec1c2819b07de054c1a988ad835a1dc208fc901054a4a7419588f50252366459f858d1822027c48187ef0fba362465884cd023e0d8436c88ad118235641b984e322ed240e04f868b02fe046465343b59b620ed469389018f4a36ca1dacdb10166069c6938aa91aea4a7447a82a5076a0e141c18b3f1962323c08c83610fde1fb440d883311e63d4460886e924650ed61528b3f076a32c247fc3cb12d10ed62c886d8846720641d683d3042208cc1da48f587620eb457848f38146193411b48ef8d0e4f02476c6730cc2026a475cd270f5236c2473c6870ca1221e31287408ab7221c2ad489783ba1b3a2adcbbb05322f821c4c3b703090d0631593a4863f0c7c05180a115a10c7e5fc809f163d09b63ce8086844b070414040b39b6a02cc1d985d3155209b418f88970f3623ac2ad886718222ea46d9829f1b12239c1c487f51962211c1f7835306b61dd467586ab0ee60d042b782250d22086c32048eb8b5e1aac2ad48e980ee131c07c4897863e2aa46ba8c111b12250c43887f3112e2cfa18fc26d0166174c18f855b09ce19bc15986d291cf2ea44ac8d8891830f4467548938f024d1218fc0b307d20c7c0cf486787aa2ea218fc26d01662aa42e981790b5e0f9c43382b31aea362459f858f191e028426187ef0fda1f7443687e71272190c18f83ed0d9e1b4c34884e905be35646588077023203e44d3816c863f22d407f8d5900ea13a4232426d8166174c44988c110ce31942738aa9053223946c480c50f362ea46088db3071209b41088cb10d0a0c7c675836d0d9a08943b948c1912602cc2e9886718ca23943378aa9053236240628ba90f921fec3ee88c11ab20af49af48e58b5e1aaa460c0771bbd224e0598b3f155235d464780a10fde1f7463282991d3a3622433c0b30ab71e7c6d842718142219a059c5d31552349c59f83bf0ab6224c0ce84e704e20ae405985e511ce2ea460888fb0fd21fb43fa88331b6623040ed8d89196223944ac811906ca4ad2473c2b926be1b5c33381b306f64cd2059c8930ba609c42ad84e7033a2aa459f85e51752304447d809f0fde1f746ac8d8900ee131c05948e58dda32c244dd4a1029d179615c889a84e3156c2e98893033a2aa459f83bf02e21de44728ba91822319447d83db0182084414a87e9107a1fd416285e507ba0dbc13848e589ce0afc44dc66f0da5226615f88629127174c59f88931132226a470c1310e7f0ad41b78c9d071e1cfa44ccaa9033a2ea46d88d890186133467685930ac23042449cb3f0ba6226c554819d01ba037c2548ba91132224c1b8913311c21fdc3ef81691cb9238663287c91b11224e0a891070f8f04d4675455b9aea156c2e98b3f11260ae45548e610fd2)) (q (ReplayFast.packedGroup 6 0x2943f487ef1c8620f440d8238933b267460e87a3184126763ce8799183516d62da89c31b89263e67e879919f525d665f8799198125ce5a68799169d258e0c4885892930f143bf85b107c205e427a888d0b3a4bdc3c8857f0cb211c4048809316ae48aa499c73106e21dca2d1cc072416168c06289ca924f028c4a4491b8a9e31ca48bc7991b2d2416324864d16b523ce4ce853290c32cbc3e48ac4904f0a545ae4815902a02840518ac6902b502c4f847558c8e280c0528a2c8e570a5414e8c1e84d3260c13446bb89ea246a28cc2a311e50cbe14f8518835306a419746638d76263a30bc3b712e50b2e4b182ca86730ce47b845fd8796245a2adc0230ab517c639588268a47084c29145e58be21d5216fc2b705bd13561dd86168057113401544bf89aa12fa290c11924a5141e660863119f913262a38c62891f151c6b8448781460a5474e442f82363202209cc1f0c923092197c32f18760a8c5da432f853a0a545f141f385a61c2404d41e988de457a0d4c2a510c20a7c5df415595b225d40aa413d840a47a4105402383520cac8f9813d004633b448341a9a3e604f401182b107860f7c1fd832f082606a4021866d120d06a60d481f303d2241a209c13d19da47ca197d1f3027a33b401180be85b701344d89224827b16cc09e81a084d3291450b80c7153104f601191f3027a09a444a8245120d0a9e2a78ab684d3008c49a42179482031c54a41e3884200a209ec02323e60f0c2d982bb027a316c4be80dd02f216c41f083fb1cea266c09280df042e13d40f1890a84b33e2448242178b66242c0398ab3065613b426491910d5e45b209ec5b3034216cc8f982bb0786396473a802302f216c41f08815027a13d448181e3865602b209ec0df0b6604a40398903065613b4264916d232243c43578269147d02fe55987a3156d02b61e182bb193a1dfc2ce857f283a1e4431d866310cd00b63998ef080531cb43144023804647cc05687b307be0ac410983c30b66172401485210bfa04f419781a10bca0c342d8848b091e157a014c5b3034247cc1e180ad0f660dd41588c9d04260f7c2d98413085e008c2e482590b6200a40698193008619740ee84710f020ea42bf89c5126500a61e187b305621a8412f83e90442121c0d481fb03e6078c0f48e970d8a135404a89a5005210c42a78635113e22849999393111e0a9c016901280531b14a5d80bf124d008e01491f3015a1ecc158821304b20f0c2d98c9d0bfa0dd4209813d03420f0c10983df085e16c40c9830d1b6e14dc9698c6b004504f61e182b1042617f443783df090e06a44da862103e636dc10b809a805316cc27691f3015a0ac44d987b30786270409e82db01a600a413d820112610b6e1ef821307864ca416d83a900023b7449842db8f660dd41e182b1193a0b6a014d1f3078602b410982b1193a1ecc1ba89c1101226cc1ef842f04b2010c28389c50752090401482068a0f16c429b413da3e60f0c05683df0562084c09e8e79134601fa09ed1f3078602b410982b1193a1ecc4e0880907be247c4d982590a7227141d48689027a141a4e2c37507861b8c7c48d9f126207cc969802293830f0c15887b3090e06a431081f3042e1a52493d4331ac1218e3438dc48b6b1e8c3cc8dc6815b16d48f982bb138e218c2d981a10b6a47cc19589c70b660f0c73783e1102a0aec0568c5b024a3a6c64e8259138a2702056c5b102f2066c0a480ab0bfa2b4c05681c300fa0e944938047090204a24e9c37525524b124e8cd7d1b9239845a649cf8a9e36524e6c54f1b8916d68f985b3078639bc12c89c70b6a208c2a78d95197e31cc5a68313018a02844e5c6270fdd27263b18dc4938f09644dd49c58f46270e3ce8dc893832d246e28da519ee207465e49bf92ee315c0618b68937b4b4c30e93f2937715342a78d60842f085c56f49b987ba224a1a6d125202a038c85741ed83da0d3216dc3df0562084c1e182db25b226de01180b71e05010e15882130786010a4dac1a903c602aa4d9c04d013a26c63218b64935f1bbc5d141d789ea075a4d6d12d01ca42ea4d5c09128c526a62e892da934f44b491c80e920392696924903301d245024d1c1c31c150d3639a834c9343070420f92c4933f13d44d0899f00fd268601e8510933f01840329210933b07bc29a47e3828a1f8a26ed3c90c561372021c01f008609524cdc3c306f60aec72c4983930625e6060897893072e7c0628b6a902b006c006897d1029198e10a847084b347cc1e182590b66260c72c45078b66141c6af44dd9b360532265c4cb09ba3642197c7810cc60cba4ccc5650ac600ca4cbc82507ee1dc22bbc5771b4926567fe816b02d23fa24c9c579085d2646925898f251e1ab494b498f8d4e1ad4948498d9fea095a4c5c62b289926269f38532930f017c8f849858da2200434f498386f647ca4c0c5470a9a354a0e4d335039125fe3ce8cfc8aef1e746d54259857647ca129c2590c06094a217c577085e0ea24bcc0c318b125de06280c1173925d61dc83b7161d25ce16381191e2d25a622c844d204917561bc85d492cf1ea4559496392c61e9c3d487a11b8525864b087a90f42371a4b2c5471b49258e4b187a30f3a34da4b1cd310f3234ca4b0cd350f3a34ea4afcd350f4634e24aec14305b5256e27a8a5c92ab06cc15986ce92a71c243ba44bf951e) (q (ReplayFast.packedGroup 6 0x1dca1d3c72114c50aa61d387a7078213b4154859f199a255c4d842a987c216cc5018b4f12e609b415482c116911e9e17683a716211e663908cde8ba71a1c68e44958b6205e43d3878308d61202201c72119f90e9e20184ed074e12541e4859f199a255c05f44958b66240448388ad12050e9e2f1849507920cac0ec8ccd074d12562f185b3092a15042ad85d3106a006224ac5b301e239d498f440385da100c2764211852a0842125c49504964d92201c4030792167c1958793199a255c32180bf0e570e9c3958210880716cc4a48d1d1b2e0f043cc84031b29136603b84d901fd28863d48cbc943f255c4b04a1198221c845ed49ff9aea1c8466c426587920992431c8631b2927866cb86871b8d1e9e38589230ed913563d38cbe807700ec9dd4265999a1482108c21109a9098e3d08cc084c305cc09a82610316099413192fe87ff0f541ff4969871e522222ac45512d2278222ac44708a6115481349f780de053a4f7c60128b61a02196c32d02d205ac7f8432da2f6059c81041bf865a06fc6d64017802e45340b08fe88c3b187404d49eb82a61c724f3c009024926e62828c1891cf18fc26f484593b64c9a1dec3bb07791a4e1dd94008ab3279c04d438ba6c621143fb87491062185a196c5430a8a356a119c7df243e05fc2ac823285d705c41d7811905d502de23380b685d71644052921f0fda20cc9558355058e0bac1c587ba863b16ac06388e6816f169ca1f404f857e0b6c10983df0786013c4dc8341016e0cb4349831c93d31f3c01a86f5022e4a741bd82c1036e189497649e787c607841b981ad1de1279645381dd03ca00a24f1c6690da5277e37587888d1b13a434649c79f26523a37ec6fd022d219e4ef84268bfb045c97b404384260afc1e1877f045e19b42fe827712f615ac0218d9f065a219a12ec5910c9a029440590e904b90a060208280804300d43e78601078a16643bf83df0562084c3d982db0d1200840ce89c70ab9278693e844f206519ce1e58673100d277e2f789da8c5f05dc31749dd83f64d324edc61f27ce0a22138c59104e1153e1e3854e93b304e409b8b768bcb00e42f249d7938a2bb408e8b1c938b046408d8c9a8373044c0dc48eb8a7e35c243cca59013e2f523a9c361075a0fba276c02309da21e42a0854711d61d4c7aa8d9890f3008c2a08878933b2d243ce8b4e929336443ce8d96915b0f04201485f877e194c10883bc89db217c42c91f312920f8427647058e0a128c1b686650cb222b242fc0230a82217a4b7c39107f5259608d8cae9293008c498c5b3121715042e948d78e161dd20d4c1a9146123461518be490bb0da43e8482386fe0ca23f0c139026e28223d1c8d715e2047459845a5875e0eb45e8454f838224c2276c3c5020512fe3908b7c847304e409b8b7c80f30f4466c4023a3e612fc03c8239004635ec3ce8ec11afd12fe03c80231afa1e8c6bd40798472008c03c80a7193e0ae459492290fda20cc25f8b9712de275c66c44bfa4521fa43fa85a526c624cc66c40799046008e25f91f30472153c760854f00f216cc11c885909da240c011850d014619fc1f380b521b6193432982b502be0dec1548cf521760d5c65d454f80f216cc27680230a9e02d41d389b10eaa202c3f7886d0fc2190c42e8d910f4636523f0d41d21b6167432689648a9f267448580a30cfe16cc27680b521b61934329854f1b85160e298876c80f347cc42c823905720f9c2c18079129210e4489407980460ae43aa89c512de029c03c8b2f169e119c4ea88d080f3202c3f787ed0fe621b441988d500f21f844a18cfd1982275e4ea86168fc3365c3f089d58dd21c9203cca9900f22ae24e2c90712e6202c3f7886d1389160e42c82390572008c2c18a2d180e2b6c3aa8547181e2524612931f241625bc05387ef0fda2f6c5e8886d106624e43c3861682bf052c0af487f927621fc23849498efe16c40bc859d1292507432c891c92df0dc4636838f12dd273e1ad8b00939b0f041ba8ed493970adc3498c668a1b16cc28649c7a6523eaa4e2c54f1b92250c4e749c396b2194c5d5495f93da0294502491b93ea028c564487f84360a1a290c95f0f4e1ea46e24253826a0f64290404f8426243c91282530002013a11cc239189e47cc48d887f1eaa08e42644405878a10124dacc750f3a31ba43fc23918ea2b9c11c80231782194c43f8c58923708e448d48b798e61e8c637448f98e61e6463a42a78c9a2d1a11cc2a7047247cc45b8f55091d22de41182a7a3e608e41538023116e3d544da9117064625924dacf550046006245bc3a713620c8c4e643a7983e1e8c61142a7847247cc2d983a723e608e415388b70a9e2d3245bc8b7052a08441e285b309aa190ca0e859d0806244a153d1f304720a9c49acf55126922de011854f18463d5400c423984722ca411c8a8f004630042f18d668b47194c6e3450d984a09b460f42398472168c5018b4f0a1a2cba2d1c02315b508e68f98963138624cc0118755136a1fbc40d85a30472178c45b8d9684730eec10881711572285c531865307c20f5c1de823905220aa452945a3804628b43aa85a322c5270e0118907263e0a54108897307760ef4329854f1b9127060c481a0936b127c4058c2493632d243d18b4c934b33dc3d18cfa934732f43d18cbe877b202c0528e4e84730ef432987791016) (ReplayFast.packedGroup 6 0x64555430d803235e2126c3bb095d070e1b9877283332c043cb8cf682230de445940d380de018422f4089855e02249128213258a3ac429181e107c6172434885210366156444983c30386093418680d3022215020a3c7711621044610387b105ae01f4012814709fe044409481a703320f3a2a0c19312d21ccc05985430a8a3582186c3e3055e022491282131d6214840d988930786067a0e1c2af0112095c0e183e3244a084c75885210366224c1e185c90d4e148c369893b033e0c3427f81a70b5e4ae2290c6691ba114362a085210a191dc65a7879b16991cae6b0879b1ac50226157852303c202249d4827b1b191c8629a94b10a6d1bae2c880a101ed1a9e3c08783013519de1d887eb1d11126e2cc849a8bc70af43378ad2885b019421645b5a47648d421b92368b6735347ec8cd08b3f00646e045878b0e2db43758b728b0f1bb44d744ed89da23446984577803235722adc9a701da03d47ed454d80322ab22a3c90d175d136626c8cc08a83372469c879f1b8914863cd87971a69143669d87a51b8d13b6152829f183513663cd8cbe89ab006465c408580320212265c01914d60214642433d9ad6192c3248bf685731e6c6d4426d8f3e2eb2131c2bd112d021e00c80871479084600c8086836302846be41778f92365a097c6a70635031e0638a9d053e3022063c2a50542289205fc6ef19cd008e4fc80c713e1006600c80bf004616cc4968961025e1ea44b38a21169214842518587076235ec321832901421fbc43689391b2104be00c80bf004627a427640bf82ee13b400c8023036202fc926812e8363135464540bf804600640bb8262804705dc05f80231eaa0064097c547195d008e0118019134502fe01180190f39008e4808177003213b44b1802304da25d42a38541195e04bc059402396ea00662d981a7017e008c7aa85b31336006401183c509da1e4c32180bf1eaa06c475485471676084463141d98232047459d41b1817e24d4011c023120613b405f85b3133a161c91487ed0fe620cc46a8963121205e41bd899b0a1a06c44da8ea9072a0ae42a081d9016616c40af897f058e0d5c30b86770dd20cf415182290aee23346e3433d89021dc423589228573008c265890283b302fc011899d120648a43f787dd0b66266c286809f036226d415a837b01fe01d4106899529821c920d8c023120626742d980bf133614342f18948817f008c4d880bf004616d41e284ed0b3e1e4437492290fda20cc15a8617193a269205fc0230b6a13b41e280bf116e26c401187930656190c3954023804647ca0d2d0dd17bd00b62ce878d0e1a1bec0d84023920200b40d2833d057207641bd84d91262204401144d9805a26021b5c0c310fa314a0ecc913005b0cf42d9802d01e213b42a080b30a9a076415b836a805b0cf42a080b3004600b40978972805b0cf4011802d025f0dec097436b922e1bdc6f4402d804648a43f68833067a0ae41ef89bb122e37a43748617131e07841b7802c825f1dd43b993350e0e0dac0d9812e899335046a489431ac506962a381a4867b47cc19e84ec891f1c8459f433da45e1504059833d091e0b041bd88110a9a2c6219ed22f0a8202cc2ad848f067a1324160837b1022153462344c9a4521fbc3ee82c106f620448b18295013e136426448efa3525132264c5e30422190c9af8d48891f48bc19e8973091e15042ad931f0bc623ba19ec33d09d90e9e1d38ab6867b0cf42d9922f034d0cf62768547067a166c551433d920e15342a3854115062a8c05984e51bd208ec37b84c907ed043619e810c9467030c448c0fb112206321c4d2a7071128c6030814e9237125448d46558caa227a517c2b325bd25fe4bf8cf68f3b32f43ce8cc0944f0e3c90d442f943e10ba131c2631915287e08c811d160d27a62908c8a8e432d343908b02906b30f41eb8cca8a4320d429045f98b5617e2174c56f05d1253e8fa89e88eef0a943bb494ba216352a496c5211ad1010e9178042901b05e4406436387620d8a095c92d02550ba62b382e8923b05ec48e494187220b82456c8ad16d5246e48d8afc924f359c0618a8e90f3192c6bf4693a21e2d84349485995ae252a3d0cc41261518be3aa8a8e8b7f17344b5441388263002183c92715822d5217cc30705f112560508878834b348c3d08daa82ef05dc16e88590b6627340d2426589f2253a0eccd0b0f42358a0bbc4ed02ee22341328495126105de27685b3034e099416e8859014e09940ec85470aed05d60d9828b139616fa096c62f02ee05d409642df8426250432e82de838f071c701426589da0b7442c82650b66376c4e680f0922f139446080d926bd0c0610d828a85970c04103426585ba21644e685b305960994276490ba7ce04f2479c4890f2522a610c942e8cab22a432a412389ea048a3a0c5d10b9a1d02477c9171b2922b65cf86871759216613688588993036495242ed8a5a23ca136c26d18520bb413684ed116e07644da42ed84da0bb461484ed245e123c91785b31216125426442ed84da0bb461e4297852e23ba154c5d915e509b613682a9134609b415482ed12ea240464548958dd62bba136c2a90b662254456826d065613b2136c903197a09b4660489585da0aa464588951159240691784ec8fe308143f88f9e915b0aa46528a5317a2178c57c483592c2167c50f47a7a6aa)))) (q (q (ReplayFast.packedGroup 6 0x1ff41f083d9031e121e2d58d4887c316f42cc8595171a1df45c243c787a2334a192c13106a6053408785330b4216b43f5887d12064d8c3fc8839064a0b1c28441bf932206fc35e86b7249d0c369f380bc837751cc0fd8463037615dc0fd846303760ccc0a8830d0b5e0d1c059430d82a216bc13582db8a7e354a15fc5451ab106ee0fd80bc800b06ec118880311560012084d3dd02110abe21a8441248505d61f38174852b0f0442e427784260f1c0e082af0ce6157474b4273996e4b54466406b80d61042122ccbf1b521bc46e4422f8572369a114ccbd0b86370c3788da081e3009c3c280f0841f17b431b865504e506d64f181b30da104368908193236d009e01381a681634dd40754027804e167a021c10d0751009e013802d810a1532013ca37005a009c2ac822f0b0209dc37484d5006f1b9430b4027946e00b41e282bf1cb20d4c1178581048a09dc374922f05b6010c33689c10a9a0fa43d88893112e22cc40888b707c20c4c0508119076e30643f787ed058a1f7443688330d120bc410a81b504ae02c427f80271d3a24e401b87ab11162012016c559146e48bc05a854d078a083c44988970f021254189859102320edc3f787ed0fba21b441984ff1272121c3218087116e4a6472c802d0dd20d4c09482f104524182107ca370a9a48bc107879d0b920c4c32385910fde1fb443688330c2e1ba494c8643127219a2107c54d09aa0eec51b922f0a4602d41e283e9058e0d5c08c817f0fde1fb4436883305de1ba441492990f2216042ce812920c60fe483082950f56236446e88af11420c3432189390b8a41bca11906b20d21d64268863482e70f640b9883d041e23f2119c171075a027c1194a3784222aca13ec39f04f911fe23384c308fd239e10c948d26560a1496b92d911cd276e4ed94aa9443288489c8433227d2886224843d2269287e992932693fb1abc8ef49d9826e04e45bc49099212276466a49a397661e5c5d848d196961bbc59c487b90f647fa373c2a928bd170e37686ef1b45150635385c2829f1b9c752814e8a47150446880a50a451506051809f0a810a9e11082a70c5d125e11089a3092e027c58949e9a0f605847e449e193c2059c0ae8fc293c3416c0b08fc093871dfc28649bb956626d6539879f1571205640a8c48936335842a58d529303260455b401d803a45340b191688f2b191c3ca49afa0c2057483c41a58c8e069404f8b04885f10bc50f8ae8934f16440508e650fde21b424186430c0d241665e81191209269635986a9207926764ce917f089a462a4d1c647092d2676220843523051ea63d487bf1a110c2e1ba830a8e571cac685440d840e083419a840c93370a944c7c29918dd260655987a514e525fe0b1915092eb3fc43548fee92e7058422c816722a1259e35786bf2329258ea2691ae92c325844b1929508664a0a4b1c43d086e49fa4b0d28924f61124945495d8d0604a4039867522f924fe49f8a6f06b6297a4a4c0731287191c4eb46718296257219dc2050676381a2c2c6710b0924ee4298b2c926b36ac33b8b4e926340dc35b9032925b278463a4913920e35ea2e9c5d31a69243621f8a5688f349849358479217d24264ec81351721241e62786871acd174e2e98c3c8a2313d49878510876b0ec41da4905997a047459a490186f2235a467c157006a1bec27a85ad0b3250743bf857f091212ac39a8305084213aa1a5c36f069517ee2cc85fa90f31c2c92c486f86f21dca3dfc7a51ac11ea63d28d0a8f271e5c6cb4469823611a2358c7a518e51a8e27183468a770bd429d83a88d370f441ad869a8c8b307c6118797184916ce19e8c0c8b0f03fc5fe817e8a7b135c7ba4087856a021c209c2b5082606745b544138a7a0ad463a82b5148a0ad42c3841305222b9c3e786430776027c62c8dcf0636168e1c287be8a7b14f42c3c2bb056a2f022a3d06d02d242fa29ec19d08260ad41488a4504d2316457384cd2579144e2e68d2c88270ad41608c6e82b7475c934815b23190e8e351816b02d23f921d0c5870a8d0a9e3aa809f1651095620982550c9a21e212ac5a31af50686567864b164d033e4828b550c962e52034c9c31725019e56a82a71645017e0be817b056a033c012806900d6017c0339225013a0f7c1d18287009a190c2b58179283a068412a8645009a190c45d86d3000e04b424b4255809a190ca66406787be0e8c15a817d02f6033c0128069050e017c0358067009a190c1c985730af205e48d4862b04aa21bc0e0812503421f3c358836f06f60e84289853d25b24b4a289c0b3009a190c1d092d90e2a013432183a10ae615ac2bc81790b7a005c28984e30d7204b464a8b8b0b662c5a358c39326390e8627386d280030e84000830a8cc708442a644cb86ae0b1c37888ce871302842c884d707110a6e14e829a895f12bc1b38365099512be3d483610f2602142578367120106fe33189910d621b0494d4019803206fa284c0190a11240e00c8cf08de700643794901803229aa468c019150d1eae00c87aa8f5b00643d645538032154a45bc019186122ce00c8afe912f006463c48938032335a43ec019199d204600c8ce08fd700645c447b180322dea3d4c0191a551e7600c8bca8f27006465a478180322f5a334c0191809172600c8bfa8ab300645a1454180322c82291c01913f913fe00c8cda895f) (ReplayFast.packedGroup 6 0x206c0fb8c3503da02d45ee90650546146429e838702d626e20f6c19d253a31fc919849b101a1ba416280370a7e30646698d0506a6052c0f641f7801a0674532929d18fe0c4c3f787dd01421624683869308562f7405d92330dd200dc29f8cd316ae34120eac1d5001a357a0ead29d1632354c0d18d4119322a0c2c48777054a1b6405d8b57078d070e6468cb71a7d068e0d18b18834f1aac6a041a3834635640d38d63001a357c16d8577253a32641db81191eaa4a146348d0b17e6190c1508a83013e05fc42183b4834f35640d38d0b03aa32642bb819d171e070c54141d58aee3bf43f487f5033a2e3c0ea8a82834f164c1df8785034635642bb8a830f3e357c0d38c9902320d8477e87e90fde1fb43fa886d1066486429f8b8f0b5e1aac6a48d410992028423f8d650f0e1ebc17841a78f3e357c16d85930ef205c42bb8595034e35242d785a70d56350473084670fd220fc2778a5c83df1a3c01a41eb833a15da0f4c19d171d07564658d48838704dc2d489cd188e24643fb87df0386358c44682da8387273462383db06ea23ec9298bf302260aec11241a7971e069c1d883d50aee00346b181ad1a82165c355856f1a9231143fb87df093e23ec04b82e517e5069e1d883d50aee069c6af84e71a8206b66de8d48834f0f5415282111a92373c3cf809f1ac60cac5f941a3857e358208bc69917e5032e2b29456819316b41ae4055884e17642eb81a280a30c1c4af8a0c801b1e1435081a7004e253c3c286a1034e009c94e859900a21f5c02a800d0c261c3c3e2850f0d9613dc27c88870a2a3ebc092803d040d01563c286a1034e009c2cc868c801b1e1435081a7004e4a7400680510fae196433284b100aa20942a1811e80ab01443b6400d8f0a1a840d3802700a21f5c3328659253a03243b688250252003402a84e90d2e1b5a02ac11f233a267416d4051834e1e143508027253a03248fa800d0e0604a402881f703f61b3c36b866b27ce02d409684b1055e0752028c7850d42069c01380c9253a1c0c094876b0dea1c048fa800d00a2045c04d86cd0d9e07a427384e9040607f405a81ad008e067c404813300aa3b6c09684b080a31e1435081a7004e0034064876b0b324a7438181290dea47d43bf87430bae18a40cf81790b5e1aac2de80b509d2068c0f581c300fe002c238857f0a4e014406582af0c5e15240f3c647163a027c5fb40cba0ca416c835907320be11340654051816a01cc258815d0a921e5483e908100a2421a0e1c7850d42009c2cc85af0bae1dfc48e86df23ea05e43148609025206b440481950a4e272c2bf847101260ea43c5805500e612c403b80b50a92070c80690391fc23f44137881483874db48148fcb2056191c1074055838602d4157906520de41ac82f904100aa41b20e1c1e708b2113c8c141ad825206b40e1897303cf3fbc2268fec838701cc03b815d20023fec0289004835b02d409482af13c1068e2148013002a1402064c39b035a032400688a703461e1435081a7004e1dd43b99335253a47d436581170c4a06da0d6c7850d42069c4a78026819303240d187850d42069c013819f253a16bc27484e723ea16640068773266a1dd43968701022e026c97b83910c8215d417681ad041207440048c5b264e09e20d6c129016a40fc4c381ad133a0abc832906f20d6417c820854700ab17dc02a41ad816a01cc258894302d242dc22690bc8193068c3c286a1034e009c0cf929d0b3216bc27491f50192261c3b993350eea221c0db86cb25ee0e3430c819a8193068c3c286a1034e009c94e812909ce47d4274800d0ee64cd48ce8887025a03241d188c904f1068e3c286a1034e068c01341a786e6069c3328659035a1dca0d3c1c323ea21040d341c3801a070c91786cd09ce069a0e1c1c303ce4bdc2cc832083cf07bc0f383010e020e3c1c68373013606b46fe41ef801a07bc2cc840b034d07bea0e81a7001a4bdc1c886410ade0eac1c6838f283a07a436684bb038631a438284e9056e0dcc3b98731256e047c1488129033e102406d819b03de09e403a83250a8612c2192c99d16320abc2c3853f14f109e609480b5065a04b425882af20be410413c9066861b413c28f904283cf1bd42f885650f19070e367800d8f0a1a840f38027001a199432c81ad038500360f3800d06421b4a156c37302a1079e00681a38b3216f42d7894f033d03266698139023d003636287850d42003401384e723ea13a400382af0b324bdc1c68c69061a1f3c15684a30d92032484988f7292e16b4037819b033d03260d18129133a01cc32389c51595003618687010d8a31a425186c90efe3d84192859909ce47d427492f7000e0e4c157833306e61dcc0db8731035a079c31f812d00fe003437080c88667424c47b8b57033d0abe24b93b483470abc0d143258d923d840d3430d8d8a0c0694c87d7034d0ab6380877a842308443cf8d628423084415286a107d21efc94e8c99075a0d841ff811f09d6061a0e9c29f013e0f1c1da418f83f611940c741bb88e218fc180418f83f60c349f385770376063c2d881d30a6615942de41d3831e06ec2d88b1903a604c41a9871f064a0ab441b87df0b7a16042cc859510ae0ccc1ba83790e550cce2588e5d192d0c961998cd2831f2c64199806d0376074c09883250e3e14bc2bb8cd306a60ab441b883b0fbe)) (q (ReplayFast.packedGroup 6 0x22fc04285cd0552252c103859b09ea0744022851680331a84013854d010a10c44a5859b003210c43c28117129502c635080270f0a02c415b803101aa10c414b81c70e7626a4a2a822706ea252c9498292852f03541f38867117e287c1cf839104025154113830b0552252c149c4f50599089e2a6808506f9071e0188f47003102c6058803101760f9c0bc8663033a15ec16f8ddb127e071c1b3835f19862f4c664822715f5071e0e389cf1619071e03b81c71a6e346c5f28227813e23ec5fe88e8838f0d6c49e8bd9053e389208bc4f50b6214cc7a5850e816323942a680b1017a0adc01880d508625134485811707fa03cc85e843d2171045e91b9239086648d2086cab9156e1e6c53940b1856e02f421880b127ce082a05ec4e70cc502c6187890d022e4992018c0310162067400cc431003102c6018843107ce05e415b80bd095e15ec49f82df016102f60188431056e219c08f80bd0a9a139c39d83a712c102f60188431056e0f9c0bc80bd06fa0b7c04280b18b5e139c0cd897102a602bc05840bd806210c415b886707ce02f42d784e70336186414b40bd8d4203c2018c2b705b6272c1f38ecd029210c442284730cc60674273810d127e02f4a4d807f289a178c01f84990cd6036414983110dfe0b142da82af08020ff41138031216d02f61f38ecd029210c442280bc821b0f9c7668663029210c442280bd07ce3b340988663033a0524218884505b6139c086857b1bb6272c03f944d038e1264374941b0c860abc4b082bf0ea20fac26380e7165a390c6c9410d88620a5ca26810d05df26b407680f32095043691c90a701ce043214bc55b052d0bb61ab8e2085b70b6c1be82e5833a198a16dc5b10d5600b2162ca290a96289205ec4e7017900c62ff84330892434c923822700610afe07280ed21a2436421b90c8855f288489b913d086e450214bd239201e10fc91b429392ba0c147a584a4846701bc208421188f242dc23b90ba840b117c05e8088825b04b404441ef880e02220f5c687010d07a604888f483870df4102411788ae10fc93340898112045c68541a382962d5c2f386f91ed5045e2bb819d150615dc0f581c3022e47d419581ef0345045e58c8117171e15dc0f587cf0c8608445f983bb013e51e446385550526205a0e1c1eb03d2045c58c84b11cca093414b81c2842307ac0f4811716320844258824d04660a5e1958bed196e2f12108c1eb03d22c64108823302323262119c1170aee2c64732824d187e00845f4421183d6068c2bb87cf0c861dfc2d6815709121204209804c83d707ac0f48c9883d72c6408b8efd1ac507a60f48117163207ac5418d53023611f47328bf3065635020f5c1e91632045c6b1877d1aa507a658c811703d2044c72e888d1ac507a60d183510aed027604e83f91b1637c40718fb0822f15dc08b85990466255c44689b0835b0a74211411783d2358408b829703d606b43f7886d0fd21fd42bb81a3171e32640ab84e7150608446a484c919a61f245f9880f188d0a5e6a981e90a96358213cc713041d07a60f4851b0345089615d81c122b907a611281e90aed08963f487f5016624cc1128cd2846732640d6c1a30aee06b466987e90fea06741128b8e8423314c6a441ad926606b20f7c4eb02ad06b66b08577033a2e3c6a481ad16320edc3f688330fd21fd42bb8d5f15061e5c08c836512b2358c1c181ee835b2c641db87ed106615dc1088233034616b40ce86ab023224cc6b086ed06ca2a0c6a082ef070606b45c74233842210146b14211842208cc0068d628467084466982c716320edc16e87ed106615dc6b08359103a08cc25881ef1aa108ce6b0821119a615dc3f688331632185c2a286e9006a12946ab42118422334c2bb87e90fea06741198d3d1702314c53a42338e46068a108cb1919a61fb441986170f0e15dc3f7886d0fd21fd40ce8211044b121c9b142119632282c5c181d3814235920e7cd9f290d045e08b8d5e834f13d492a41178f2e358a044c1170d4202242bb83e925ca068c6238a830b5a0f4c3d4879f1ac60d1c94e8c991a9213ac062832b17e60a5c41082331631045e6af8577034616b43558d411506022462382991632323c05087ef0fba3a746a4408981120624a3440899632073c6b181a3171e0224541879b1ac2045c1ad815f19a5045e47d87df10921fbc40d829f0aee068c2d68221022e1e7c1c28d5f0e4e069a0e7c577171e0224541829f0b322c640e78d5f001a35841b381d319320f2497b864303aa376c6a041d58f760e141de41d3813e0a7c0d183af0aee04641da836302fe0f1c6a987ef16ae055c3ee8474839f02242bb8b8f15062c640d187bf253a32640af81d2811302245c78a8317e6073c6af879f04220cac6b141cf9a9215dc0d185ad07d22fcc8fa872b0d56350454180c3188a16ac23384c30ff61ef446d84b50d0a105479d89e481132a0c5f98b190aee16bc1f481a303aa1cac6b185930f3e357c3558d491a82323c05087ef0fda21b441989390c861e1c0e78c990c2e022466987c11aa5073e0e782d312a902266b184d3011107562bb91f507960cac6af92310f7e1c0c0ea40898112334a107c75b0ec61d3c94f41f783ee1d143ac919883ef465c3a6919e83db00344a241d596324a74006819d096204a40ea8d0718fe340c67f8a65076e162418980a10fde) (q (ReplayFast.packedGroup 6 0x40a4223903688f302242039280842310bc094893722f906861ad867682a711e40a9821080cf019c56d864d03410ebe1d883af15b5145e59c81190a1332b408d8af6807700ec56d42c5858a2c32280c1010daa05921b6c36d0e163c4a13cc279264d13fe26a86d289ef135436844838b22202c8748482879b0ac41ef8213078626da021c179079a010a22ac3c318d9114e22a844708a513a61c6944e89cb451c35e914289c30af405a44db818a213a057c36f03c202ba26ac4e90cc5133e0878e3287ef003436b8775118222ec3488e27266a07cc1fb8f7c883b44f428f9100856740ec223902c83d33f2c2058fcc839b073489a8447227d0736205842722710266826844720a501c603890d30816432a038c427088e431a035d0c9088e436202ec6fd0059016e213840b2505015e2ca84f5242207a42bf402f9f1a00ba008c0570022118202bc011200e05848d1816722aa041c0b591f700ae481429883370c9d015e3a7802f8022401c0178161234500be8ff8011200e47e4017805b26d200ac9b6889f2406455443b80990a060044803944300ad016e0089007080e118430693552409015e0b591f680233e34272805723f2016c845845d23fe0044308860d23ce48140fd935509ee47da008c4e523fe00449b6936922aa228c442844d0a061414a0281292406468c181937e80b747e402b809509ca47fc6a28877113e136a008c05700b647dc02e91a3031e479c28d800300e200448fd861500d64802008c54500ae146c001809523f20044845807123f601ac27091fe80e3015c272841508b900462a2805d2346015c28d8003002245549b691fe80bb139428f91fb294a015c28d886a80b7015c28d8003012a139402d91fb00d647fc8fc920105661da40b4860b00e245548458011234621d4a52405b80ae146c26a800280af139422d91fb099e47dc0b4915500ae147428f81cd240a4efc8d1405789ca47fc26791f70ed247e422d91fb0c1e4da427291ff08b647ec307889d26f2107402d805d00ae468c8f3910d2662078440444cf89fe4554272845b23f6133c0e68f8d09ca116c8fd81fb23ce01748ff860f083a2194452936923f1073628d851f039913fe27291ff08b647ec30791f910a221dc44f8f8d26d1133e272845b23f6133c18b91ff0c1e07ec8f3805d26a210720e6c1cd2345133e28e851f099e481227bc163234512062d6848089cb47fc22391f889c30acc03844db8d7a112a26ac51f268e468a268c0cb0355133e19b91a28993130c2608ab2898f1e9468a44c5a3ae1adc8ee44bd887e2aca25cc4e9030d11a62348a42896b06742a64469947227c45208a3508d22862258c22b2352226a257c13913b203145af44a3951e28b45018a4510be2ae224bc163208512561bd836f19f1124e3ba877308fa1b42053c0a710821752246c6d70eea22ec31c847d0ee5122e30f91ac890f138c9b24483814a194c241447d8db6187223dc4370746347a23ac3b1054a14f222fc0a10186130c07c87d90fb61fd43ef84599046256222bd0810a3e434a22ad2430816491a229c427247d114633f8255054e42c2218c43109c1113e2189494889b10c42a9441d88621072225c4310c6902262278088889311440444447889a0222220c4d1011110fe2638088887b1314044443b897a022221bc551011110d626d80888867112c044442b88920222214c5430111109e2208088884710f4044441788760222209c4370111102e21a8088881310cc044440788b20222202c45701111006229808887ff16ac51942a78eaa0a9a166c74305990ace9b0887a8213184408441b5856606d20bac2b702e90ff627285be844b0dd4112430b87820c2a174c57d05d10fae15e852087c730cc41a4001872a0002016c5fb00590f5e94e802c84c30f5c13042eb87a20baa048c09110fd0f866be879b1afd0f4ea188292878f00544f343bd84561c721d3c4470111094e2d5825287471524044438b87b204d41d1855507150e8e01b8749064d0e7e97b88130f190e6e08f941d01650e4e394892a870f084c1e183df07510c4e1898ab281c70e1c1c986a51f2e40dc07190de872740e48a380e321c10e1e4d286a90d66452407190e686bf0d7c3d3846086bf041c1af436386e632a21afc03d04862404092435d820e0d741bd8ca111ae090a1aec461020e4d54037877306e206740a64359825212944f5407780ee0222199c4b901110c96245848080d3033c0344321a38a058480f42a7854e3002189ca990d0e291210bc9bf042e284a187d0ef02ba43f2183c4291db60b6e00a8009024a0abe157816307450b363588c3c844f089c58842c58236347a15fc86318e50abe1d1815d02c23faa14bcff102ba400a149c45508ca022213ec4cf0111089e08d8d22838f1e945a6415388f6300a08bc1d915f103c60b1900281ab035435f89fc81ab46fc35491ba8163105c04440af87c60a1c1448219245a09f2042c3911da900ee08c811b179100c62a2853f1a3d009e1d38aa880331a8417280190b5e03c200cc031010a19bc00c808909ca02bc1f391a9004e4c1c0cd803b08bd02be15b88c08063021424684930cce006404481790b620adc27288c10062245a042c0190112139445c40318d4e3d0a013c97102a602ba00cc8e50d42009c3c2854d056e00c421883e7016200649f3891f10ce) (ReplayFast.packedGroup 6 0x198a135c26b0cc517563098662830f061c33145c9919e198a2e2c6a30cc50d1e1a386628937126c33140218042198a2e1c7c30cc517063da8662879f0f3c3314305860a198a252c4a50cc5001e0038662806b00d433145bf8d56198a2dec7cf0cc516ee91986628b7347d433145b78ebe198a2dad3010cc516b62d686628b2b165433145af8b5e198a271c4e30cc516c62de86628b3f16ec331459d8b72198a2ccc5990cc5165e2cb86628aa7101c223901082af055c33141cb8396198a26fd1d523b64704379910885170a1414592d709bd15363bf810c8a87472c8e8841323ad14468c1815d2399104603284108a0710a408f426d84da2dfa13ec55304fa2a3a27ec46102590c5601c831485df1c2c6f34173877e1de41ab82c702e63bf2073c2ef01cd03b680280ed01e6442471b908689cf0834103876b131112d64d18bac890b46e435e91ba888b01dc2e043e19d26127a1d5c3ab02fd0dc627e81aa86db0f2c91892f711da1b6c495427d84fa154c5594359812a10041d3921682fb05f40bd802485930f8468a41ef83de0b24193c54b15450b262a684b5142e013c0ab82538a8a2aa20f7c0a7156d06761b888d6814f094c1b880a71eaa07bc5598a8f0b222ae41df8649033a2aa4789836d0dd2294c0dcc8d30f11067654781ef1566029c7aa854d04a62ae4324819d142e0dc42c885a9026e0c9c3d98a4507b60b2492981b914a50c9e05a867f054e151c2aa835d0851029e0538a6312662aa4140c53f1545094e0538a6283df029c2a682c103de094c24981db064d094e0f780a704a60a04193c3a314b50a062a682c11082067414086d30d9e02140288006850307bc420800d13de1c92129c1ef05820034053854d1176190c1298371108227bc3ba425394b6291c1398a6083df1534160800d014e16540f783cf09aa22ec2b68801222a210453141ef8a9a0a040ce800d014e2a3c392870703de094c50a8a0f1412119c21d884109062812129c2c1009e07a20f7c00d06e2094c50440a7814e12d454781ef05030ddc46b41ef942e15342ca83170b220f6409a8a530b6e00dc1938aa90dd21c7c95983590f85029e551811b090a0ddc28183170a9a2a3c4e68281014e02d424981ef088a1d54832444591e21112249c2c106ee254c24644458582515409e8445262a53043b74281890a0f5c4e68a4506ee0f042818a8f15660c8c11282bb03821c24140898c86470c8c5164485951e164452989d5006d0cfe1e187b307f60b0406f42e191e251520f4c801092506ee3d28ab282ef1e5c55940af8c8e2fd404f8b1a809f0b044e084e7010a05dc05d8979015e013c0c582a7000d062e1708289072207ec4bd404f9382139c05780b5010a05dc4bc83df0176135403b82c10b7216ec21483a3009e004c0dd818b000e0a249f381e8831726cc072831f03ce37bc99d404f9382139c26a80af02ee02ec1608085074610a42dd85b9009e25e40c4884503160c7c0f385112421062e16084d5000e170a057c9c109ce02140bb8979017613542cf862b131616fa027c2c1138202140bb80c309ce06244938269165e013c05080ae82ef13544e084e7010a01dc0c484bb02ee062c07c87d90fea098419f8485009f013c3d9448585822704273808509aa01dc25d818b01f21f643fa8261067e05dc057c007015d09861ec8914831705dc4e084e7012e167c15341778582062c2a1848509aa021403b81890976098407c87d90fb61fd43ef859d093e05dc63a459d90c22b9a130c9c10316150c27388e3054d062e26a89c109ce021403b84bb07b204d40c587f70ff61f7c3ee80fd01f210dc2cd82a713a2029c2ce8b4f15ce2be43bc82608b3b02846bf8efd193d166e8fa800d10b109861dc82608a8713544e084e7010a01dc19fcb0319b2117c66f408589aa1674042843704a6003455b40858312021406e89c1067e139c05a859b0b620dbc2a1816b209516c60c4808501ba270419f84e7016a166c26a836f0b6a150c82581690b62125a2a1c36f010a062426a85428b6b27041b78189010a037419f84e7016a166c26a8fbf0a8710a42a18ca9155102164e0833f0b36001c16080af0b3a270419f84e7016a166c00382c10312135404280750b6a170e2bb82888b6b01d47c99329101204944f0408587be166c19f89c1000e0b040c484d50b6a271c75182e103f602122dac25f13820cfc27380b50b360b041f484d50d423f1c1558437105a222c3d6459d93820cfc273859b09aa273405a818901ba0dd42ce904b02d605a424b8fbf0b63526c820459d831209a219fc9c10b6216d419f859c8b7f0b0426a8845025916d627384d5131516c61e182c10b61166e16080970b360f0c2d8c9d30b39167e1e1818912f61edc36283cc8b3b27048fa88e304a72a645298a031572094c531459b9382139c153417382e61fa2052ca8d140202945154261858e0d5c130457d8b3217f22bbd3e7025915d6109891f050915962a280b28443027c1108f068abb1e7c67e455b875a1f943f388311096196a2acc6491565039e853923901ce44822aad08302c642fa2a9c435088235ea2a8c67501820e822a4c6491ad9150e21b82168a7b3f8c044913a8a6708ac9ba44e989d23b52297c797152910ce8eb84332399148e9aa9473069109b61368bb28a432f344468c0a8a3b234457b447988f2))))) (q (q (q (ReplayFast.packedGroup 6 0x21541bc844b113e4ccc447829f085e419482f90710c2200aa08ac2f30251036e82e815d20e9010e001804301b504262d7819e81b71dcc26a829312d6080c460408f80061354404808f139625aa047c80909aa023c9aa845c811f135406587730eda072c210829301b6023c30082b709fd036e976819e811f13540c786250ad6055c2f8800d07ce023c38d82b700fa177c27f828502660854340408f83e60bf417a8df88007000c26a845d011e187c34b84f6811f135400186971309010e26a8874800700343a184d50d421dcc99a80430c4a16c40598e270e824fd444385af12a2188c0f4815101ba07fc0018269083a023c06d851f227e447c2f9810881b7147c895408fa1fe441c881811521f1010e3b984d50b2e1174311898509c2159c3b984d50b2a165c22e93550c462614160819f0eea25ac2b1856900863b341cc932b072e0a4c03281ff0a5a1ba403e82bd004a507c09482dd054e023c85d816320fd023e00682c1054e1a8404786430d8e036c24b892f06b6141c7218b0281b7412c860909d094e09bc62c408f811e054c15390bd213a423485b86110bc9023e047855502c641f4840907708ee18442f29074811f06941ad891a80870b040cf84d508ba1dcc9aa829300ca07fc00687430d4225f4a1380db032e0af4121808f00860b740ad85ff037a25fc8bc41bd8896227c43b9333037a41746a29158837b21540de415b82b6025422588550be6444a2ffc1690b66112c44f887702ba21448e145b382ba47122a1c7d30d16361220bcae516d22904626845f18ad10068e9844723910e9e3468417074e431a035c06b08020e9c865452f8b5a1c8228bc77326aa13f2284d4c10bfd130e261810c800f02f4028800680bb01742fd44c9897a364428484bd899212f454745099532135c6b344c18a12132428b84d7152e27e43cf84c1014e14ba28bc50909923642284cd7b151e13346b340598c1a18b49c380588a0316bc0cd4423920a10cc3cf842e8813150c20484232391126621d8d6708822a62215c4c50d664762204c42b0812474a236c1d912ca045a224c9050866192c01d44338a120b7408e8516884719642a142a99ff6111c80042478526138c04484fd06a2091c25284f50b2a16b42118489078e0aa2212c2c30352154a154c35109fa4c9c31185c30e3a011425282a90b7a4f9c0cf81a306fa0822211c57f0efe0aa41e39326848f129437f84f50b2a2974090894d024616b427180bd133e13f49f38405011215fc3c186a713860b9412384250a024c3c2e140898846101c0448f66884737fc2238df4880b11ac236809b084a0092011c0a70045100e3438ae686b3465435f917280b7016c32742b393ee054416a9220851319542198449080a472a118c4090856491a116c4031b9103462178905054200ea051c0a7140501fe5518c691375016e02d8423085645fa02dd18b0812460a029c05300fe016c945407f884e111c93d405380a6101c044928280a70acc34c83a300ca18e4a26807f28aa002c01f86a30d6205740b48693040607ec36b86ab12c6014c06880a306b2061c11886d30b65028e3c786cf0ce62acc6bd80a31811034624c80bd292e48b41448673156636046048c5d018a08b406846ab8d320194a2a86b102ba1b5c29381690d26080c03f800b0b5a190c355804d0d921dfc2cc857f0b62122417346d7a3c2111c8e746c980ca515435881690d2618e436446938d26111c93946c9874619e41bc8b3b023232ba358d199088e461a355c065289a1a8c34c8639086e0e8c35586c927ce1ac2364c37b1b511ac6032813d05820aec28994aa8d574bb454f8b370142027c6b6832b18151a8e8728447219d1a66a1882b28d27498c0b18169239e526c8c346378c6e4922348c4f502151a36868840b21910ae615c8daa8cf310dc1d1822f08f519ce34686730cf11a363468673249d1a3633986af253519e635f86a924ad19ce35286b90d664942054c599015115d69f385748cdf192468a466d8b324bda334cd950ccf15146c446658f3e365a331c67d0cf208fc344465ba482490c211923e8c9f193c8c646598846473232acfff1ff610ac8004637a48a104c920461d8c3a18da2a9c5532486022480a464fa312104c8c04641921e0e34517443b887e10ec54746398b5a16544cf461d8c3a102c92f461d882a104c30e46378c6e499a2edc5db156518de223925a8c2b18546bd46138ace16c2307c6130802183a309c613082e0e9c93c46138c2649f230ac6151afd18d631a840b088e462a31ad183084e45fa314cbe3013e2c2a312c5ad0b611876213925a8c2f1d9c6c546158f3e3452309c40b250d183e213844724ed008e01189ec897b13346bd443d887a12f222cc1d310d221c43fa87f308b113062608a8f1af6133468644c18c1e2acc2608a668c1f135c2618d18834f16b40d345fd8b5a17f2305c34702b1182630092fc8bff082410682b70a5917f62cb85b0834f16540d3437186e2198a1b6c36d0cc5124e24986628b37166c331457d8afa198a2fdd2f90cc517de958866289a3134433144b98972198a246c48d0cc506ae0d58662890f121c33145c78b8e198a240c4810cc5015e02b866287ef0fdc331435d86ba198a1a8c3510cc517d643c86628be31c8c33145eda5f6198a2f3d2310cc5178e2fa86628197032c33140c98192) (ReplayFast.packedGroup 6 0xf4c307412d91e20692092c5af0bc503c61eb8128817b02f41908407088e406205ec0bd088e16cc05e84470c3a0194a2a9178817b470c0ae917528aa019430e40a585ca054204cc39912dd0216078902080ab263c69a402989d6001e26a8029000e01dc006c3a31545001e2cf808509ea143c0038055010a1f0426a80bd02f216bc01480750b3e0264006837909ea1bdc383876b128e3dac0e5949703260654338932702ea029427386cf0482237a052c0bd09aa00a403b8291057a128a04cc4f5266a1dcc3ba872d1dee265ca57851704c606ac2848350810b001c172809880ab001c17284d5005201dc03a85af09fa015404285ef1db604340cd888d07ca0df4183408580aa1354014807509fa4f9c00382e500ee12941a8810d034616e40d78f1a80ab1354014807509fa4f9c00382e5017a01dc2a6859f0b5e05e402a810d0b720294037814b264e17642e68085073e0f24365837d0fe1029600382e509aa02f401480770a9a01d427e859f0b5e05e402a810d014a4f9c29b84fb010a0f244b4812906fa0aba042c4d5005201dc00382e500ea167c27e810d27ce4bdc3c8857d0d9652041658084814b167c00385af02f2135429586d50df2188c174838d033502162bb820a805302f426a80290d960b04042898b04060af40528125060217ec09694ab286218e4a404125814a13540c594310c7219e2052c4d5017a262c3b9903f017a1354092408589aa02f4014808509c20772042c2bd054d013e05281b50c8e027c59340298052021427e4029810a013c0d984d5017a262c214811f0c7206e41f585b9000e16bc22983ed0c3a08040fd82570d8a197433c8f3b0052026a0dcc3a3160e343c53480a100e106d6052864717fd06ce042818b89aa02f44c58124825b06d40384125854e01c2042c59f009e001c2d78179017a1354042898b295650c431c89110f1e17642e685d7001600fc01e86cf08e204942bf852703660e341cc825b11be00343c8871905ba04b405e818a83671354a1880070b5e02f4488800b2956175c2388179131600fc3c786cf024a15fc293803d0b9a176431c93e70336261c320828711be0e4400687910e320b74096818b854e26ba096c00d09aa10dc1d1847b0a420a7c54f4125817a1dfc1ca83a504b6237a042c4d527ce167c02780070b5e05e405e81bd086e10a408f80850366186c0c58527029215fc99382e70bb2002c04681dd0b3606e43b6812d06a21c2c09241b9821a0b240508b4c831716bc0cd83e7031506ce0038179017a1354311852b264e06cc00994630d9d062e214811f074610dc2a985af0a6e3dac27d812d08f6317c14c8a9e825b00343b6820710de3e8a042c4d50852047c1d184370aa64f9c0038193117e1be42ec85cd1ed6348c5518da9053e07b45038c0e809f0b94003c0bd09aa02140cf82c1009e06e403b812d138e262c0c586c5003e001a096c3df03d215d409641e9816a01440eecfd1088e3f2a0dece01088e37da0d9c0bd09aa525c009882a8133047c26a8428810b02640d98085033d06ce0cf80bd013207bc4f641a5a61e14ba04cc983033e13540dc80dd036602640dc804f0366037405e81a516c6028455e41a5809e06920dcc19f009e285a0dac0bd054d06ce26a80bd00ee03744c584d51fba111c7f041a589aa01dc0d281b31f7e414c826878f0826413a0d9c0bd036906960d280bd036606d65cb80a1158906ce26a9057057a4124133904727ce414c82784132099069605e8051016a067c1608827209106866d58da50f3e348a0c7c92d0f3e0ecc6c88c6f09b60fba0adc4290165016602c871a82a7176439e839280b34f9c2f585cd0c024c9c23c806f0ffe0aa414b84230d4a3fbc7f980591fcd04fe26c81190ee1040e68e8be7162234d412e8d1481e7289c46f8ed10e6d020e59b8d1f1b4e302c6b6808318bd03265348a8f145a11a4550808313f5023e2c981b8807343d40b49132802344c40b490f28007000c26a83730ee632a4397896a800713540018011007217c431281570b02023c064864309fe280c531829102ae00340798a7115420f440d040f3852217c454783bf093e194c3ef884901b60af450e40db87a22f0a064c00314c600340018ab909aa00e431285810022000c2f88157011e280c72186e90eea29cc26a803902ae000c55184d306f2294a047c00d0582124c05384ff00e627cc50089f513f6190c1dc84ca80872ecc2d58d968073000c00684d5007216bc1358281016500e60088003001a02cc55c8a63142e04fc3fb8e2f14050046001800d1572004401c84d50b5e16c413582e5000600345398a0314c62a8c1e8835b0a7e134c33b80b314a60a4416984ff09ee278c0ee840f133100e6001819f1132028a015c5930b1e2ca2008c2a70be216fc1fe85af033e0b0424683f107ea040a001c4d50526000c15b8011011e135402185f1000616b41c981b5016a032428d874309fe13dc1fb81b30ed617ac30182a72196425487180390a0a1134441844e8023023c26a80430be2000c2d68393036a189405a856b0ad2055c15b84ff09ee0fdc0d986030056004404a940901e6411406d827f05060452015c4d50006023c02185f10b5a0e4c0da82b707ee0a9c0fd837b09aa03243b584f70be216b41c981b50c4a02d42b5856902ae1d0c350819f07ce3b3413f8115135e)) (q (ReplayFast.packedGroup 6 0x4fc8bb85bf00c5019600386cc80c7130c1644059800e0a4a02ad17302ba46fa023d18d02ba475a01dc29306e60dec01d8109068d00ee03a800900061d0c02a80b3008e0dec4dd80f3007609ac2d781fb098209b48eb91b50c220804101809504c646e467b822f06d6364201dc009000600ea02ac009000607740ab81fb098200ac1bd80750012000c3a189bb0342005408d80a11cca1fbc3ee80ff01f20de40949181231a018c8b340478012000c05982390b5e0b94135803b8a7e0682004c0090c1e002401d820306f610a408f86390746001c2298aa31b4a0a94691403b801213f200acb1104a22d22004c2cb0b5a0dec0048015007618e4032944d0bda01ac1a3819b001a02841d18b3a8077002414940158b5a184c004c5ad000e13ac0a9837306f20dec00482030c72080481f94ab00ca1e3c06694550eda173438d877f0656001400a80d112ce00be13e8ab2802b005403989af0076027c08b4015a2d6111c8b7400580ca51543c78639118a001c275859708e616b429388090afe276c24481a90ce600bc482917322de41840029170801316b400384eb0b2e0dec0cf88c502a60dcc1bc8353001204c42c186d500de149c404819502861ba4a4b93270b9a00542ea89bb00ee011c1f18055091206f42bf4055800e26ec03b84bb08f2016470485d30d4a01540c7405980ee001c27585ad0b2e4f9c2bf8325080a038c1a88425197a044c6c6816d0522156c69a404780ee01bc99394970b5a001c275819502624f9c422828f261a0a441d28513064a038c1a88cbd022605b43f2855b0fbe2c2c1268be2802b0dec2d6800709d6165c46293e702a60de40e2871b051e1dfc1c888f30afd002600384eb0b5a0dec0cf93e706f200543b6861b0a6e170c28581c50bba0f9c0048501292e02ec02c80470aa6081c0688a2313c201fc55986290746031a03fc0d502c225d2023c37b052207f4023849108f2001c14083a300fd0a0600384bb00ee0a5c07e86a50fb61f7c14041c5800e0dec06f842500b31db400384eb0b5a054c1bc837b0e860cac4dd807700b100562d6800709d6165c1bd819f118a054c3b5872d0df24c9c1708ecd002a0024244840507ce181c0e2842485c314ac0cf839d1d990b4e275829285970dec281416f8d42154c27e89bb0d7e1ae4357807708f205bc81c42a984d208c214cc42d04290a261ce875c804b01f403d8024850f119c25942518f3e2d3a10fc21f04a10a167ed81691fad0a0e34881aa824b0ec4092422f88364cdc25040318a7e151411780308503369469a8e89169109fe6c887a51a3909f660f829f1a6909e621a843d1b1d09be29f8da884b714fc59d4231861e05a40b190ea827b18e430e813d11e208c2082c1f513ba4bb43988104842b096c14884fd042a10a408f80b3078a327430c863502ba1004213840b0a21098627c85c684b713f422982030c3a0854118c1690c69085627e9455078e23c4446815a8417196c1188636836306c46bd8ab301422d220d8c98102ea24840d881c682eb1e9488c4139826e04e43f08b51013e2afa058c007082a082c0ba80b101662aa44c585b9063e0e9a105c415000e08120bac175016302c40d741dd89c617f20bac11f245e02ca092c3bf1a6503ce092819e817f001c20c405b80b60a7433a405b852219d415181dd06de02fc07986ef00b60b945d140f386a612546d38c2118e20b1c65b83df04261fa417288fd074102fe378879719ca317c1ef817305ca2e8202dc38b017d00ae02d802b1af6066c130817505ca0fe410580f3042a1adc13e927102d2058c8c9835f09890856934816902d6058c8c68931042a1312105c19b00b609840ba83f9005635ec35986bd041649ac0b4816b02c6463c81a842b042b0d7ca4d420b8056066c02d82e501e719fc15880f280b7016c54741758056096a02dc02b1af608540cd805b07860b9475480f3805635ec13080dd01be09a448384e480b702d40158d7b18020a8c228402b84c2016c01581570ac900ae0cd826100b60b0436986431afe2ca46b8802b077e1df496a89de80b7016c0018d7c80b705d4130819b058203cc0ab898b00b60dd404c92c505c20b041e083fb072e24949d8841880b72a3c09489d70582106402d861f04dd05d6130829281e7066c130820b040a066c16082610da6082c0ba82e50a66102448488c306de03cc64e420b8f960b0420c861f091610b4172820b05120dbc484426fa95623dca4b862b01d5066e0cd82c884cf450489b84132279066e0cd80030c29098e24286c30d7e475a0cdc6150852066c08f4261800e185413082e5172d09866bf8a8f04c6001c6bd84bb00562ca41338c9f04c2336449388c30ac23002130cefd0fd21fd4493826084cf099c2d58d6684cf0ddc5948a8f04ce06740ed8d710efa1fa43fa85cb010d099e66c88b111ae35c2067c67f016a033c028908284c7001c12dc2151af5095e88186bf21f508566be87971afd07ce22f80c30b5605840c641ef89ae02847498e6483db308c04f8b4c83d327fc6be41dd8a3a1c5c44a8af483732d242018b2e835f06bc2a58545037216546c241b9800e18946c441b5800e165c312846508ba104420c41b38e86019481f8278835f36540d2c1750337000c00385ad02ae066c0a98293295640fc2e6886f03d9066e001818b800e183a0bac003000e) (q (ReplayFast.packedGroup 6 0x42403882a70f660aec082813c82131dcc040903f05a503c699a87751efa2224153855508920422040c7730102467410a408180220b9499a87730eea020475e89c7207e06ac0e680f104d21ecc47740f185ca31040e68f7d139a09a2040c081055e04b429284fc810314c427e4011995200ec04085e3002250c410a401180760b9400880810bc60abc05c815a810300ec0788081000e0d1c001815a81e3230c05a408191860b940088081017219fc15382550aa902e67aa80f0810300ec1728011055e02042de8035068e3d541eb87010092508c14c845b054e04243d1890508ae1aa405c4109a0c6058c82d40b9a10a147c86b4081816619fc153854700d204dc82d816920f50046084803b027e178c0018081017228c446192ed025e1dd40bd810f1e5e171c008877f0b320f1417492148023020433f826904aa004209fc3dd056614cc102800705ca02e42998081027e0cb40978429095104fe06f812f856a07842744109845604240978773068a0822097c12f0c0a1dd2097c8c303a1042616783dd0a4613f205cc22b077a067405c40ef9d520ad44a0406f83b607e4080403b8076029c08485ad0b5e158c03780ef01660e6c59f8db1175248bc10040ef8076029c0378429021216bc2a280ef0582000c27f8bb1169a190c0da84591af903be084803b014e01bc21485450a7e16bc5d68dc51b4a2d244658f550fee371c3ef83bf027e39846bd40a7835e3642037c03b156616b455485450852000c55b403b807616b4554806f156e10a429f8aa3140604247aa8ab90ade15b405383bf0b2604fc17785c11bce1fcc52986430dd22354791406f807616b4129403b8b5a04242d7803b1b122e7c09b80ef05220a8c14e8c0718b20f0c4618ea900de1e646ca40ef807604242d68d89165e16742d78b9f026e03bc0978161033608ac0a881db194a1c7408c916c82c300ec59786a10ade158c2b684c9086a121c98585c1012e143c32186e91c86365c195888d235504be2d68d8901eb14fc6c240ef807616b46c48b2f0b3a16bc5cf86a10ade03bc264843501ea216c3fb87df025e301c195824b1b2e1df46c2412f965e16741dd854281eb04242d68d8907e616bc2b985710ade158c2b68269056214fc6c28487261608f48d582f90a1d03be01d81090b5e2e7c07780c1010d03be01d81090b5a362459785af173e04dc2d08891013e0aec603403b8212133401d80c301ea04bc09b80ef057616b42d7819b01021674891412f8b5a084459f40ef8b5a042401d813701de0a4407a83c3018616bc097829102120f0c2d685af08aa054408485af1d52037412b40f5807616b4084816101ea0a44151829d18222f0446583df139a2b6c3fb843917a21f7c77e8c2481eb00ec26685ad0b5e05940a880f5031e04dc0cdc59d2371063e01d85ad18222cfc67583d902a505960b0803b0186133408481eb0b5a04242d78f610b3a02cc8918137010246e20b0c5ad021205841e280b30a8a00ec2668c23054607ea0b0c0f5021216bc2d680ef025f066c02940f5821200ec06184cd03d500ee07784cd0d4216b408485af01ea097c01d8053038a021c08486a101ea0f7c0c740f58b5e037406f88ad130607c201dc59d007616b42d78ba910ea10a2077c0ef02121c7c97640ef81ea05840fe821111961fec3ee85af021216b407a820702c20f0c0fe8211037a054446587fb0f7a1fdc3ef8137099a16840b28077025e07a419584e3045a46e4077849e83d304242d6819b03d104be0618459014204bc46d42118b5a158c059839b0656080632184591ae905960fe8161040e03d406184cd0b5a168414d845f01f2025c0b280b3065635d20b2c45f02120f0c2d688cb0fee1f7c0de81e9065608b472e8efd022608040b289a107be30a2100c10906ea151465f41fd821205841e18207021216b40cd848e82c303d406184cd0b5a16842b78161167e232c09b87fb0fba2b6c151889114f604ec04b80770b6a2ca20b0c5ad02c20a8c61185451821058610380f50e3e13342d6810903f608040b081fd06de04641b2854504423042100c4cd0b5a0802103c0f50186133408481eb856a07aa100ca11013e34bc1ff813719d507ee2d68db303da07ea0fec5ad17a232c404f81fb826e0ffa0f5c6a1021216bc06e80df03d607c62ce914281eb16b42d780f51751071635081090b5e0f1425a41bd8212066e1ee818f86de05961fd810882c304241ee85ad0b5e1f341e0836902ca1f440f883fa82a70a8c32f413f89c61f4a08bc0070da103d62a28bb081db04a4071c303005903562a2811e81a33f8c0b0910680771dcc2d685af055a167401d8772819b001c1a340b186c2075204ac00719ed01fe32183830d1e0c02029c05300fe1f1c5d4407f8472014e03782c102a21cec1fc91c70ece02c404a805323b601fc6e240b187f2471c3b383f305820ac419f82bf23c9014e2718052812b02d442c908680ff1af48f0406f8e76054404a91db238201bc07a80ec80df1cec0a8809523b6470403f8473019a01bc05891d5212602fa037d1c123b6033435083e90862220405f882f00de097c15540cd95661b048f0409582a21cec8e091e1000e1afc4e4407f82a21cec8e091db23c21b0455980bf15520fa424c806f04be0aac9c988a10a8a112a037d1e1130a037430f84de80d71a0c1088129000e) (ReplayFast.packedGroup 6 0x3415b8117004e001c036819f0326052c0a084ad04660864012846280db015c0f0800d056e13fc1b788c30fe1019601d8027020e00341e7824300b1015e02b8065016601b401d800d079e00c60d2803080cb00ec013806d033e064c02b800d079e069400381dd0c4a2d5c0a18567035e029415e8065016a02fc39c80590406090c01281ff2656087420f869f0d0615ec05190c112da42ea05fc00d000e08ea052c0a5001901b600682c100da0296031842101dd01b601d800d058213fc05f82e500ae009c1e781a5014a08ac1b781db118632746a186830fe212c41c7834500da18840a780d9014603243a387672185032601d800d079e069402b826f0165028e01d800d079e069442c894903ed022601d88bc81070f942804065856e0af47688f1f00c9009e01d8027001a0f3c0d28007068e02cc04182c10061020e0068027000e045c031861f12d5018e006800708b9009e01d800d034a001c0ee84b9019614dc04180270ba21ccc03182bd056e1a044de806480c700ec003800d019614dc01386e30e6618942b5856909a2108425c81dd034a13fc08b80ef1da20e1c0cf83e70a02110c12087d50385009e01d8083001a001c26881af08420774065853709720f3c0d2809b0e72009c27f80ef019e44bc8a2873f0056051c08680c900c6119c08d89a6804f00ec0d2800d000e134421080cb0a6e1ce4041809b03ba12e41e78291057a0b0415b819f0d3e17840328089017625f462d9145024e0a4c34b831100ea009a041c03b000e0034268842103ba032c29b84b9034a177c051873905220af4160819f0bc202ec149869700ea07e417180278056051c08681550dd5003601d85bf01e20b940d28007010602d446180e5001a055c01340e580ae03c404180b511860b946cf862b029a00ac4c5800700ee11047ff80e5047202ca072c0f1010602d446182e50746001c0ab8ba5026a33a2013c02700a5020e01d800704d603c4172800d0106271c00680770746015c003802b08823f3c0508b3a8107020c02b800701d600ac2208117293e082c34680e504cd03c601d8007068e16c42ca83a30193069415c8d2281070b04281803b057a020c2df80b48107001c0ab818b007606bc15b82c1057a0e8c0d28007068e16fc21d80c9010601dc0f381b31f9d03be003898481af000c2db40538006014a068c1af04fd033e00389e28033069400c40cd800e2302060c59514b902e6001873a8147001c400408f8b323bea044c0071d4102060d78d8080e306bc66e4067835e2caa02dc59905ed0086195802080af00ec066404f8c02198a020c5950a1d00e62cb849c804710fc6a340118006004401180390a962d2a01cc0230022000c1728cb70fd21fd4015854b175e07cc6c9402385ba004421980030d0604a46d38d6f1b462ce41b28591004600dc8be836f19cd008e16e84331ade2ce40018da706ca04a401c83890046021c17285508073000c16e82a3053a016c60687b318c1008e05081ef22d2418403a836f05ca137400b401180060044011859300720cf4020802b0c9200dc4618ce280830b743768549045100e62c988570fde21b41dc8003011e00ac37681d31b05008e0088003166e1e5c59a401180221bc408e800305ba1a0c09480232336230c33f40238046004446180668047004400182730056194c46186448023000c008819904e600ac324854b19e500462c586f1023a0ee400184cb06ae0b1c0158c190c92152c5a2400386f6000a007cfe302ce43d2001c03b0022000c172800f004602949e480390bc63af401d85e301ba09ac134800701be010403b83130a7901062ca828512b61c7201cc03b000609ac003801100460294275835d06a1008e01d800f00060b9406e826b000e3d5401185e3007217dc06f845b055e235c01580a304d2073c06881b9014201c201cc0031eaa02cc01d800304d6001c00780df0046178c17280dd1eaa004401580a304d208e48838231115a06e4089885b282e3992011c02300061dd438584f50c720b6c297402380063d540ad400f85ca0044007932910123e4c01d805f0f66000c00892ed0eea0ad44e686db051206dc02b8886801f00ec001859500224bb43ba82b501de1b6c77b8a6d08fa34a46e940038022003c00193350082008c1ef82b5139a026421c81c91012173c1454023810200ec3b980410046003c2f1800300220b949aa874309ba3e6c06f8039062606e448980a1209e410482992bb2099010601182e5008203740408230808300ec0278041001e008c157807d0eea178c00183df056a273421c828d01e102061728268809f008c17287b301ba0aa2020c03b00460b9400785e3016a0d043d982a8804700ec3b98775001e178c008812911e201041728309139a4eb47038209010e0aec03e82430216035c01d835d05ca02e42f18003010202cc9848023009e00aa011c2e50046176c06084af019d013e33f830d0272013c32385592209020601d85e3000613247748269054e4142038c49713d1003e3b981a500e2022424d800f0101022639686230429020601d80110eea069403883c51daa16f405c870107ae0b942cc877f0ee6012405a867d1c4e0ba431e855f1f1202041f983a901123af433d894902ba386a040c7730eea29b40db852b020a13f2038c77301020b4c038834f042901c604082d31316)))) (q (q (ReplayFast.packedGroup 6 0x6a4007c00f023e067c02f80ad1b2a033c446815700521294084800b01d609746be400b8df61c342cc877f02f213d4072863b135612aca31810702c22d5c210800b0026016436f81cb06860bfa075c05b1845033e056819f00be033c02d86431b2a06646be80db841e07241d888711a461fcc0c040cf840206b442c80cf03021fbc3ef87dd109203ec05d80db16ae035c67d40db9a3603ac689825d17c9035e1d880da819f360c0778d6d04ba302a056c0cf1619017e06b80cf015a02ec195819f01ae0ebc0d681dd00ba01dc07b805f0b1a068c6d440ad815a035e0ee820b065606b45868be500ee0eec04f81bb0226075c16240ad8656067c1d78b57035a033c02e805f83ba01dc10580ff03761f74089811b109a075c06d8ce4801f166400784bb0c4a36ca007c109001e36cc0ee832b05ca16f43218027169a308c04f83bb019602b4025805f174902b66c1805f80ee046c0dd404b81960eec04f81530b460542007c5bd006a180432182e5078a1dfc2cc81fd015a003c01080b510b20124a1181070c76012c02f80e509ea273406b404b8436177c1ef828f00960fe40b586a91c8e43042a08163067242120b5ce3b217a15040b183392101003e172821701ba06bc051800f016a216482b40ad9b0e2cf45d382071ae5003e2de8661014606bc172821701ba39c401a877f0b3205840e3807502d6003c89983030d7602b409441c785ca037410b80a3035e105c05282bb225106660cc80cf014235f2067c1c7019d03c62ae80f0842b16ec36f880c842311bc072420f825e43a40e4404f86c20d6c2834031899e072a003c007009d008e01180308023001c008803082a7054c018402f800e00ba0d8c0070361040e00381028343001c0d04125800e0492105c00704f200c2104c4750061069e00381a6840f11640184205800e12f201dc0070076182a100c007099107f601d834683f700ec1b641f7800e09b20f9c765006107c600384b483df0f8401841eda57a00c2057c0af006107ae003828a83d3111401841e7866600c20f0c03b1dd1074e01d8324813b0274018407780ee00c20e8c00711cd073600389048393074c01841c588fe00c209dc13b0061070e1c48030837b001c2e44069800e01a20ddc587006106e600385d2836f0a6c01841b5800e19120d9c69b006106be00382be835b00c400384ec8353001c28640c7800e031a0d2c00704a906764658030815b00ec056419b800e06a20ccc921006106461a68030831f25dc018418b936600c20bbcc45006105a601d85dc82cb06440184161807624720adc51900610386070803082b309c40184155865e00c200ac0070029054618d8030829f189c01840f781ee00c2024c007009100ce01d8032828f323c018414191b600c209fc03b1e7504f669780308273373c018413792b200c2097c329006104b6003815881af001c06b40fd81fa00c204fc09f0061049e14f80308187030c018411d800e4b6208bc00725ad0316062803081430284018410f800e34d2086c0071b8d042e0038da48213001c6e240ff81fe00c207cc0f9006103ee07d8030820f001c33e4105800e19fa074c0e9006103c60038cf681df001c6d040eb800e34c2073c0071979039601d857e81bf001c60e40d9800e307a069c0071691033e0038b44819b001c16140cb854600c2064c2a5006102fe2668030814b0a7401840a3800e037a043c0071af501ce01d85b080db19bc69d406b835a00c2031c0031956273462f405d83da00c202bc031000e266a018c00700d6015c0318ab90b7a190c02e8ab700621514554806d14a60d940398aa30b92055c02688f907f238ac461862e80e701742a58ab680db001c02b8a0300622a3c0358ab303b6230c191808680d7015c0318ab905ca285c02e8ab714c6280c1c58a53111a0c9a031c00700ba05dc55b405780ae29ca02ec057000629ca02bc0071566018c02e805711fe01ac1508a2c80d700c4501805d00c6015c0358a8f06c231a432188ff03aa28b202bc057154501ae003806300ba23fc1eb8031151e2acc4f98a1b04ba292a02ec00700b9015e1f4819f00ae14fc5544057800e00ec018806300ae2a3c559806b02962a645018ab704ba0d1c3dc8a2d0052108424d406b9532001c0188a8f0b12018c1f48ab314c6260450183d704ba294c51680370dd216ea031c00700c50196003863f0d29016601d84f527ca3ae429a4057800e06ea018c00700ae00c41f48059001a26042ea84291551015e003805700762a8c2e283a280c70fa44dd405d87d22602018c03114e501660038057956626d4018c003156e094c0ee8436804f000c00cc639048d003601d85e2800f0034003802700ae0adc27f8643009a006403183e703260b7c01881dd0c4a050c02c80b50ace13cc01240318076003402b82b70032033402e83cf139a00c408f406380ae00644e6819e803300ec02b82b7001a13fc321804d004e0f3c0d2800700da202400c819f02a2077425c862509ba1a0c2b4806301a614c4988820f070e2adc42c82452166312c82c40198076009c02b800d056e01b44048065079e069400382e50af60df403580730076069403682e506fa15ec0138057001a0adc40484ff079e001c335801901ce2572039c0b501ce01cc153906280d700ec0d2806d06fa15ec00681af079e16e4035406d80ae) (q (ReplayFast.packedGroup 6 0xec465f8119001e0cac02d80131af9003e1d880c90006365402e8c230376097403b80f31af90026001826f0009001e0848003801e001c0018d1500120f5c645801102062c4402d83b70027190c10740118022003e00483d7001e004c0538ca501920054603864d01622cba00ac00f0012001447f80f48027003c0038d66801f00241eb8007000a003c04380c9193e2ca41d683610232004c05a82a718020ed40bf838500f21fbc40d83731f2a08da009c8ff11d5003e00483d7000e003c009870318d223fc32185a50032083c06480050eea0dcc3b6869d1605004e00780050026096c29f825d181d004e0048003000a016c321825b0142036a007c00907ae039c1d68005001e31a43218036801f14fc0854009800e003c03980290402000c002802b0012169c2338013003e1de43cf83b30b1e00540b880a1028e120c10787e90fde1fb43c380b7107e21b441981a109de071406085c701ce044c1b0831505e1007e0868013000a000c00485a7000e00ac00780730052005440f81470412083c3f480750d4a21cc0ef82868027000c00a80070056000c0048013077e083c324810e8027000c69d400f8b32000c2ca81a10a7e0012004cd1d0cca029a003c005001a10a2002c00f0006001c0068013000a047c2ea83a31a45001600980070656003c0068003023e175400283a3018d00160078007001a0024009832b0006047c2ea83d7033e04a403b8005019a057c00f892908da3faa00fc00d0012088c19588ef266a1dcc39688250b0a11ac01c4005801e000c08f8007001a004c195800907ae1754094819f03fa1dfc4ca801d11de4dd40a5803f000a114a003c00f00260f5c001811f0046001c00f80430192359c5978c07194a19340ea835506c6337a021c0a7003f003c001811f00260f5c0118007003202d40fe85d5033e04a402181d9054e41ac35986a9003d010e09480b50976021c0e687551c2e034c01780d905d607cc61380948033039c57c8bd104ba327a003c00f0006047c00981fd0052126c210877f0b32016c330816107ae17540478f8f104a14e40958023003215e42dd86e90c86067c1b18671032a08540c98149000e087c17f80a300fa013407380430102019c32b8070809b03240c886a922e6059c80b404381ce021c1d68037841e034a019c3b7041d008e02c800f0006047c00981fd0052008c34281b90206126c0f281e28047003c0018103001e000c08f801303fa00a43bf859900b6198424d808f02c200642bc819f001e000c08f801303fa00a424d842107ae175402d86610e5a14e409585bb029619c40ca842f042a001c0518358803f41bc83681172845006621080328027003c0018019006e004c00a801f0056008c10783bf1a75008e001806c803f003c001811f001a007c00780030032008c0278291001a05ba011c00f001a01dc0048003023e00dc0098043014630f40dc80c5009a008a027c00f0006047c00c80370026010c05f800d00ee000c00a8d3b03de025c02787ef0fba03f405d8b5711520224665813302620e8c0d0812305da322a027c0031dfa397464581130bea089a021c003033d00de00c800f000603243cf8d97017e00dc0fb804307aa05dc061816503d21fec3fa8097001a1f743de8847005604ec18e8753184a31d42a78cc0806f00640078003023e1e7c6cb80bf0192005401b802b010a035c0f940378f3e013c001800d001201dc2cb8073103e05e43cf80c9016602ec0628b5718ea03c404483d1036604c449a884b0c721f9c6f9816d0902074c08984890f4100660078003023e016401b800d001201dc462819f017a005405d8b5701e20f441ad80190cee068431c8df3090211ac4918772803301640078003023e00dc006859700ee067c05e80bb16ae03c41ad801500e60a4402b812707ce022409881490286211409f801901be084c98680ab1ef207aa00cce210032036205ec009000602cc1b0835b01ce18c407840b3803e01dc7ed8193017900de0078003023e016405382010056033c06b80b3002a04940508591028e07cc0aa820f0fde0a443ee815f01f203c403a810d01b21e1c088803701cd035e05d80c303ee2d5c044801501e204c40a3835b0fda1f7c3f3884901ae03a40b6811302360d440d040b380b2003c00181f707aa00ac05987f70fbe051c00a40cf80b2003c0018085002902ce09b80a6810b003c001811f00ae00ac100814703e61f7c05d826910922d5c06b80f080b3003c001810e809b064c4c38084804701dc7f1801f8c720e8c0d04019a58e039a009c00f0023000c68e400f801e02cc009810900be00440da80191b2a372405f80c303da2d32008c1890022097c06e83db031e006415d801f0c8601340ee807700463652026c2010056056449d401fa24e1a9405191288023062400c8063062e007c15d813500b2030c0089127237a4ca45a04011803e0aec026806307b2006405f80c30b5607a40ee802b034e081c0968011044a2bd200fc0630312006463987b3003e04741e6401f8576190c1e189cd003e201c04b8715027a1d2c6c94063918633ea00cc291019600640da83c3193a33ea00cc01900bf0b940f84019814a0a4400c80599b26315c1ef89cd194605cc59640198d5e02943618ae1018616ac3fb87fb0fbe1ef432884b70056155c0ee8b4d10ae0e8c00c80628027) (ReplayFast.packedGroup 6 0x5400580130b2a13d403e85c70042189438e81e08003001400a801d0dce00140108001002a002c05c85bd0e1a517c00685d71186041a00ec0010016005405c83dd001e0f041b4801f003a0402013c05100d2151a000c00b002a02e41ee8013078200040808369003f07e41fd40018016005400983c101720f740078a31045601843ab8337003605ec14a80010bd207fc04c4013800a52040094015800a003c005801500220f7400f802714621d5c16a836f069207e40fa829506321a0a013c005003e002c007801500220f7417d86330d0652042de860101360b5c1a5401f8012002c00780150022007c17d8021005e138c01385bd0c8600a45618b9916de00cc5c840298a8a000a013c009000a07c200fc00f003b28c43ab8260802b008400a830508b6055a00ac021001e005400b818708b600c429c40178012001400781f0802b001400583dd002a1a0c1e082fb06d205141fd800b06d20f040ff82430fa100560028021001616f40c3860108b614e40e581450dba090c38c829503fe076a009c0050d0618cc1e280a88023014c0048003097e2ea2007c2e50017003c0058b10801f000c00587a501a5002e00180d5000610dc002819f003a002c0a5837d0006003c00f80128017000c0058015001e166400980270052005c052801113c202d401681fb116a0b32014c027003a002c00a800f000a00a4210819f03161dfc2cc81fb01c604a41be803509ea170c0418331066a53040728091081900a62fb80ec804f0054005818b001e1dfc2cc8013004e00f414186910842116c0728065037e518c0ab801b0485009e002819f00160054014842108b608041a8802b004e186c16c87e30e7100ae8b6815d237100a60cf85f706e2009c03e81690006002c00980a300aa1e940dc40278006004c06480a500fa05a42a58c36803b067c00a800b0316003c3bf8013004e00a403d807d0056007401b81ab0a720dc40b4819b079613c419d800503821aea01bc003000a1dfc2cc842108b608041a8926f008e1d8429586ad0d6a00ec03292968057061c22d82828053009c005820d055e00ac02284210505009e0058015001e004c013820d005a0044014402d816a093c02d40278006067c0a1814b0292064c0ca80150016062c007877f0b32004c03e8025004e0324052802d016a023404583cb01ca13ec4c98277059900b60e88c3c804f000c0c5877f0b3248f429480e5011a024c01680270c2d00b63bf83cb258a0962015c003002a003c2cc801303f61d9c00880b513d1008e3b389e88017000c0058015001e004c10181870022185c05a88f900b500460ba800280170a4c0118015001e002c2f3802d06020f2c01a88f9004e2782005c02b033e065c46280bb002a008c148800f0efe004c00582af00220f2429d85fa8023000c3d280110386322a005c003000a067c0cb88c501760804148877f0b32044c9f08461084207ec066802704ea185c07d82f9022a1f6c00587df075619b2015c02b033d00d625281288057008c0078599011203340fd842108c1008e0118003002a004c3d281028053185c00140278142027c6004023801e016c00a800f0efe1664330823f02c2000c00783cb0026179c0cf88c5032a052c34486df003f223400f401583ba0082009c0130032042a009c003000a043c1d88021001a021c0078013111a039c08c81470fda20cc0d88367014e0054107807f0769004e02d8013014d003e00281a880130084004800f09c600ac04340098006002406187670046009c8968029005f1654039402983120024061819f00524dbc8784029801e0dd40e640278042003410040238046000c0c4800901ba1d9c0078027040a021c1a080a1040e42ec321819f07f20fd42de92cf0349008621b8002801f000c21b80210052003a010c1890042008c0cf8029004e00242de8c010c86012a010c0270052002405f85ab065600846278687014a1f240db85f91d5a1fdc2ab83810fbe059c0c1402186560084008402b804e002406185ab0b2202840a787ef0ff606141bf81368053009c00480a1040e1a9435c80e106fe04e2013c0d30006092400480c3017e1e5c5a7802716520cac56d80cb00521fec3ee80fd001a01da014c003049200243cb8b4f004e2ca41958adb046a2b9c06185ab15c206344708b02804f002405f80c30b56214c573802115b61d54065816501f60e141bf87db1032056a011c003001a10da00fc7a50a96348a004c009165d004600184c7010d0026008800900050046002801f0492004400680270cd1004600182490022007c3b380350df616f43bf8595016a02bc02484ab004613d4072818b07f238aa011c6670005007e6c280198a96000a00ac02f0192032c5f3401180060024053800300b6190c00880d11ace00840358c588023000c19580098f26029a003c1c1061500163a180038006365400382e500062ec4002800d000e00242de864300062d341038d7c800b10a400240098012001c001805e8013000c6ca80050b5206743fd87bd018600240f38141001f0034015400980062d3400483bf1b9100260018b4d000a06743fb87df018616a4097802b0212002405f86af001a0f640f440098006001c5a68005033a1fdc3ef8dc9093e018c02e4007800606a40fe800f000e0022007c0030159001e0018007097634e444680031b2a))) (q (ReplayFast.packedGroup 3 0x24002800b037a07c200ac00f02520f1c98785f70b86188c002812928361292009c0090006000400680510045003e003888d002d0006004800f000200645d2400180021454000800f002612943ab40138002003c0058041094a13e4008806f1941001e0018009001e0072000c0090026008400080150db6003c0058375003e00ac388802500360484168826504f6001c0828026804b13d42ca807b00fa05f4012802d01361a9c108402d88421cd40a685f68057001400a801f25fa18140058013001e008400083750c12002400181dd111200a602880b50c2d007e00480030026003c446801d8a962e92009c0210002) (q (ReplayFast.packedGroup 2 0xc00582e50021000e00188c30015000e0038595001600141fc807300160b940048003086e138c014400580160dbc002800900160f7418c805e8003002c172800b000200440078001077a008400681cf00160dbc46180128003000c21b8015001e04a41e381dd039e000c000800b002e4b9c3b3809c802f) (ReplayFast.packedGroup 0 0x800706a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36508 : (runProg 6 (evenMask 217) (s36508,get4 s36508 0) p36508).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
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
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 51] [12] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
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
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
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
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h44 h63 h64 h72 h76 h78 h80 h84 h98 h103 h108 h116 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36508 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3489,(R Z6773 u116 116),(R u1 Z3 1)⟩,⟨(R u84 Z1029 84),(R (R Z4766 u72 72) u78 78),Z7508,(R u84 Z1029 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5480 u63 63) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2553 113),(R Z6008 u116 116),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z194,Z3696,(R Z6926 u116 116),Z194⟩,⟨Z1193,(R Z4866 u72 72),(R (R Z7754 u98 98) u116 116),Z1193⟩,⟨Z1947,Z5601,Z1947,Z1947⟩,⟨Z2785,Z6178,Z2785,Z2785⟩⟩,⟨⟨Z406,(R Z4026 u72 72),Z7060,Z406⟩,⟨Z1348,(R Z5135 u78 78),Z1348,Z1348⟩,⟨Z2133,(R Z5709 u103 103),Z2133,Z2133⟩,⟨Z2983,Z6408,Z2983,Z2983⟩⟩,⟨⟨(R Z693 u16 16),Z4462,(R Z7249 u98 98),(R Z693 u16 16)⟩,⟨(R u29 Z1470 29),Z5268,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2329,(R Z5819 u103 103),Z2329,Z2329⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6582,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3538,Z6835,(R u65 Z31 65)⟩,⟨Z1095,(R Z4804 u72 72),(R Z7540 u116 116),Z1095⟩,⟨Z1799,Z5506,Z1799,Z1799⟩,⟨(R u113 Z2614 113),Z6050,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z262,Z3795,Z6962,Z262⟩,⟨Z1216,(R Z4887 u72 72),Z7844,Z1216⟩,⟨Z1980,(R Z5627 u103 103),Z1980,Z1980⟩,⟨Z2840,Z6214,Z2840,Z2840⟩⟩,⟨⟨Z495,(R Z4146 u78 78),Z7107,Z495⟩,⟨Z1375,(R Z5160 u78 78),Z1375,Z1375⟩,⟨(R u44 Z2199 44),Z5736,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3009,Z6444,Z3009,Z3009⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),Z4546,Z7307,(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1495 93),Z5295,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2382,Z5847,Z2382,Z2382⟩,⟨(R u64 Z3280 64),(R Z6664 u116 116),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3594,Z6884,(R u65 Z66 65)⟩,⟨Z1128,(R Z4823 u72 72),(R Z7644 u98 98),Z1128⟩,⟨(R u44 Z1826 44),(R Z5543 u103 103),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2731,Z6081,Z2731,Z2731⟩⟩,⟨⟨Z308,Z3854,Z6988,Z308⟩,⟨(R u84 Z1245 84),(R Z5064 u78 78),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2033,(R (R Z5652 u63 63) u127 127),Z2033,Z2033⟩,⟨Z2859,Z6262,Z2859,Z2859⟩⟩,⟨⟨Z550,Z4218,(R Z7146 u116 116),Z550⟩,⟨Z1404,(R Z5185 u78 78),Z1404,Z1404⟩,⟨(R u44 (R u12 Z2249 12) 44),(R (R Z5760 u63 63) u127 127),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨(R Z3051 u127 127),Z6484,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u84 Z920 84),(R Z4640 u103 103),Z7341,(R u84 Z920 84)⟩,⟨(R u93 Z1527 93),(R (R Z5430 u63 63) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2491 49),(R (R Z5868 u63 63) u127 127),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3339,Z6714,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3644,Z6905,(R u65 Z116 65)⟩,⟨Z1149,(R Z4847 u72 72),(R Z7692 u98 98),Z1149⟩,⟨(R (R (R Z1868 u98 98) u108 108) u116 116),Z5570,(R (R (R Z1868 u98 98) u108 108) u116 116),(R (R (R Z1868 u98 98) u108 108) u116 116)⟩,⟨Z2769,(R Z6130 u98 98),Z2769,Z2769⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z3978 u72 72) u78 78),(R Z7023 u116 116),(R Z352 u103 103)⟩,⟨Z1316,(R Z5109 u78 78),Z1316,Z1316⟩,⟨Z2056,Z5688,Z2056,Z2056⟩,⟨(R u113 Z2933 113),Z6358,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4360,Z7212,(R u44 (R u12 Z574 12) 44)⟩,⟨(R u12 Z1425 12),Z5225,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2312 45),(R (R Z5787 u63 63) u127 127),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u44 Z3068 44),(R Z6534 u98 98),(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R u84 Z967 84),(R (R Z4720 u63 63) u127 127),(R Z7386 u116 116),(R u84 Z967 84)⟩,⟨(R u93 Z1582 93),Z5458,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2516 113),Z5964,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3401,(R Z6742 u116 116),Z3401,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3496,Z6798,(R u65 Z19 65)⟩,⟨(R (R u84 Z1039 84) u116 116),(R Z4772 u72 72),Z7513,(R (R u84 Z1039 84) u116 116)⟩,⟨Z1729,Z5490,Z1729,Z1729⟩,⟨Z2575,Z6016,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z221 65),Z3735,Z6946,(R u65 Z221 65)⟩,⟨Z1197,(R Z4872 u72 72),Z7774,Z1197⟩,⟨Z1953,Z5606,Z1953,Z1953⟩,⟨Z2803,Z6186,Z2803,Z2803⟩⟩,⟨⟨(R u65 Z440 65),(R Z4038 u72 72),Z7066,(R u65 Z440 65)⟩,⟨Z1353,(R Z5142 u78 78),Z1353,Z1353⟩,⟨Z2156,Z5714,Z2156,Z2156⟩,⟨Z2987,Z6416,Z2987,Z2987⟩⟩,⟨⟨Z724,Z4474,Z7257,Z724⟩,⟨(R u29 Z1479 29),Z5272,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2334 45),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3183,Z6590,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3545,(R Z6843 u98 98),(R u1 Z36 1)⟩,⟨Z1108,(R Z4810 u72 72),Z7544,Z1108⟩,⟨(R Z1813 u103 103),(R (R Z5520 u63 63) u127 127),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2626 u116 116),Z6056,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z270,Z3811,(R Z6972 u98 98),Z270⟩,⟨(R Z1224 u20 20),(R (R (R Z4893 u63 63) u72 72) u127 127),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z1989,Z5633,Z1989,Z1989⟩,⟨(R u64 Z2845 64),Z6226,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z4162 u78 78),Z7114,(R (R Z508 u76 76) u78 78)⟩,⟨Z1384,(R (R (R Z5164 u63 63) u78 78) u127 127),Z1384,Z1384⟩,⟨Z2231,Z5743,Z2231,Z2231⟩,⟨Z3028,(R Z6456 u98 98),Z3028,Z3028⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4558 u103 103),Z7311,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1499 93),(R (R Z5302 u63 63) u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2395 45),(R (R Z5851 u63 63) u127 127),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 Z3284 64),Z6676,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨Z88,Z3615,Z6889,Z88⟩,⟨Z1135,(R Z4828 u72 72),(R Z7661 u116 116),Z1135⟩,⟨Z1830,Z5552,Z1830,Z1830⟩,⟨Z2748,Z6090,Z2748,Z2748⟩⟩,⟨⟨Z321,Z3866,(R Z6993 u98 98),Z321⟩,⟨(R u29 Z1261 29),(R Z5090 u78 78),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2038,Z5661,Z2038,Z2038⟩,⟨Z2876,Z6274,Z2876,Z2876⟩⟩,⟨⟨Z556,Z4314,Z7163,Z556⟩,⟨Z1408,(R (R (R Z5189 u63 63) u78 78) u127 127),Z1408,Z1408⟩,⟨(R u44 (R u12 Z2257 12) 44),(R (R (R Z5767 u63 63) u103 103) u127 127),(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨(R u44 Z3055 44),(R Z6496 u98 98),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u84 Z924 84),Z4664,(R Z7353 u98 98),(R u84 Z924 84)⟩,⟨(R u93 Z1533 93),Z5436,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2497 49),(R (R Z5872 u63 63) u127 127),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3357,Z6720,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3671,Z6909,(R u65 Z126 65)⟩,⟨Z1158,(R Z4852 u72 72),(R Z7706 u116 116),Z1158⟩,⟨(R u45 Z1885 45),Z5578,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2773,Z6138,Z2773,Z2773⟩⟩,⟨⟨Z359,(R Z3996 u72 72),Z7029,Z359⟩,⟨Z1327,(R Z5116 u78 78),Z1327,Z1327⟩,⟨Z2073,(R (R Z5692 u63 63) u127 127),Z2073,Z2073⟩,⟨Z2946,Z6368,Z2946,Z2946⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),Z4388,Z7227,(R u44 (R u12 Z581 12) 44)⟩,⟨Z1440,Z5232,Z1440,Z1440⟩,⟨(R u109 Z2316 109),Z5797,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u44 Z3072 44),(R (R Z6548 u98 98) u116 116),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u84 Z971 84),(R (R Z4730 u63 63) u127 127),Z7490,(R u84 Z971 84)⟩,⟨Z1606,Z5464,Z1606,Z1606⟩,⟨(R u113 Z2521 113),Z5978,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3451,Z6752,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3503,(R Z6819 u98 98),(R u65 Z23 65)⟩,⟨(R u29 Z1044 29),(R Z4778 u72 72),Z7520,(R u29 Z1044 29)⟩,⟨Z1736,(R (R Z5498 u63 63) u127 127),Z1736,Z1736⟩,⟨(R u49 Z2579 49),Z6024,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3756,Z6950,(R u65 Z233 65)⟩,⟨Z1201,(R (R Z4877 u72 72) u103 103),(R Z7804 u116 116),Z1201⟩,⟨Z1966,Z5610,Z1966,Z1966⟩,⟨Z2817,Z6192,Z2817,Z2817⟩⟩,⟨⟨Z455,(R (R (R Z4048 u63 63) u72 72) u127 127),(R Z7085 u98 98),Z455⟩,⟨Z1357,(R (R (R Z5147 u63 63) u78 78) u127 127),Z1357,Z1357⟩,⟨(R (R Z2184 u98 98) u108 108),Z5719,(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨Z2992,(R Z6428 u116 116),Z2992,Z2992⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4510 u63 63) u127 127),Z7268,(R Z748 u16 16)⟩,⟨(R u93 Z1486 93),Z5279,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2338 45),(R (R (R Z5834 u63 63) u103 103) u127 127),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3207 u128 128),(R Z6608 u116 116),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3564,(R Z6850 u116 116),(R u1 Z41 1)⟩,⟨Z1114,(R Z4815 u72 72),Z7559,Z1114⟩,⟨Z1818,Z5527,Z1818,Z1818⟩,⟨(R Z2652 u20 20),(R Z6064 u98 98),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3821,Z6977,(R (R Z295 u72 72) u78 78)⟩,⟨Z1229,(R Z4899 u72 72),Z1229,Z1229⟩,⟨Z1996,(R (R Z5642 u63 63) u127 127),Z1996,Z1996⟩,⟨Z2850,Z6246,Z2850,Z2850⟩⟩,⟨⟨Z512,(R Z4182 u78 78),Z7123,Z512⟩,⟨Z1393,(R Z5172 u78 78),Z1393,Z1393⟩,⟨Z2235,Z5747,Z2235,Z2235⟩,⟨Z3035,Z6464,Z3035,Z3035⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4588 u63 63) u127 127),Z7321,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1503 29),(R (R Z5311 u63 63) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2421 109),(R (R Z5859 u63 63) u127 127),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3318,Z6682,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3620,Z6893,(R u1 Z92 1)⟩,⟨Z1141,(R Z4836 u72 72),(R Z7674 u116 116),Z1141⟩,⟨Z1834,(R Z5560 u103 103),Z1834,Z1834⟩,⟨Z2753,Z6108,Z2753,Z2753⟩⟩,⟨⟨Z326,Z3877,Z7001,Z326⟩,⟨(R u93 Z1286 93),(R Z5096 u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2043,Z5668,Z2043,Z2043⟩,⟨(R (R Z2891 u116 116) u128 128),Z6282,(R (R Z2891 u116 116) u128 128),(R (R Z2891 u116 116) u128 128)⟩⟩,⟨⟨(R Z561 u76 76),Z4330,(R Z7182 u116 116),(R Z561 u76 76)⟩,⟨Z1412,Z5210,Z1412,Z1412⟩,⟨(R u44 (R u12 Z2262 12) 44),Z5772,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨(R u64 Z3059 64),(R Z6510 u116 116),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z934,Z4686,Z7362,Z934⟩,⟨(R u29 Z1554 29),(R (R Z5442 u63 63) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2508 113),Z5907,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3375,(R Z6725 u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3679,Z6914,(R u65 Z130 65)⟩,⟨Z1169,(R Z4857 u72 72),(R Z7718 u116 116),Z1169⟩,⟨(R Z1920 u103 103),Z5584,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2777,Z6154,Z2777,Z2777⟩⟩,⟨⟨Z366,(R Z4009 u72 72),Z7045,Z366⟩,⟨Z1333,(R Z5121 u78 78),Z1333,Z1333⟩,⟨(R u45 Z2084 45),(R (R Z5701 u63 63) u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2965,Z6382,Z2965,Z2965⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4416,Z7233,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1446,Z5244,Z1446,Z1446⟩,⟨(R u109 Z2320 109),(R (R Z5801 u63 63) u127 127),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z6558 u98 98),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R u84 Z1016 84),(R (R Z4754 u72 72) u78 78),(R Z7495 u116 116),(R u84 Z1016 84)⟩,⟨(R u80 Z1638 80),Z5471,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2525 49),Z5986,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3456,Z6760,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3528,(R Z6829 u98 98),(R u65 Z27 65)⟩,⟨(R u93 Z1082 93),(R Z4799 u72 72),(R Z7527 u98 98),(R u93 Z1082 93)⟩,⟨Z1786,(R (R Z5502 u63 63) u127 127),Z1786,Z1786⟩,⟨(R u49 Z2590 49),Z6036,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z251,Z3773,Z6957,Z251⟩,⟨Z1209,(R (R (R (R Z4882 u63 63) u72 72) u103 103) u127 127),Z7810,Z1209⟩,⟨(R Z1973 u98 98),(R (R Z5616 u63 63) u127 127),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R Z2836 u103 103),Z6200,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u12 Z471 12),(R Z4134 u78 78),Z7091,(R u12 Z471 12)⟩,⟨Z1362,(R (R (R Z5156 u63 63) u78 78) u127 127),Z1362,Z1362⟩,⟨(R (R Z2188 u98 98) u108 108),(R Z5728 u103 103),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨Z2996,Z6436,Z2996,Z2996⟩⟩,⟨⟨(R u80 Z759 80),Z4526,(R Z7281 u116 116),(R u80 Z759 80)⟩,⟨(R u93 Z1490 93),(R Z5286 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2358 109),(R (R Z5842 u63 63) u127 127),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 Z3276 64),(R Z6656 u116 116),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3575,(R Z6870 u116 116),(R u1 Z45 1)⟩,⟨Z1120,(R Z4819 u72 72),Z7635,Z1120⟩,⟨Z1822,Z5536,Z1822,Z1822⟩,⟨(R u113 Z2708 113),(R Z6077 u116 116),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3839,Z6983,(R (R Z299 u72 72) u78 78)⟩,⟨Z1236,(R (R (R Z4903 u63 63) u72 72) u127 127),Z1236,Z1236⟩,⟨Z2002,(R (R Z5646 u63 63) u127 127),Z2002,Z2002⟩,⟨(R u64 Z2855 64),(R Z6254 u98 98),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u12 Z522 12),Z4196,(R (R Z7131 u98 98) u116 116),(R u12 Z522 12)⟩,⟨Z1400,(R Z5176 u78 78),Z1400,Z1400⟩,⟨(R Z2239 u108 108),(R (R Z5751 u63 63) u127 127),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z3047 u127 127),Z6476,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R Z905 u20 20),Z4614,Z7335,(R Z905 u20 20)⟩,⟨(R u29 Z1507 29),Z5422,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u80 Z2470 80),Z5864,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3327,Z6694,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3637,Z6898,(R u1 Z102 1)⟩,⟨Z1145,(R Z4840 u72 72),Z7680,Z1145⟩,⟨(R u44 Z1838 44),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2762,Z6122,Z2762,Z2762⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3887,(R Z7010 u116 116),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1299 93),(R Z5100 u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2048,(R (R Z5679 u63 63) u127 127),Z2048,Z2048⟩,⟨Z2916,Z6350,Z2916,Z2916⟩⟩,⟨⟨(R u12 Z567 12),(R Z4340 u103 103),(R Z7205 u98 98),(R u12 Z567 12)⟩,⟨Z1417,Z5218,Z1417,Z1417⟩,⟨(R u45 Z2300 45),(R (R Z5778 u63 63) u127 127),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u64 Z3063 64),Z6518,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z958 u20 20),Z4710,Z7372,(R Z958 u20 20)⟩,⟨(R u29 Z1565 29),Z5451,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2512 113),Z5956,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3392,Z6736,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3688,Z6920,(R Z164 u20 20)⟩,⟨Z1181,(R Z4861 u72 72),(R (R Z7735 u98 98) u116 116),Z1181⟩,⟨Z1937,Z5593,Z1937,Z1937⟩,⟨Z2781,Z6162,Z2781,Z2781⟩⟩,⟨⟨(R Z375 u16 16),(R Z4014 u72 72),Z7055,(R Z375 u16 16)⟩,⟨Z1343,(R (R (R Z5126 u63 63) u78 78) u127 127),Z1343,Z1343⟩,⟨(R u109 Z2116 109),Z5705,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2976,Z6392,Z2976,Z2976⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4442,(R Z7242 u116 116),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u84 Z1454 84),(R Z5250 u103 103),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u109 Z2324 109),(R (R Z5810 u63 63) u127 127),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6570,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u84 Z1021 84),(R (R (R Z4760 u72 72) u78 78) u103 103),(R Z7502 u98 98),(R u84 Z1021 84)⟩,⟨(R u80 Z1649 80),Z5475,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2529 49),Z5994,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3463,Z6768,Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3491,Z6775,(R u1 Z4 1)⟩,⟨(R u84 Z1032 84),(R (R (R (R Z4767 u63 63) u72 72) u78 78) u127 127),Z7509,(R u84 Z1032 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5482 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2555 113),Z6010,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3726,Z6927,(R u1 Z195 1)⟩,⟨Z1194,(R (R (R Z4867 u63 63) u72 72) u127 127),(R (R Z7757 u98 98) u116 116),Z1194⟩,⟨Z1948,Z5602,Z1948,Z1948⟩,⟨Z2786,Z6180,Z2786,Z2786⟩⟩,⟨⟨(R u1 Z415 1),(R Z4030 u72 72),(R Z7062 u116 116),(R u1 Z415 1)⟩,⟨Z1349,(R (R (R Z5137 u63 63) u78 78) u127 127),Z1349,Z1349⟩,⟨Z2136,Z5710,Z2136,Z2136⟩,⟨Z2984,(R Z6410 u98 98),Z2984,Z2984⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4466 u63 63) u127 127),(R (R Z7251 u98 98) u116 116),(R Z694 u16 16)⟩,⟨(R u29 Z1473 29),(R Z5269 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2331 45),(R Z5820 u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6584,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3540,(R Z6839 u98 98),(R u65 Z32 65)⟩,⟨Z1096,(R (R Z4805 u72 72) u103 103),Z7541,Z1096⟩,⟨Z1800,(R (R Z5507 u63 63) u127 127),Z1800,Z1800⟩,⟨(R u113 Z2615 113),Z6052,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z263,Z3797,(R Z6965 u116 116),Z263⟩,⟨Z1217,(R (R (R Z4888 u63 63) u72 72) u127 127),Z7846,Z1217⟩,⟨Z1983,(R Z5629 u103 103),Z1983,Z1983⟩,⟨Z2841,Z6218,Z2841,Z2841⟩⟩,⟨⟨Z505,(R Z4150 u78 78),Z7110,Z505⟩,⟨Z1380,(R Z5161 u78 78),Z1380,Z1380⟩,⟨Z2209,(R (R Z5737 u63 63) u127 127),Z2209,Z2209⟩,⟨Z3015,Z6450,Z3015,Z3015⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),(R (R Z4550 u63 63) u127 127),Z7308,(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u93 Z1496 93),Z5296,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2384 45),Z5848,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u64 Z3281 64),(R Z6666 u116 116),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3595,Z6885,(R u65 Z67 65)⟩,⟨Z1131,(R Z4824 u72 72),(R (R Z7646 u98 98) u116 116),Z1131⟩,⟨(R u44 Z1827 44),Z5544,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2734,Z6082,Z2734,Z2734⟩⟩,⟨⟨Z309,Z3855,Z6989,Z309⟩,⟨(R Z1251 u72 72),(R Z5067 u78 78),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2034,(R Z5655 u103 103),Z2034,Z2034⟩,⟨(R u64 Z2860 64),Z6264,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z551,(R Z4222 u103 103),Z7148,Z551⟩,⟨Z1405,(R (R (R Z5186 u63 63) u78 78) u127 127),Z1405,Z1405⟩,⟨(R u44 (R u12 Z2251 12) 44),(R Z5762 u103 103),(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z3052,Z6486,Z3052,Z3052⟩⟩,⟨⟨(R u84 Z921 84),(R Z4642 u103 103),(R Z7343 u98 98),(R u84 Z921 84)⟩,⟨(R u93 Z1528 93),Z5432,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2492 49),Z5869,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3351,Z6715,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3645,Z6906,(R u65 Z117 65)⟩,⟨Z1151,(R (R (R Z4848 u63 63) u72 72) u127 127),(R Z7695 u98 98),Z1151⟩,⟨(R (R Z1869 u108 108) u116 116),(R (R Z5571 u63 63) u127 127),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2770,(R Z6132 u98 98),Z2770,Z2770⟩⟩,⟨⟨Z354,(R Z3990 u72 72),(R Z7024 u116 116),Z354⟩,⟨Z1321,(R Z5110 u78 78),Z1321,Z1321⟩,⟨Z2067,Z5689,Z2067,Z2067⟩,⟨(R u113 Z2934 113),Z6360,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u44 (R u12 Z575 12) 44),(R (R Z4366 u63 63) u127 127),Z7213,(R u44 (R u12 Z575 12) 44)⟩,⟨Z1426,Z5226,Z1426,Z1426⟩,⟨(R u109 Z2313 109),(R (R Z5788 u63 63) u127 127),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 (R u44 Z3069 44) 64),(R Z6536 u98 98),(R u64 (R u44 Z3069 44) 64),(R u64 (R u44 Z3069 44) 64)⟩⟩,⟨⟨(R u84 Z968 84),Z4722,Z7390,(R u84 Z968 84)⟩,⟨(R u93 Z1590 93),Z5460,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2517 113),Z5966,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3410,Z6744,Z3410,Z3410⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3498,Z6809,(R u65 Z20 65)⟩,⟨(R (R u84 Z1040 84) u116 116),(R Z4774 u72 72),Z7514,(R (R u84 Z1040 84) u116 116)⟩,⟨Z1733,Z5491,Z1733,Z1733⟩,⟨(R u49 Z2576 49),Z6018,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3737,Z6947,(R u65 Z226 65)⟩,⟨Z1198,(R Z4873 u72 72),(R Z7785 u116 116),Z1198⟩,⟨Z1954,(R (R Z5607 u63 63) u127 127),Z1954,Z1954⟩,⟨Z2810,Z6188,Z2810,Z2810⟩⟩,⟨⟨(R u65 Z441 65),(R Z4042 u72 72),Z7082,(R u65 Z441 65)⟩,⟨Z1354,(R Z5144 u78 78),Z1354,Z1354⟩,⟨Z2172,(R (R Z5716 u63 63) u127 127),Z2172,Z2172⟩,⟨Z2988,Z6418,Z2988,Z2988⟩⟩,⟨⟨(R Z745 u16 16),Z4486,(R Z7259 u116 116),(R Z745 u16 16)⟩,⟨(R u29 Z1483 29),Z5273,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2335 45),(R Z5828 u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3202,Z6592,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3547,(R Z6844 u98 98),(R u1 Z37 1)⟩,⟨Z1110,(R Z4811 u72 72),(R Z7553 u116 116),Z1110⟩,⟨(R Z1814 u103 103),Z5521,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2649,Z6058,Z2649,Z2649⟩⟩,⟨⟨Z283,Z3813,Z6973,Z283⟩,⟨(R Z1226 u20 20),(R Z4895 u72 72),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z1990,Z5635,Z1990,Z1990⟩,⟨Z2846,Z6238,Z2846,Z2846⟩⟩,⟨⟨(R Z509 u76 76),(R Z4166 u78 78),Z7119,(R Z509 u76 76)⟩,⟨Z1385,(R (R Z5168 u78 78) u103 103),Z1385,Z1385⟩,⟨Z2232,Z5744,Z2232,Z2232⟩,⟨Z3029,Z6458,Z3029,Z3029⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4562,Z7312,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1500,Z5308,Z1500,Z1500⟩,⟨(R u45 Z2397 45),(R (R Z5852 u63 63) u127 127),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u64 (R Z3288 u63 63) 64),Z6678,(R u64 (R Z3288 u63 63) 64),(R u64 (R Z3288 u63 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3616,Z6890,(R u1 Z89 1)⟩,⟨Z1137,(R (R Z4830 u72 72) u103 103),Z7662,Z1137⟩,⟨Z1831,Z5554,Z1831,Z1831⟩,⟨Z2749,Z6094,Z2749,Z2749⟩⟩,⟨⟨Z322,Z3868,(R (R Z6995 u98 98) u116 116),Z322⟩,⟨(R u29 Z1266 29),(R Z5091 u78 78),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2039,(R (R Z5662 u63 63) u127 127),Z2039,Z2039⟩,⟨Z2882,Z6276,Z2882,Z2882⟩⟩,⟨⟨Z557,Z4316,Z7165,Z557⟩,⟨Z1409,(R Z5190 u78 78),Z1409,Z1409⟩,⟨(R u44 (R u12 Z2258 12) 44),Z5769,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨Z3056,Z6498,Z3056,Z3056⟩⟩,⟨⟨(R u84 Z925 84),Z4666,(R Z7354 u98 98),(R u84 Z925 84)⟩,⟨(R u93 Z1535 93),Z5438,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2505 49),Z5874,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3359,(R Z6721 u98 98),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3672,(R Z6911 u116 116),(R u65 Z127 65)⟩,⟨Z1160,(R Z4854 u72 72),Z7707,Z1160⟩,⟨(R u109 Z1905 109),Z5579,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2774,(R Z6146 u116 116),Z2774,Z2774⟩⟩,⟨⟨Z360,(R Z4002 u72 72),Z7037,Z360⟩,⟨Z1328,(R Z5117 u78 78),Z1328,Z1328⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R Z5697 u63 63) u127 127),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2958,Z6370,Z2958,Z2958⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),(R Z4390 u103 103),(R Z7228 u98 98),(R u44 (R u12 Z585 12) 44)⟩,⟨(R u84 Z1441 84),(R (R Z5234 u63 63) u127 127),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2317 109),Z5798,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3082,(R Z6550 u98 98),Z3082,Z3082⟩⟩,⟨⟨(R u84 Z972 84),(R (R Z4732 u63 63) u127 127),(R Z7491 u98 98),(R u84 Z972 84)⟩,⟨(R u64 Z1621 64),(R Z5465 u103 103),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨Z2522,Z5980,Z2522,Z2522⟩,⟨Z3452,Z6753,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3505,Z6821,(R u65 Z24 65)⟩,⟨(R u93 Z1070 93),(R Z4781 u72 72),(R Z7522 u98 98),(R u93 Z1070 93)⟩,⟨Z1737,Z5499,Z1737,Z1737⟩,⟨(R u49 Z2587 49),Z6030,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3763,Z6951,(R u65 Z239 65)⟩,⟨Z1203,(R (R Z4879 u72 72) u103 103),(R Z7805 u116 116),Z1203⟩,⟨Z1970,Z5612,Z1970,Z1970⟩,⟨Z2820,(R Z6194 u98 98),Z2820,Z2820⟩⟩,⟨⟨Z459,(R Z4122 u78 78),Z7086,Z459⟩,⟨Z1358,(R Z5148 u78 78),Z1358,Z1358⟩,⟨(R Z2185 u108 108),Z5722,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2993,Z6430,Z2993,Z2993⟩⟩,⟨⟨(R u80 Z755 80),Z4514,(R Z7278 u116 116),(R u80 Z755 80)⟩,⟨(R u93 Z1487 93),Z5281,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2339 45),(R Z5835 u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3208 u128 128),Z6610,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3566,(R Z6857 u116 116),(R u1 Z42 1)⟩,⟨Z1116,(R Z4816 u72 72),Z7625,Z1116⟩,⟨Z1819,(R (R Z5531 u63 63) u127 127),Z1819,Z1819⟩,⟨(R Z2653 u20 20),Z6066,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R Z296 u72 72),Z3823,Z6979,(R Z296 u72 72)⟩,⟨Z1231,(R (R (R Z4900 u63 63) u72 72) u127 127),Z1231,Z1231⟩,⟨Z1998,Z5643,Z1998,Z1998⟩,⟨(R u64 Z2851 64),Z6248,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u12 Z513 12),(R (R (R Z4186 u63 63) u78 78) u127 127),Z7124,(R u12 Z513 12)⟩,⟨Z1394,(R Z5173 u78 78),Z1394,Z1394⟩,⟨(R Z2236 u108 108),Z5748,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3041,(R Z6470 u116 116),Z3041,Z3041⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4594,Z7323,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1504 29),(R (R Z5312 u63 63) u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2435,(R (R Z5861 u63 63) u127 127),Z2435,Z2435⟩,⟨Z3319,Z6683,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3632,(R Z6895 u116 116),(R u1 Z99 1)⟩,⟨Z1142,(R (R (R Z4837 u63 63) u72 72) u127 127),(R Z7675 u116 116),Z1142⟩,⟨(R u44 Z1835 44),(R Z5561 u103 103),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2754,Z6114,Z2754,Z2754⟩⟩,⟨⟨Z340,Z3878,(R Z7003 u116 116),Z340⟩,⟨(R u93 Z1287 93),(R Z5097 u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2044,(R (R Z5671 u63 63) u127 127),Z2044,Z2044⟩,⟨(R (R Z2892 u116 116) u128 128),Z6284,(R (R Z2892 u116 116) u128 128),(R (R Z2892 u116 116) u128 128)⟩⟩,⟨⟨(R Z562 u76 76),Z4334,Z7202,(R Z562 u76 76)⟩,⟨Z1413,Z5212,Z1413,Z1413⟩,⟨(R u44 Z2263 44),(R (R Z5773 u63 63) u127 127),(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨(R u44 Z3060 44),(R Z6512 u116 116),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨Z936,(R (R Z4690 u63 63) u127 127),(R Z7364 u116 116),Z936⟩,⟨(R u29 Z1555 29),Z5443,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2509 113),Z5935,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3382,Z6726,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z139,Z3680,Z6915,Z139⟩,⟨Z1172,(R (R (R Z4858 u63 63) u72 72) u127 127),(R Z7721 u116 116),Z1172⟩,⟨Z1924,(R (R Z5585 u63 63) u127 127),Z1924,Z1924⟩,⟨Z2778,Z6156,Z2778,Z2778⟩⟩,⟨⟨Z369,(R Z4010 u72 72),Z7048,Z369⟩,⟨Z1336,(R Z5122 u78 78),Z1336,Z1336⟩,⟨(R u45 Z2095 45),Z5702,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2970,Z6384,Z2970,Z2970⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4418 u63 63) u127 127),Z7234,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u84 Z1448 84),Z5245,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u109 Z2321 109),Z5804,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R (R Z3103 u108 108) u116 116) u128 128),(R Z6560 u98 98),(R (R (R Z3103 u108 108) u116 116) u128 128),(R (R (R Z3103 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u84 Z1017 84),(R (R Z4755 u72 72) u78 78),Z7497,(R u84 Z1017 84)⟩,⟨(R u80 Z1640 80),(R (R Z5472 u63 63) u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2526 49),Z5988,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3458,Z6762,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3531,Z6830,(R u65 Z28 65)⟩,⟨(R u93 Z1083 93),(R Z4800 u72 72),Z7531,(R u93 Z1083 93)⟩,⟨Z1788,Z5503,Z1788,Z1788⟩,⟨(R u49 Z2591 49),Z6038,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z255,Z3774,Z6959,Z255⟩,⟨Z1210,(R Z4883 u72 72),(R Z7833 u116 116),Z1210⟩,⟨Z1974,Z5618,Z1974,Z1974⟩,⟨(R (R Z2837 u103 103) u127 127),Z6202,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u12 Z472 12),(R Z4136 u78 78),Z7092,(R u12 Z472 12)⟩,⟨Z1368,(R (R Z5157 u78 78) u103 103),Z1368,Z1368⟩,⟨Z2189,(R Z5729 u103 103),Z2189,Z2189⟩,⟨Z2997,Z6438,Z2997,Z2997⟩⟩,⟨⟨Z776,Z4530,Z7284,Z776⟩,⟨(R u93 Z1491 93),(R Z5288 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2360 109),Z5843,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 Z3277 64),(R Z6658 u116 116),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3578,(R Z6872 u116 116),(R u65 Z62 65)⟩,⟨Z1121,(R Z4820 u72 72),(R Z7637 u116 116),Z1121⟩,⟨(R u44 Z1823 44),Z5538,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2713 113),(R Z6078 u116 116),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z300,Z3843,Z6984,Z300⟩,⟨(R u84 Z1238 84),(R Z5058 u78 78),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2030,Z5648,Z2030,Z2030⟩,⟨Z2856,(R Z6256 u98 98),Z2856,Z2856⟩⟩,⟨⟨Z524,Z4202,(R Z7133 u98 98),Z524⟩,⟨Z1401,(R (R (R Z5177 u63 63) u78 78) u127 127),Z1401,Z1401⟩,⟨(R Z2240 u108 108),(R (R Z5752 u63 63) u127 127),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3048 u127 127),Z6478,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R Z906 u20 20),Z4616,(R Z7337 u116 116),(R Z906 u20 20)⟩,⟨(R u29 Z1508 29),Z5425,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u80 Z2476 80),(R (R Z5865 u63 63) u127 127),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3328,Z6696,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3639,Z6901,(R u1 Z103 1)⟩,⟨Z1146,(R Z4842 u72 72),(R Z7688 u98 98),Z1146⟩,⟨Z1851,Z5567,Z1851,Z1851⟩,⟨Z2763,Z6124,Z2763,Z2763⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3888,Z7011,(R (R Z349 u72 72) u103 103)⟩,⟨Z1304,(R (R (R Z5101 u63 63) u78 78) u127 127),Z1304,Z1304⟩,⟨Z2049,(R Z5682 u103 103),Z2049,Z2049⟩,⟨(R u113 Z2921 113),Z6352,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z568 12),Z4342,Z7206,(R u12 Z568 12)⟩,⟨(R u12 Z1419 12),Z5220,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2303 45),Z5780,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 (R u44 Z3064 44) 64),Z6520,(R u64 (R u44 Z3064 44) 64),(R u64 (R u44 Z3064 44) 64)⟩⟩,⟨⟨(R Z959 u20 20),Z4714,Z7375,(R Z959 u20 20)⟩,⟨(R u29 Z1567 29),(R (R Z5453 u63 63) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2513 113),Z5958,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3393,Z6737,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3689,Z6921,(R u84 Z177 84)⟩,⟨Z1184,(R Z4862 u72 72),(R Z7739 u98 98),Z1184⟩,⟨Z1940,Z5595,Z1940,Z1940⟩,⟨Z2782,Z6164,Z2782,Z2782⟩⟩,⟨⟨(R Z377 u16 16),(R Z4016 u72 72),Z7056,(R Z377 u16 16)⟩,⟨Z1345,(R Z5127 u78 78),Z1345,Z1345⟩,⟨(R u109 Z2121 109),(R (R Z5706 u63 63) u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2978,Z6394,Z2978,Z2978⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4449,Z7244,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u84 Z1457 84),Z5253,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u109 Z2325 109),(R (R Z5813 u63 63) u127 127),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6572,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u84 Z1023 84),(R (R Z4761 u72 72) u78 78),Z7503,(R u84 Z1023 84)⟩,⟨(R Z1654 u128 128),Z5476,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2530 49),Z5996,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3464,(R Z6769 u98 98),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3493,Z6777,(R u1 Z11 1)⟩,⟨(R (R u84 Z1037 84) u116 116),(R Z4769 u72 72),Z7510,(R (R u84 Z1037 84) u116 116)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5483 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2557 113),Z6012,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3729,Z6928,(R u1 Z207 1)⟩,⟨Z1195,(R (R Z4868 u72 72) u103 103),(R Z7761 u98 98),Z1195⟩,⟨Z1949,Z5603,Z1949,Z1949⟩,⟨Z2787,Z6182,Z2787,Z2787⟩⟩,⟨⟨Z429,(R Z4034 u72 72),Z7063,Z429⟩,⟨Z1350,(R Z5139 u78 78),Z1350,Z1350⟩,⟨(R u44 Z2150 44),Z5711,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2985,(R Z6412 u98 98),Z2985,Z2985⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4468 u63 63) u127 127),(R Z7254 u98 98),(R Z695 u16 16)⟩,⟨(R u29 Z1474 29),Z5270,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2332 45),(R (R (R Z5822 u63 63) u103 103) u127 127),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3158,Z6586,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3542,(R Z6840 u98 98),(R u65 Z34 65)⟩,⟨Z1101,(R Z4806 u72 72),Z7542,Z1101⟩,⟨Z1811,(R (R Z5508 u63 63) u127 127),Z1811,Z1811⟩,⟨(R u113 Z2616 113),Z6054,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z267,Z3799,Z6966,Z267⟩,⟨Z1221,(R Z4889 u72 72),Z1221,Z1221⟩,⟨Z1984,(R (R (R Z5631 u63 63) u103 103) u127 127),Z1984,Z1984⟩,⟨(R u64 Z2842 64),Z6222,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4156 u78 78),(R Z7112 u116 116),(R (R Z506 u76 76) u78 78)⟩,⟨Z1381,(R Z5162 u78 78),Z1381,Z1381⟩,⟨Z2229,Z5740,Z2229,Z2229⟩,⟨(R Z3021 u63 63),Z6452,(R Z3021 u63 63),(R Z3021 u63 63)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4553,Z7309,(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1497 93),(R (R Z5297 u63 63) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2386 45),(R (R Z5849 u63 63) u127 127),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 Z3282 64),(R Z6668 u116 116),(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3613,Z6887,(R u65 Z69 65)⟩,⟨Z1133,(R (R (R Z4825 u63 63) u72 72) u127 127),Z7652,Z1133⟩,⟨Z1828,Z5545,Z1828,Z1828⟩,⟨Z2742,Z6084,Z2742,Z2742⟩⟩,⟨⟨Z310,Z3857,Z6990,Z310⟩,⟨Z1254,(R (R (R Z5072 u63 63) u78 78) u127 127),Z1254,Z1254⟩,⟨Z2036,Z5657,Z2036,Z2036⟩,⟨Z2869,(R Z6270 u116 116),Z2869,Z2869⟩⟩,⟨⟨Z554,Z4238,(R Z7158 u116 116),Z554⟩,⟨Z1406,(R Z5187 u78 78),Z1406,Z1406⟩,⟨(R u44 (R u12 Z2252 12) 44),(R Z5763 u103 103),(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨(R u64 Z3053 64),Z6488,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R u84 Z922 84),(R (R (R Z4646 u63 63) u103 103) u127 127),(R Z7347 u116 116),(R u84 Z922 84)⟩,⟨(R u93 Z1530 93),Z5433,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2495 49),(R (R Z5870 u63 63) u127 127),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3352,Z6718,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3649,(R Z6907 u98 98),(R u65 Z118 65)⟩,⟨Z1154,(R Z4849 u72 72),Z7697,Z1154⟩,⟨(R (R (R Z1870 u98 98) u108 108) u116 116),(R (R Z5576 u63 63) u127 127),(R (R (R Z1870 u98 98) u108 108) u116 116),(R (R (R Z1870 u98 98) u108 108) u116 116)⟩,⟨Z2771,Z6134,Z2771,Z2771⟩⟩,⟨⟨Z356,(R Z3992 u72 72),(R Z7025 u116 116),Z356⟩,⟨Z1322,(R Z5112 u78 78),Z1322,Z1322⟩,⟨Z2068,Z5690,Z2068,Z2068⟩,⟨(R u113 Z2939 113),(R Z6362 u98 98),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z4368 u63 63) u127 127),Z7216,(R u12 Z579 12)⟩,⟨(R u12 Z1429 12),Z5229,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u109 Z2314 109),(R Z5791 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 Z3070 64),(R Z6538 u98 98),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u84 Z969 84),(R (R Z4726 u63 63) u127 127),Z7393,(R u84 Z969 84)⟩,⟨(R u93 Z1591 93),Z5461,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2518 113),Z5968,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3433,Z6748,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3500,(R Z6812 u116 116),(R u65 Z21 65)⟩,⟨(R (R u84 Z1041 84) u116 116),(R Z4775 u72 72),(R Z7516 u116 116),(R (R u84 Z1041 84) u116 116)⟩,⟨Z1734,Z5492,Z1734,Z1734⟩,⟨(R u49 Z2577 49),Z6020,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3738,Z6948,(R u65 Z227 65)⟩,⟨Z1199,(R Z4874 u72 72),Z7789,Z1199⟩,⟨Z1960,Z5608,Z1960,Z1960⟩,⟨(R Z2811 u63 63),Z6190,(R Z2811 u63 63),(R Z2811 u63 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4044 u72 72),Z7083,(R u65 Z446 65)⟩,⟨Z1355,(R Z5145 u78 78),Z1355,Z1355⟩,⟨Z2181,(R Z5717 u103 103),Z2181,Z2181⟩,⟨Z2989,Z6420,Z2989,Z2989⟩⟩,⟨⟨(R Z746 u16 16),Z4502,(R Z7266 u116 116),(R Z746 u16 16)⟩,⟨(R u93 Z1484 93),Z5275,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2336 45),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3205 u128 128),Z6594,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3548,(R Z6846 u98 98),(R u1 Z38 1)⟩,⟨Z1111,(R (R (R Z4812 u63 63) u72 72) u127 127),(R Z7554 u116 116),Z1111⟩,⟨Z1815,Z5522,Z1815,Z1815⟩,⟨(R Z2650 u20 20),Z6060,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z292,Z3816,Z6974,Z292⟩,⟨(R Z1227 u20 20),(R (R (R Z4897 u63 63) u72 72) u127 127),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z1994,Z5636,Z1994,Z1994⟩,⟨Z2847,Z6242,Z2847,Z2847⟩⟩,⟨⟨(R Z510 u78 78),(R Z4178 u78 78),Z7120,(R Z510 u78 78)⟩,⟨Z1388,(R (R Z5169 u78 78) u103 103),Z1388,Z1388⟩,⟨Z2233,Z5745,Z2233,Z2233⟩,⟨Z3033,Z6460,Z3033,Z3033⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4582,(R Z7314 u116 116),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1501 29),(R (R Z5309 u63 63) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2409 109),Z5854,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u64 (R Z3289 u63 63) 64),Z6680,(R u64 (R Z3289 u63 63) 64),(R u64 (R Z3289 u63 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3617,(R Z6891 u98 98),(R u1 Z90 1)⟩,⟨Z1139,(R Z4831 u72 72),Z7663,Z1139⟩,⟨(R u44 Z1832 44),Z5556,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2750,Z6102,Z2750,Z2750⟩⟩,⟨⟨Z323,Z3875,(R Z6996 u98 98),Z323⟩,⟨(R u29 Z1267 29),(R Z5092 u78 78),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2040,(R Z5664 u103 103),Z2040,Z2040⟩,⟨(R (R Z2887 u116 116) u128 128),Z6278,(R (R Z2887 u116 116) u128 128),(R (R Z2887 u116 116) u128 128)⟩⟩,⟨⟨(R Z559 u76 76),Z4326,Z7176,(R Z559 u76 76)⟩,⟨Z1410,(R (R (R Z5191 u63 63) u78 78) u127 127),Z1410,Z1410⟩,⟨(R u44 (R u12 Z2260 12) 44),Z5770,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨(R u64 Z3057 64),Z6500,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z926,(R (R Z4670 u63 63) u127 127),(R (R Z7356 u98 98) u116 116),Z926⟩,⟨(R Z1552 u78 78),Z5440,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2506 113),Z5883,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3361,Z6722,Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3675,Z6912,(R u65 Z128 65)⟩,⟨Z1165,(R Z4855 u72 72),Z7709,Z1165⟩,⟨(R u109 Z1906 109),(R (R Z5580 u63 63) u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2775,(R Z6148 u116 116),Z2775,Z2775⟩⟩,⟨⟨Z363,(R Z4006 u72 72),Z7039,Z363⟩,⟨Z1329,(R Z5118 u78 78),Z1329,Z1329⟩,⟨(R (R Z2080 u72 72) u103 103),Z5698,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2959,Z6372,Z2959,Z2959⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4401,Z7230,(R (R u12 Z586 12) u16 16)⟩,⟨Z1443,Z5240,Z1443,Z1443⟩,⟨(R u109 Z2318 109),Z5799,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R (R Z3099 u108 108) u116 116) u128 128),(R Z6554 u98 98),(R (R (R Z3099 u108 108) u116 116) u128 128),(R (R (R Z3099 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z980,(R (R Z4751 u72 72) u78 78),Z7492,Z980⟩,⟨(R u64 Z1624 64),Z5466,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2523 49),Z5982,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3454,(R Z6754 u98 98),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3506,(R Z6823 u116 116),(R u65 Z25 65)⟩,⟨(R u93 Z1076 93),(R Z4782 u72 72),(R Z7523 u98 98),(R u93 Z1076 93)⟩,⟨Z1765,Z5500,Z1765,Z1765⟩,⟨(R u49 Z2588 49),Z6034,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z244,Z3765,(R Z6953 u116 116),Z244⟩,⟨Z1204,(R (R Z4880 u72 72) u103 103),(R Z7806 u116 116),Z1204⟩,⟨(R Z1971 u98 98),Z5613,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z6196 u98 98),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z465,(R Z4130 u78 78),Z7087,Z465⟩,⟨Z1359,(R Z5150 u78 78),Z1359,Z1359⟩,⟨(R (R Z2186 u98 98) u108 108),(R (R Z5724 u63 63) u127 127),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨Z2994,Z6432,Z2994,Z2994⟩⟩,⟨⟨(R u80 Z756 80),Z4516,(R Z7279 u116 116),(R u80 Z756 80)⟩,⟨(R u93 Z1488 93),Z5283,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2356 109),(R (R (R Z5836 u63 63) u103 103) u127 127),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3209,Z6614,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3572,Z6858,(R u1 Z43 1)⟩,⟨Z1118,(R Z4817 u72 72),(R Z7633 u98 98),Z1118⟩,⟨(R u44 Z1820 44),Z5532,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2654 u20 20),Z6068,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3830,Z6980,(R (R Z297 u72 72) u78 78)⟩,⟨(R u84 Z1232 84),(R Z4901 u72 72),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1999,Z5644,Z1999,Z1999⟩,⟨Z2853,Z6250,Z2853,Z2853⟩⟩,⟨⟨(R u12 Z518 12),(R (R (R Z4188 u63 63) u78 78) u127 127),(R Z7128 u98 98),(R u12 Z518 12)⟩,⟨Z1395,(R Z5174 u78 78),Z1395,Z1395⟩,⟨(R Z2237 u108 108),(R (R Z5749 u63 63) u127 127),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3045,(R Z6472 u116 116),Z3045,Z3045⟩⟩,⟨⟨Z883,Z4608,Z7324,Z883⟩,⟨(R u29 Z1505 29),Z5420,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u64 (R u44 Z2441 44) 64),(R (R Z5862 u63 63) u127 127),(R u64 (R u44 Z2441 44) 64),(R u64 (R u44 Z2441 44) 64)⟩,⟨Z3320,Z6684,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3633,Z6896,(R u1 Z100 1)⟩,⟨Z1143,(R Z4838 u72 72),(R Z7676 u116 116),Z1143⟩,⟨(R u44 Z1836 44),(R Z5562 u103 103),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2755,Z6118,Z2755,Z2755⟩⟩,⟨⟨Z343,Z3879,Z7004,Z343⟩,⟨(R u93 Z1292 93),(R Z5098 u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2045,Z5674,Z2045,Z2045⟩,⟨Z2893,Z6286,Z2893,Z2893⟩⟩,⟨⟨(R Z563 u76 76),Z4336,Z7203,(R Z563 u76 76)⟩,⟨Z1414,Z5213,Z1414,Z1414⟩,⟨(R u45 Z2297 45),Z5774,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3061,Z6514,Z3061,Z3061⟩⟩,⟨⟨Z953,(R (R Z4706 u63 63) u127 127),Z7368,Z953⟩,⟨(R u29 Z1556 29),Z5445,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2510 113),Z5939,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3384,Z6729,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z141,Z3682,Z6918,Z141⟩,⟨Z1177,(R Z4859 u72 72),Z7725,Z1177⟩,⟨Z1931,(R (R Z5586 u63 63) u127 127),Z1931,Z1931⟩,⟨Z2779,Z6158,Z2779,Z2779⟩⟩,⟨⟨Z372,(R Z4012 u72 72),Z7049,Z372⟩,⟨Z1337,(R Z5124 u78 78),Z1337,Z1337⟩,⟨(R u109 Z2110 109),Z5703,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2973,Z6386,Z2973,Z2973⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4422,(R Z7238 u98 98),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u84 Z1450 84),(R (R Z5246 u63 63) u127 127),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2322 109),(R (R Z5806 u63 63) u127 127),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R (R Z3104 u108 108) u116 116) u128 128),(R Z6562 u98 98),(R (R (R Z3104 u108 108) u116 116) u128 128),(R (R (R Z3104 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u84 Z1018 84),(R (R Z4756 u72 72) u78 78),Z7498,(R u84 Z1018 84)⟩,⟨(R u80 Z1644 80),(R Z5473 u103 103),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2527 49),(R Z5990 u98 98),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3460,Z6766,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3533,Z6831,(R u65 Z29 65)⟩,⟨(R u93 Z1088 93),(R Z4802 u72 72),(R Z7533 u116 116),(R u93 Z1088 93)⟩,⟨Z1789,Z5504,Z1789,Z1789⟩,⟨(R u113 Z2612 113),Z6046,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z258,Z3793,Z6960,Z258⟩,⟨Z1211,(R Z4885 u72 72),(R Z7835 u116 116),Z1211⟩,⟨(R Z1975 u98 98),Z5620,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z6210 u116 116),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4138 u78 78),Z7093,(R u12 Z475 12)⟩,⟨Z1369,(R Z5158 u78 78),Z1369,Z1369⟩,⟨(R u44 Z2197 44),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2998,Z6440,Z2998,Z2998⟩⟩,⟨⟨(R u80 Z813 80),Z4538,Z7285,(R u80 Z813 80)⟩,⟨(R u93 Z1492 93),(R Z5289 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2361 109),Z5844,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 Z3278 64),(R Z6660 u116 116),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3589,Z6874,(R u65 Z63 65)⟩,⟨Z1124,(R Z4821 u72 72),Z7641,Z1124⟩,⟨Z1824,(R (R Z5541 u63 63) u127 127),Z1824,Z1824⟩,⟨(R u113 Z2714 113),(R Z6079 u116 116),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z303,Z3847,(R Z6986 u116 116),Z303⟩,⟨(R u84 Z1240 84),(R Z5059 u78 78),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2031,(R (R Z5649 u63 63) u127 127),Z2031,Z2031⟩,⟨(R u64 Z2857 64),Z6258,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z528,Z4206,Z7137,Z528⟩,⟨Z1402,(R Z5180 u78 78),Z1402,Z1402⟩,⟨Z2241,(R Z5753 u103 103),Z2241,Z2241⟩,⟨Z3049,Z6480,Z3049,Z3049⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4618 u63 63) u127 127),Z7338,(R Z907 u20 20)⟩,⟨(R u29 Z1509 29),Z5426,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2482 u108 108) u128 128),Z5866,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3335,Z6704,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3641,Z6903,(R u1 Z104 1)⟩,⟨Z1147,(R Z4843 u72 72),(R Z7689 u98 98),Z1147⟩,⟨(R (R (R Z1865 u98 98) u108 108) u116 116),Z5568,(R (R (R Z1865 u98 98) u108 108) u116 116),(R (R (R Z1865 u98 98) u108 108) u116 116)⟩,⟨Z2764,Z6126,Z2764,Z2764⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3889,Z7013,(R (R Z350 u72 72) u103 103)⟩,⟨Z1307,(R Z5104 u78 78),Z1307,Z1307⟩,⟨Z2050,(R Z5683 u103 103),Z2050,Z2050⟩,⟨(R u113 Z2927 113),Z6354,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4356,Z7207,(R u44 (R u12 Z569 12) 44)⟩,⟨Z1420,(R (R Z5221 u63 63) u127 127),Z1420,Z1420⟩,⟨(R u45 Z2306 45),(R (R Z5782 u63 63) u127 127),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u44 Z3066 44),Z6524,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R Z960 u20 20),Z4716,(R Z7383 u116 116),(R Z960 u20 20)⟩,⟨(R u93 Z1580 93),Z5454,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2514 113),Z5960,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3395,(R Z6738 u98 98),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3691,(R Z6922 u98 98),(R u84 Z183 84)⟩,⟨Z1186,(R Z4863 u72 72),(R (R Z7742 u98 98) u116 116),Z1186⟩,⟨Z1943,(R (R Z5597 u63 63) u127 127),Z1943,Z1943⟩,⟨Z2783,Z6170,Z2783,Z2783⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4018 u72 72) u103 103),Z7057,(R Z378 u16 16)⟩,⟨Z1346,(R Z5129 u78 78),Z1346,Z1346⟩,⟨(R u109 Z2122 109),(R (R Z5707 u63 63) u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2979,Z6402,Z2979,Z2979⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4451,Z7245,(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1462 u76 76),(R (R Z5257 u63 63) u127 127),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2326 109),(R (R Z5815 u63 63) u127 127),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6578 u116 116),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u84 Z1026 84),(R (R Z4763 u72 72) u78 78),Z7504,(R u84 Z1026 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5478,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2531 49),Z5998,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3465,Z6770,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3495,Z6794,(R u1 Z18 1)⟩,⟨(R (R u84 Z1038 84) u116 116),(R Z4770 u72 72),(R Z7512 u98 98),(R (R u84 Z1038 84) u116 116)⟩,⟨Z1723,(R (R (R Z5487 u63 63) u103 103) u127 127),Z1723,Z1723⟩,⟨(R (R Z2574 u98 98) u116 116),Z6014,(R (R Z2574 u98 98) u116 116),(R (R Z2574 u98 98) u116 116)⟩⟩,⟨⟨Z218,Z3733,Z6930,Z218⟩,⟨Z1196,(R Z4871 u72 72),(R Z7770 u116 116),Z1196⟩,⟨Z1950,Z5605,Z1950,Z1950⟩,⟨Z2797,Z6184,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z434 65),(R Z4036 u72 72),Z7064,(R u65 Z434 65)⟩,⟨Z1352,(R Z5141 u78 78),Z1352,Z1352⟩,⟨(R u44 Z2151 44),Z5713,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2986,Z6414,Z2986,Z2986⟩⟩,⟨⟨Z696,Z4470,(R Z7255 u98 98),Z696⟩,⟨(R u29 Z1477 29),Z5271,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2333 45),(R Z5825 u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 Z3169 64),Z6588,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨Z35,Z3543,(R (R Z6842 u98 98) u116 116),Z35⟩,⟨Z1107,(R Z4809 u72 72),Z7543,Z1107⟩,⟨(R Z1812 u103 103),Z5516,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2617 113),Z6055,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z269,Z3800,Z6971,Z269⟩,⟨(R Z1223 u20 20),(R Z4891 u72 72),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1987,Z5632,Z1987,Z1987⟩,⟨Z2844,Z6224,Z2844,Z2844⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z4158 u78 78) u103 103),Z7113,(R (R Z507 u76 76) u78 78)⟩,⟨Z1383,(R Z5163 u78 78),Z1383,Z1383⟩,⟨Z2230,(R (R Z5742 u63 63) u127 127),Z2230,Z2230⟩,⟨Z3023,(R Z6454 u98 98),Z3023,Z3023⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),Z4556,(R Z7310 u98 98),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1498 93),Z5300,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2393 45),Z5850,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u64 Z3283 64),Z6674,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3614,Z6888,(R Z87 u98 98)⟩,⟨Z1134,(R Z4826 u72 72),(R Z7654 u116 116),Z1134⟩,⟨(R u44 Z1829 44),(R (R Z5550 u63 63) u127 127),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2744,Z6086,Z2744,Z2744⟩⟩,⟨⟨Z320,Z3861,(R Z6992 u98 98),Z320⟩,⟨(R u29 Z1255 29),(R Z5088 u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2037,Z5660,Z2037,Z2037⟩,⟨Z2870,(R Z6272 u116 116),Z2870,Z2870⟩⟩,⟨⟨Z555,(R (R Z4250 u63 63) u127 127),(R Z7159 u116 116),Z555⟩,⟨Z1407,(R Z5188 u78 78),Z1407,Z1407⟩,⟨(R u44 (R u12 Z2255 12) 44),(R Z5764 u103 103),(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z3054,(R Z6494 u98 98),Z3054,Z3054⟩⟩,⟨⟨(R u84 Z923 84),Z4662,Z7351,(R u84 Z923 84)⟩,⟨(R u93 Z1531 93),Z5434,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2496 49),(R (R Z5871 u63 63) u127 127),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3353,Z6719,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3651,Z6908,(R u65 Z125 65)⟩,⟨Z1155,(R (R Z4851 u72 72) u103 103),(R Z7699 u116 116),Z1155⟩,⟨(R u45 Z1873 45),Z5577,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2772,Z6136,Z2772,Z2772⟩⟩,⟨⟨Z357,(R Z3994 u72 72),Z7027,Z357⟩,⟨Z1323,(R (R (R Z5114 u63 63) u78 78) u127 127),Z1323,Z1323⟩,⟨Z2070,Z5691,Z2070,Z2070⟩,⟨Z2942,Z6366,Z2942,Z2942⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4380,Z7219,(R u44 (R u12 Z580 12) 44)⟩,⟨(R u12 Z1432 12),Z5231,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u109 Z2315 109),(R (R (R Z5795 u63 63) u103 103) u127 127),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 (R u44 Z3071 44) 64),(R (R Z6546 u98 98) u116 116),(R u64 (R u44 Z3071 44) 64),(R u64 (R u44 Z3071 44) 64)⟩⟩,⟨⟨(R u84 Z970 84),(R (R Z4728 u63 63) u127 127),Z7489,(R u84 Z970 84)⟩,⟨(R u93 Z1593 93),(R (R Z5463 u63 63) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2519 113),Z5974,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3434,Z6751,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3501,Z6818,(R u65 Z22 65)⟩,⟨Z1042,(R (R Z4776 u72 72) u103 103),Z7519,Z1042⟩,⟨Z1735,(R (R Z5493 u63 63) u127 127),Z1735,Z1735⟩,⟨(R u49 Z2578 49),Z6022,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3741,(R Z6949 u98 98),(R u65 Z232 65)⟩,⟨Z1200,(R (R (R Z4875 u63 63) u72 72) u127 127),(R Z7803 u116 116),Z1200⟩,⟨Z1965,(R Z5609 u103 103),Z1965,Z1965⟩,⟨(R Z2812 u63 63),Z6191,(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4046 u63 63) u72 72) u127 127),Z7084,(R u65 Z447 65)⟩,⟨Z1356,(R Z5146 u78 78),Z1356,Z1356⟩,⟨(R (R Z2183 u98 98) u108 108),Z5718,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨Z2991,(R Z6426 u116 116),Z2991,Z2991⟩⟩,⟨⟨(R Z747 u16 16),Z4506,Z7267,(R Z747 u16 16)⟩,⟨(R u93 Z1485 93),(R (R Z5276 u63 63) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2337 45),(R Z5832 u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3206 u128 128),(R Z6606 u116 116),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3551,Z6848,(R u1 Z39 1)⟩,⟨Z1112,(R Z4814 u72 72),(R Z7555 u116 116),Z1112⟩,⟨(R Z1817 u103 103),Z5526,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2651 u20 20),(R Z6062 u98 98),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3818,(R Z6976 u116 116),(R (R Z294 u72 72) u78 78)⟩,⟨(R u84 Z1228 84),(R Z4898 u72 72),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1995,(R (R Z5637 u63 63) u127 127),Z1995,Z1995⟩,⟨(R u64 Z2849 64),Z6244,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z4180 u78 78),(R Z7122 u116 116),(R (R Z511 u76 76) u78 78)⟩,⟨Z1391,(R (R (R (R Z5171 u63 63) u78 78) u103 103) u127 127),Z1391,Z1391⟩,⟨Z2234,(R (R Z5746 u63 63) u127 127),Z2234,Z2234⟩,⟨Z3034,Z6462,Z3034,Z3034⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4586 u63 63) u127 127),Z7318,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1502 29),Z5310,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2412 109),(R (R Z5856 u63 63) u127 127),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3317,Z6681,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3618,Z6892,(R u1 Z91 1)⟩,⟨Z1140,(R Z4835 u72 72),(R Z7673 u116 116),Z1140⟩,⟨(R u44 Z1833 44),(R (R Z5558 u63 63) u127 127),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2752,Z6106,Z2752,Z2752⟩⟩,⟨⟨Z325,Z3876,(R Z6999 u98 98),Z325⟩,⟨(R u93 Z1281 93),(R Z5093 u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2042,Z5667,Z2042,Z2042⟩,⟨(R (R Z2888 u116 116) u128 128),Z6280,(R (R Z2888 u116 116) u128 128),(R (R Z2888 u116 116) u128 128)⟩⟩,⟨⟨(R Z560 u76 76),Z4329,Z7177,(R Z560 u76 76)⟩,⟨Z1411,(R (R (R Z5192 u63 63) u78 78) u127 127),Z1411,Z1411⟩,⟨(R u44 (R u12 Z2261 12) 44),Z5771,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨(R u64 (R u44 Z3058 44) 64),Z6504,(R u64 (R u44 Z3058 44) 64),(R u64 (R u44 Z3058 44) 64)⟩⟩,⟨⟨Z927,(R (R Z4672 u63 63) u127 127),(R Z7360 u98 98),Z927⟩,⟨Z1553,Z5441,Z1553,Z1553⟩,⟨(R u113 Z2507 113),Z5899,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3373,Z6723,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3677,Z6913,(R u65 Z129 65)⟩,⟨Z1167,(R Z4856 u72 72),Z7710,Z1167⟩,⟨(R u109 Z1917 109),(R (R Z5583 u63 63) u127 127),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2776,Z6150,Z2776,Z2776⟩⟩,⟨⟨Z365,(R Z4008 u72 72),Z7042,Z365⟩,⟨Z1330,(R Z5120 u78 78),Z1330,Z1330⟩,⟨Z2083,Z5699,Z2083,Z2083⟩,⟨Z2962,(R Z6378 u116 116),Z2962,Z2962⟩⟩,⟨⟨Z618,Z4403,(R Z7232 u116 116),Z618⟩,⟨(R u84 Z1444 84),Z5241,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2319 109),Z5800,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3100 u116 116) u128 128),(R Z6556 u98 98),(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩⟩,⟨⟨Z988,(R (R Z4753 u72 72) u78 78),Z7493,Z988⟩,⟨(R Z1627 u16 16),Z5470,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2524 49),Z5984,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3455,(R Z6758 u116 116),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3527,Z6825,(R u65 Z26 65)⟩,⟨(R u93 Z1077 93),(R (R (R Z4783 u63 63) u72 72) u127 127),(R (R Z7525 u98 98) u116 116),(R u93 Z1077 93)⟩,⟨Z1770,Z5501,Z1770,Z1770⟩,⟨(R u49 Z2589 49),Z6035,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z247,Z3767,Z6954,Z247⟩,⟨Z1205,(R (R Z4881 u72 72) u103 103),Z7808,Z1205⟩,⟨(R Z1972 u98 98),Z5615,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R Z2835 u127 127),Z6198,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z466,(R Z4132 u78 78),(R Z7089 u116 116),Z466⟩,⟨Z1360,(R Z5153 u78 78),Z1360,Z1360⟩,⟨(R Z2187 u98 98),(R Z5726 u103 103),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2995,Z6434,Z2995,Z2995⟩⟩,⟨⟨(R u80 Z758 80),Z4518,(R Z7280 u116 116),(R u80 Z758 80)⟩,⟨(R u93 Z1489 93),(R (R Z5284 u63 63) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2357 109),(R (R (R Z5837 u63 63) u103 103) u127 127),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 Z3275 64),(R Z6654 u116 116),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3574,(R Z6869 u116 116),(R u1 Z44 1)⟩,⟨Z1119,(R (R Z4818 u72 72) u103 103),Z7634,Z1119⟩,⟨Z1821,Z5535,Z1821,Z1821⟩,⟨(R u49 Z2682 49),Z6070,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3837,(R Z6982 u98 98),(R Z298 u78 78)⟩,⟨(R u84 Z1234 84),(R (R (R Z4902 u63 63) u72 72) u127 127),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2001,Z5645,Z2001,Z2001⟩,⟨(R u64 Z2854 64),Z6252,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u12 Z519 12),Z4194,(R Z7129 u98 98),(R u12 Z519 12)⟩,⟨Z1396,(R Z5175 u78 78),Z1396,Z1396⟩,⟨(R Z2238 u108 108),Z5750,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3046 u127 127),Z6474,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨Z900,Z4612,Z7332,Z900⟩,⟨(R u29 Z1506 29),Z5421,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u64 (R u44 Z2452 44) 64),Z5863,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,⟨Z3325,Z6692,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3635,Z6897,(R u1 Z101 1)⟩,⟨Z1144,(R Z4839 u72 72),Z7678,Z1144⟩,⟨Z1837,(R Z5563 u103 103),Z1837,Z1837⟩,⟨Z2757,Z6120,Z2757,Z2757⟩⟩,⟨⟨(R Z347 u72 72),Z3881,Z7005,(R Z347 u72 72)⟩,⟨(R u93 Z1293 93),(R Z5099 u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2046,Z5675,Z2046,Z2046⟩,⟨(R u49 Z2895 49),Z6288,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z564,(R Z4338 u103 103),Z7204,Z564⟩,⟨(R u12 Z1416 12),Z5216,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2299 45),Z5777,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u44 Z3062 44),Z6516,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z4708 u63 63) u127 127),(R Z7371 u116 116),(R Z957 u20 20)⟩,⟨(R u29 Z1564 29),Z5449,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2511 113),Z5954,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3385,Z6731,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3684,Z6919,(R u12 Z159 12)⟩,⟨Z1180,(R (R Z4860 u72 72) u103 103),(R Z7733 u98 98),Z1180⟩,⟨Z1936,Z5587,Z1936,Z1936⟩,⟨Z2780,Z6160,Z2780,Z2780⟩⟩,⟨⟨(R Z374 u16 16),(R Z4013 u72 72),Z7054,(R Z374 u16 16)⟩,⟨Z1341,(R Z5125 u78 78),Z1341,Z1341⟩,⟨(R u109 Z2115 109),(R (R Z5704 u63 63) u127 127),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2975,Z6390,Z2975,Z2975⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4426,Z7240,(R u45 (R u29 Z638 29) 45)⟩,⟨Z1452,Z5249,Z1452,Z1452⟩,⟨(R u109 Z2323 109),Z5807,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3105,(R Z6564 u98 98),Z3105,Z3105⟩⟩,⟨⟨(R u84 Z1020 84),(R (R Z4758 u72 72) u78 78),Z7501,(R u84 Z1020 84)⟩,⟨(R u80 Z1646 80),Z5474,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2528 49),(R Z5992 u98 98),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3462,Z6767,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3536,(R Z6833 u116 116),(R u65 Z30 65)⟩,⟨Z1091,(R Z4803 u72 72),Z7535,Z1091⟩,⟨Z1791,(R (R Z5505 u63 63) u127 127),Z1791,Z1791⟩,⟨(R u113 Z2613 113),Z6048,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z261,Z3794,(R Z6961 u98 98),Z261⟩,⟨Z1215,(R Z4886 u72 72),(R Z7840 u116 116),Z1215⟩,⟨(R Z1976 u98 98),(R (R Z5624 u63 63) u127 127),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6212 u116 116),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z478,(R Z4142 u78 78),Z7098,Z478⟩,⟨Z1374,(R Z5159 u78 78),Z1374,Z1374⟩,⟨(R u44 Z2198 44),Z5735,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2999,Z6442,Z2999,Z2999⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),Z4542,Z7290,(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1493 93),(R (R (R Z5291 u63 63) u103 103) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2363 109),(R (R Z5846 u63 63) u127 127),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 Z3279 64),(R Z6662 u116 116),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3591,Z6876,(R u65 Z64 65)⟩,⟨Z1125,(R Z4822 u72 72),(R Z7643 u98 98),Z1125⟩,⟨Z1825,Z5542,Z1825,Z1825⟩,⟨(R u113 Z2719 113),(R Z6080 u116 116),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z304,Z3850,Z6987,Z304⟩,⟨Z1242,(R Z5061 u78 78),Z1242,Z1242⟩,⟨Z2032,(R (R Z5651 u63 63) u127 127),Z2032,Z2032⟩,⟨(R u64 Z2858 64),Z6260,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z531,Z4214,(R Z7139 u116 116),Z531⟩,⟨Z1403,(R (R (R Z5182 u63 63) u78 78) u127 127),Z1403,Z1403⟩,⟨(R u44 (R u12 Z2246 12) 44),Z5754,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨(R Z3050 u127 127),Z6482,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨Z908,(R Z4626 u103 103),Z7339,Z908⟩,⟨(R u29 Z1510 29),Z5427,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2490 49),(R (R Z5867 u63 63) u127 127),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3337,Z6713,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3642,Z6904,(R u65 Z115 65)⟩,⟨Z1148,(R Z4846 u72 72),(R (R Z7691 u98 98) u116 116),Z1148⟩,⟨(R (R Z1867 u98 98) u116 116),Z5569,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨Z2768,Z6128,Z2768,Z2768⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3890,(R Z7022 u116 116),(R (R Z351 u72 72) u103 103)⟩,⟨Z1315,(R Z5105 u78 78),Z1315,Z1315⟩,⟨Z2055,(R (R (R Z5686 u63 63) u103 103) u127 127),Z2055,Z2055⟩,⟨(R u113 Z2928 113),Z6356,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z573 12),Z4358,(R Z7209 u116 116),(R u12 Z573 12)⟩,⟨(R u12 Z1423 12),Z5223,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u45 Z2309 45),(R (R Z5785 u63 63) u127 127),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3067,Z6528,Z3067,Z3067⟩⟩,⟨⟨Z962,(R (R Z4718 u63 63) u127 127),(R Z7384 u116 116),Z962⟩,⟨(R u93 Z1581 93),Z5455,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2515 113),Z5962,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3397,Z6740,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3694,Z6924,(R (R Z189 u72 72) u76 76)⟩,⟨Z1190,(R Z4865 u72 72),(R Z7746 u98 98),Z1190⟩,⟨Z1946,Z5598,Z1946,Z1946⟩,⟨Z2784,Z6172,Z2784,Z2784⟩⟩,⟨⟨(R Z379 u16 16),(R Z4022 u72 72),Z7059,(R Z379 u16 16)⟩,⟨Z1347,(R Z5133 u78 78),Z1347,Z1347⟩,⟨(R u109 Z2128 109),Z5708,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2982,Z6404,Z2982,Z2982⟩⟩,⟨⟨(R Z692 u16 16),Z4458,(R Z7248 u98 98),(R Z692 u16 16)⟩,⟨(R u29 Z1468 29),(R (R Z5267 u63 63) u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2328 109),(R (R Z5816 u63 63) u127 127),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6580 u116 116),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u84 Z1027 84),(R (R Z4765 u72 72) u78 78),(R Z7506 u116 116),(R u84 Z1027 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5479,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2532 49),(R Z6006 u116 116),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3488,Z6771,Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36508 ok36508)
