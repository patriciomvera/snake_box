import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s38587 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1711438234930479164) (lf 57349) (lf 57349)) (node (lf 4362330137) (lf 963857187447791646) (lf 4362330137) (lf 4362330137)) (node (lf 1564861) (lf 8265006136212335362102) (lf 1564861) (lf 1564861)) (node (lf 1827027) (lf 1130531062167699512) (lf 1827027) (lf 1827027))) (node (node (lf 9740205143286557491204) (lf 3326231) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15637815433) (lf 95667712540696) (lf 15637815433) (lf 15637815433)) (node (lf 9445602264933595545776) (lf 1130533257969762312) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 106994141370981130044981282) (lf 1130538762238869612) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 14161207443) (lf 3490125) (lf 14161207443) (lf 14161207443)) (node (lf 131403519221903) (lf 16107601972) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535388921925) (lf 1107970730014720014) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449976939) (lf 9445480645749396258838) (lf 7449976939) (lf 7449976939))) (node (node (lf 7896026205551422750854) (lf 3383707) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1499191) (lf 7527046286976412385308) (lf 1499191) (lf 1499191)) (node (lf 16309199059) (lf 1130517866685792292) (lf 16309199059) (lf 16309199059)) (node (lf 141303419117745) (lf 1107993268392230980) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 1335431) (lf 2105473) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 1144008871808360492) (lf 1351717) (lf 1351717)) (node (lf 1548349) (lf 8265096213702441074752) (lf 1548349) (lf 1548349)) (node (lf 6241820701) (lf 1130531062973005892) (lf 6241820701) (lf 6241820701))) (node (node (lf 13624254603) (lf 3227943) (lf 13624254603) (lf 13624254603)) (node (lf 15772016811) (lf 105563585773596) (lf 15772016811) (lf 15772016811)) (node (lf 125907840344261) (lf 1130494775330652172) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852630117) (lf 9445408580458776805384) (lf 7852630117) (lf 7852630117))) (node (node (lf 86321931657349) (lf 3359067) (lf 86321931657349) (lf 86321931657349)) (node (lf 167130062790702) (lf 139650862661696) (lf 167130062790702) (lf 167130062790702)) (node (lf 112713566560397) (lf 882790749048438804) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057627309) (lf 7674674287159932289060) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 48929945329673) (lf 12080930868) (lf 48929945329673) (lf 48929945329673)) (node (lf 93696104730988573316399126) (lf 9371810767442782191646) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 102762974726248130400518164) (lf 1130500274633703462) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7852433461) (lf 9076861061328427384936) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 10000343173) (lf 3162371) (lf 10000343173) (lf 10000343173)) (node (lf 30239724199943) (lf 1008906378532118582) (lf 30239724199943) (lf 30239724199943)) (node (lf 12684992669) (lf 1144046260975550548) (lf 12684992669) (lf 12684992669)) (node (lf 1843423) (lf 1062963871671484496) (lf 1843423) (lf 1843423))) (node (node (lf 95118293049477) (lf 3424565) (lf 95118293049477) (lf 95118293049477)) (node (lf 90673421238059478307651596) (lf 117658348077086) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1892567) (lf 1130534357749841932) (lf 1892567) (lf 1892567)) (node (lf 9003074085041038983332) (lf 9445408582657800060940) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1237015) (lf 3211625) (lf 1237015) (lf 1237015)) (node (lf 12282405043) (lf 16107880534) (lf 12282405043) (lf 12282405043)) (node (lf 1827025) (lf 1153059503249293332) (lf 1827025) (lf 1827025)) (node (lf 140203907735783) (lf 882796792335859750) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1269787) (lf 15033720928) (lf 1269787) (lf 1269787)) (node (lf 35737953558581) (lf 1080973873275011116) (lf 35737953558581) (lf 35737953558581)) (node (lf 103367511432038939215151126) (lf 1107976778201088038) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16577880279))) (node (node (node (lf 2617434119) (lf 3326217) (lf 2617434119) (lf 2617434119)) (node (lf 11208532105) (lf 1008918473160097859) (lf 11208532105) (lf 11208532105)) (node (lf 17114341567) (lf 747682759421771784) (lf 17114341567) (lf 17114341567)) (node (lf 106390194929471084095537232) (lf 140747891277912) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 9961448981879698046982) (lf 3522875) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 8707709976289488437388) (lf 100067235512366) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15638012101) (lf 828747553117241358) (lf 15638012101) (lf 15638012101)) (node (lf 1892519) (lf 882783598196326414) (lf 1892519) (lf 1892519))) (node (node (lf 87421443301511) (lf 3162487) (lf 87421443301511) (lf 87421443301511)) (node (lf 93091568025198314593337364) (lf 8264952076524132401176) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 184724396580936) (lf 1062934734277804054) (lf 184724396580936) (lf 184724396580936)) (node (lf 132507192107217) (lf 1071953475720118320) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 990895282651873420) (lf 1143997876692082712) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12416639129) (lf 1080973873409228846) (lf 12416639129) (lf 12416639129)) (node (lf 103971162662587912732344344) (lf 1071953478740197424) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 16577798329)))) (node (node (node (node (lf 548869) (lf 2089087) (lf 548869) (lf 548869)) (node (lf 6509797401) (lf 1144001175226966046) (lf 6509797401) (lf 6509797401)) (node (lf 2056381) (lf 1080973873946099766) (lf 2056381) (lf 2056381)) (node (lf 1728715) (lf 1130534360702631992) (lf 1728715) (lf 1728715))) (node (node (lf 110511187370119) (lf 3522845) (lf 110511187370119) (lf 110511187370119)) (node (lf 1044931881714614408) (lf 109961363914776) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1153027620096901296) (lf 1130537656016338952) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1876131) (lf 1130538762373087342) (lf 1876131) (lf 1876131))) (node (node (lf 46731190509587) (lf 3424597) (lf 46731190509587) (lf 46731190509587)) (node (lf 131404458746023) (lf 112162400469046) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928551710733) (lf 698140415546802196) (lf 59928551710733) (lf 59928551710733)) (node (lf 1941613) (lf 9445561710542689075222) (lf 1941613) (lf 1941613))) (node (node (lf 31337759301653) (lf 3506559) (lf 31337759301653) (lf 31337759301653)) (node (lf 34638441930791) (lf 1080981568782778396) (lf 34638441930791) (lf 34638441930791)) (node (lf 16309182611) (lf 1130531060825522212) (lf 16309182611) (lf 16309182611)) (node (lf 9445818464106941382832) (lf 9445804930211334963268) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 1089541) (lf 8657838145) (lf 1089541) (lf 1089541)) (node (lf 10773348923200854310916) (lf 819754099167117364) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 532541) (lf 9371954901322555981888) (lf 532541) (lf 532541)) (node (lf 15101305037) (lf 1130534361507938372) (lf 15101305037) (lf 15101305037))) (node (node (lf 1155085) (lf 3375405) (lf 1155085) (lf 1155085)) (node (lf 26941055131661) (lf 117658213859356) (lf 26941055131661) (lf 26941055131661)) (node (lf 125908377247941) (lf 1130504670935449612) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564517) (lf 9445525674049088651272) (lf 7852564517) (lf 7852564517))) (node (node (lf 117108257235077) (lf 3490139) (lf 117108257235077) (lf 117108257235077)) (node (lf 132503030849709) (lf 123158724870216) (lf 132503030849709) (lf 132503030849709)) (node (lf 130306155323533) (lf 85222083985428) (lf 130306155323533) (lf 130306155323533)) (node (lf 1080994218401956012) (lf 936838888352776228) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 5973155865) (lf 12886237248) (lf 5973155865) (lf 5973155865)) (node (lf 100617327796375) (lf 7379481350381815316524) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510330671253) (lf 936839992360697894) (lf 121510330671253) (lf 121510330671253)) (lf 16443547861))) (node (node (node (lf 11074117765) (lf 3227907) (lf 11074117765) (lf 11074117765)) (node (lf 10847144907794593103878) (lf 954868679756505152) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4362592303) (lf 138005084799003) (lf 4362592303) (lf 4362592303)) (node (lf 17114587351) (lf 1130537660848177232) (lf 17114587351) (lf 17114587351))) (node (node (lf 774704907278172292) (lf 3424567) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 95119232770189) (lf 95669054717996) (lf 95119232770189) (lf 95119232770189)) (node (lf 1646665) (lf 1130538755796418572) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 792710506137124876) (lf 7047274535) (lf 7047274535))) (node (node (lf 47832447000599) (lf 3342697) (lf 47832447000599) (lf 47832447000599)) (node (lf 16308953267) (lf 17047617662) (lf 16308953267) (lf 16308953267)) (node (lf 1958091) (lf 1130494776001740822) (lf 1958091) (lf 1958091)) (node (lf 140203907735727) (lf 1071947978161979430) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1302683) (lf 17046986878) (lf 1302683) (lf 1302683)) (node (lf 1405154423445291032) (lf 1080987067414741036) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 16577716439) (lf 828759098861748272) (lf 16577716439) (lf 16577716439)) (lf 17114783927))) (node (node (node (lf 1122439) (lf 3260685) (lf 1122439) (lf 1122439)) (node (lf 15637815463) (lf 1008922871206674499) (lf 15637815463) (lf 15637815463)) (node (lf 12819226783) (lf 828747552714588168) (lf 12819226783) (lf 12819226783)) (node (lf 140752589668572) (lf 1071984265065775208) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 96217938911367) (lf 3522881) (lf 96217938911367) (lf 96217938911367)) (node (lf 61026184060967) (lf 116559910174766) (lf 61026184060967) (lf 61026184060967)) (node (lf 15638012041) (lf 936833944174329870) (lf 15638012041) (lf 15638012041)) (node (lf 1621353597059760200) (lf 1152999578523074574) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 118207768879239) (lf 3342711) (lf 118207768879239) (lf 118207768879239)) (node (lf 134702322573477) (lf 8264961083723387158552) (lf 134702322573477) (lf 134702322573477)) (node (lf 15101206729) (lf 1130538756467507222) (lf 15101206729) (lf 15101206729)) (node (lf 132507192074417) (lf 9076861030542101807152) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 6375596047) (lf 819740898585133084) (lf 6375596047) (lf 6375596047)) (node (lf 1515701) (lf 1144046258425413678) (lf 1515701) (lf 1515701)) (node (lf 12691792317210304249880) (lf 1107982275759226928) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 17248886969)))) (node (node (node (node (lf 155659) (lf 14093889002892771967038) (lf 155659) (lf 155659)) (node (lf 1297089471254331416) (lf 864785690951942188) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 2056383) (lf 9371954895824997842998) (lf 2056383) (lf 2056383)) (node (lf 1663131) (lf 1153022670079524920) (lf 1663131) (lf 1663131))) (node (node (lf 13490004101) (lf 3178789) (lf 13490004101) (lf 13490004101)) (node (lf 1400875) (lf 123155503644696) (lf 1400875) (lf 1400875)) (node (lf 1613893) (lf 1153059502443986952) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 1153055655428358260) (lf 1925283) (lf 1925283))) (node (node (lf 46732801187861) (lf 3424599) (lf 46732801187861) (lf 46732801187861)) (node (lf 8781442908838841073806) (lf 16107618358) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 59928820162573) (lf 747682760227078164) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315693613) (lf 1153003976569585686) (lf 7315693613) (lf 7315693613))) (node (node (lf 5972893719) (lf 10201096216) (lf 5972893719) (lf 5972893719)) (node (lf 65424633258023) (lf 7084360459103108497438) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327403610181) (lf 1130534359360454692) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577896691) (lf 1153035862406791248) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 4630585349) (lf 141304358904033) (lf 4630585349) (lf 4630585349)) (node (lf 15369347237) (lf 954862087988478004) (lf 15369347237) (lf 15369347237)) (node (lf 4094009373) (lf 8265096218100487585864) (lf 4094009373) (lf 4094009373)) (node (lf 14832738461) (lf 1130538759554515012) (lf 14832738461) (lf 14832738461))) (node (node (lf 42333143932933) (lf 3457327) (lf 42333143932933) (lf 42333143932933)) (node (lf 26941055082509) (lf 94568603549726) (lf 26941055082509) (lf 26941055082509)) (node (lf 1026932878649892996) (lf 1130517865075179532) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15638241477) (lf 9445669789237164769288) (lf 15638241477) (lf 15638241477))) (node (node (lf 117110136348821) (lf 3408225) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953460909) (lf 123158993305676) (lf 12953460909) (lf 12953460909)) (node (lf 8707854109071898132676) (lf 1062934734143586324) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826438324271) (lf 9002947946860493013028) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 101715094462601) (lf 13690830883) (lf 101715094462601) (lf 101715094462601)) (node (lf 135801968320663) (lf 1080962878158569516) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098999269653364884) (lf 1044926383417786406) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2023543))) (node (node (node (lf 13221798021) (lf 3449251) (lf 13221798021) (lf 13221798021)) (node (lf 15503581351) (lf 1144019866924638272) (lf 15503581351) (lf 15503581351)) (node (lf 4228309023) (lf 698136016694919176) (lf 4228309023) (lf 4228309023)) (node (lf 17114587295) (lf 127553751547992) (lf 17114587295) (lf 17114587295))) (node (node (lf 7527046286980775231620) (lf 3211577) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103915728511117) (lf 109962706092076) (lf 103915728511117) (lf 103915728511117)) (node (lf 57730333745221) (lf 698140415144149006) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040927463) (lf 9445795892225754628108) (lf 16040927463) (lf 16040927463))) (node (node (lf 47832446984199) (lf 3162479) (lf 47832446984199) (lf 47832446984199)) (node (lf 64325255864371) (lf 7822131139562495524888) (lf 64325255864371) (lf 64325255864371)) (node (lf 1826959) (lf 882790749182656534) (lf 1826959) (lf 1826959)) (node (lf 16040943791) (lf 8707691961886615994416) (lf 16040943791) (lf 16040943791))) (node (node (lf 1946329101) (lf 864774695835664408) (lf 1946329101) (lf 1946329101)) (node (lf 12416639157) (lf 7379517380278345973806) (lf 12416639157) (lf 12416639157)) (node (lf 53332287348821) (lf 936845489918836784) (lf 53332287348821) (lf 53332287348821)) (lf 140204310421687))) (node (node (node (lf 11208417415) (lf 3293455) (lf 11208417415) (lf 11208417415)) (node (lf 12416589989) (lf 131955757334595) (lf 12416589989) (lf 12416589989)) (node (lf 1581121) (lf 936833943771676680) (lf 1581121) (lf 1581121)) (node (lf 843877) (lf 1130538761970434152) (lf 843877) (lf 843877))) (node (node (lf 783713206178758790) (lf 3227973) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 34637770711055) (lf 139649654702126) (lf 34637770711055) (lf 34637770711055)) (node (lf 1663051) (lf 1044920335231418382) (lf 1663051) (lf 1663051)) (node (lf 16175145191) (lf 8707655917696434176020) (lf 16175145191) (lf 16175145191))) (node (node (lf 100615985488007) (lf 3375485) (lf 100615985488007) (lf 100615985488007)) (node (lf 103915996881045) (lf 8265006119719660945432) (lf 103915996881045) (lf 103915996881045)) (node (lf 132505178579145) (lf 1130494776941264932) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419347177) (lf 9445669815625443835960) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 855771350710796430) (lf 1144000075715338268) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953526425) (lf 1080963978207084596) (lf 12953526425) (lf 12953526425)) (node (lf 680011) (lf 882806692436803640) (lf 680011) (lf 680011)) (lf 135256306679992)))) (node (node (node (node (lf 1204357) (lf 9445881521099734106302) (lf 1204357) (lf 1204357)) (node (lf 1351843) (lf 954857684640227372) (lf 1351843) (lf 1351843)) (node (lf 1400987) (lf 9371846814931498893376) (lf 1400987) (lf 1400987)) (node (lf 794717) (lf 107758045659163) (lf 794717) (lf 794717))) (node (node (lf 1006739467) (lf 3309861) (lf 1006739467) (lf 1006739467)) (node (lf 11745468587) (lf 94568469331996) (lf 11745468587) (lf 11745468587)) (node (lf 97926681079912863791333380) (lf 698140415009931276) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 9445372551661757775880) (lf 7315726437) (lf 7315726437))) (node (node (lf 117108257235091) (lf 3211609) (lf 117108257235091) (lf 117108257235091)) (node (lf 1450033) (lf 116561118134336) (lf 1450033) (lf 1450033)) (node (lf 100344827939107644646129676) (lf 1130500273425743892) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057873069) (lf 9445480653445977653284) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1677893641) (lf 10603749406) (lf 1677893641) (lf 1677893641)) (node (lf 93696104730989123407855654) (lf 7822284265248361283614) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974726248130400632900) (lf 1130538757407031332) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880243) (lf 1153049056546455640) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 2483200005) (lf 17248952513) (lf 2483200005) (lf 2483200005)) (node (lf 99517413499013) (lf 1144013269854871604) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953559213) (lf 1080980472492359756) (lf 12953559213) (lf 12953559213)) (node (lf 8523604055) (lf 114359611883600) (lf 8523604055) (lf 8523604055))) (node (node (lf 9887797121270128132100) (lf 3260721) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 33538124849165) (lf 105563719991326) (lf 33538124849165) (lf 33538124849165)) (node (lf 1892553) (lf 1130531059214909452) (lf 1892553) (lf 1892553)) (node (lf 15906676901) (lf 9445831918823750402056) (lf 15906676901) (lf 15906676901))) (node (node (lf 7822230220957885309074) (lf 3195235) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1080969475564880044) (lf 123159530176596) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8707854107422429315212) (lf 1098963531162615828) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1648378493627318318) (lf 9076861023945032040484) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 101165338640532) (lf 14227767363) (lf 101165338640532) (lf 101165338640532)) (node (lf 9076626847213796245654) (lf 8265006130714777223212) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1761367) (lf 1071947981182058534) (lf 1761367) (lf 1761367)) (lf 13798732086116386390102))) (node (node (node (lf 1543577607) (lf 3211529) (lf 1543577607) (lf 1543577607)) (node (lf 127005875364007) (lf 131954817695811) (lf 127005875364007) (lf 127005875364007)) (node (lf 8523341855) (lf 698140414741495816) (lf 8523341855) (lf 8523341855)) (node (lf 8657838173) (lf 130852286480472) (lf 8657838173) (lf 8657838173))) (node (node (lf 9961448981879698046982) (lf 3391803) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 8707709976289488486564) (lf 123156845821996) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48933703852041) (lf 747682759824424974) (lf 48933703852041) (lf 48933703852041)) (node (lf 1958119) (lf 9445471634152094990350) (lf 1958119) (lf 1958119))) (node (node (lf 84023517546408279848181766) (lf 3342703) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 64325255864357) (lf 6715398552731947221016) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750395977) (lf 85222218203158) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718383) (lf 936845485422542896) (lf 17114718383) (lf 17114718383))) (node (node (lf 121506572181645) (lf 963853888912908312) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115288719513) (lf 1080969475362652206) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332287348761) (lf 1044931880975925296) (lf 53332287348761) (lf 53332287348761)) (lf 16577896681))) (node (node (node (lf 40133852209159) (lf 3277077) (lf 40133852209159) (lf 40133852209159)) (node (lf 15637880997) (lf 1144037459110920259) (lf 15637880997) (lf 15637880997)) (node (lf 8657575985) (lf 137997836812296) (lf 8657575985) (lf 8657575985)) (node (lf 827427) (lf 1099008061853302892) (lf 827427) (lf 827427))) (node (node (lf 82814444134824463330082835) (lf 3375437) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 91277957943850287122169870) (lf 112162266251316) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13758980235) (lf 1071941932995690510) (lf 13758980235) (lf 13758980235)) (node (lf 16175145161) (lf 1153002877057957908) (lf 16175145161) (lf 16175145161))) (node (node (lf 7895918115861830975622) (lf 3473789) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002857885867424759956) (lf 1080973871932833816) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728595) (lf 1130504672546062372) (lf 1728595) (lf 1728595)) (node (lf 132507057660081) (lf 9445804923614265196600) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 8191210140077751713934) (lf 900809546275553310) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 516147) (lf 1080987067951611956) (lf 516147) (lf 516147)) (node (lf 1810643) (lf 101160975794203) (lf 1810643) (lf 1810643)) (lf 2056435))))) (node (node (node (node (node (lf 90117) (lf 1711438234930348092) (lf 90117) (lf 90117)) (node (lf 6509813785) (lf 1008895937332641822) (lf 6509813785) (lf 6509813785)) (node (lf 1548467) (lf 7822320307239519846454) (lf 1548467) (lf 1548467)) (node (lf 1827019) (lf 1062950677531951160) (lf 1827019) (lf 1827019))) (node (node (lf 1188989885655097350) (lf 3375389) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 15637880969) (lf 98966247473176) (lf 15637880969) (lf 15637880969)) (node (lf 1153027620231151800) (lf 1071941932593037320) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892581) (lf 1153059509154873452) (lf 1892581) (lf 1892581))) (node (node (lf 7748434236364146507923) (lf 3244369) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 96218744414351) (lf 139650057355316) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535388921869) (lf 1130538755930636302) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040960235) (lf 8707655918795945803798) (lf 16040960235) (lf 16040960235))) (node (node (lf 1253401) (lf 3408255) (lf 1253401) (lf 1253401)) (node (lf 31339772796967) (lf 7527172387765978988572) (lf 31339772796967) (lf 31339772796967)) (node (lf 14295916691) (lf 90170356072484) (lf 14295916691) (lf 14295916691)) (node (lf 9445818464107210014928) (lf 1153029265337024580) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 1204363) (lf 8658083937) (lf 1204363) (lf 1204363)) (node (lf 55528894341157) (lf 819750800632234030) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362575925) (lf 1080980471687053376) (lf 4362575925) (lf 4362575925)) (node (lf 761933) (lf 1062957274601717828) (lf 761933) (lf 761933))) (node (node (lf 11476787339) (lf 3260711) (lf 11476787339) (lf 11476787339)) (node (lf 8633859947400709554314) (lf 109961632350236) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 112713432342661) (lf 792718755963994124) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693637) (lf 7674584199774221926408) (lf 7315693637) (lf 7315693637))) (node (node (lf 99516339658901) (lf 3391835) (lf 99516339658901) (lf 99516339658901)) (node (lf 167130062790700) (lf 112163608428616) (lf 167130062790700) (lf 167130062790700)) (node (lf 121510062301381) (lf 1130511268542185492) (lf 121510062301381) (lf 121510062301381)) (node (lf 1080994218402152652) (lf 9445561718239270469668) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 48932092846101) (lf 12080144436) (lf 48932092846101) (lf 48932092846101)) (node (lf 101717107859607) (lf 9371864810638310735902) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470319301) (lf 1130504672680280102) (lf 134704470319301) (lf 134704470319301)) (node (lf 13724904574675183108148) (lf 9076870070726705397868) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (node (lf 56628540203047) (lf 131953609695286) (lf 56628540203047) (lf 56628540203047)) (node (lf 864795044384964764) (lf 138000520839195) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 17114603743) (lf 1130533262801600592) (lf 17114603743) (lf 17114603743))) (node (node (lf 112710479093893) (lf 3506485) (lf 112710479093893) (lf 112710479093893)) (node (lf 90673421238057828838834188) (lf 123155906297886) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1761415) (lf 1098963530625744908) (lf 1761415) (lf 1761415)) (node (lf 1892455) (lf 7674584201973245181964) (lf 1892455) (lf 1892455))) (node (node (lf 17044108140563) (lf 3228009) (lf 17044108140563) (lf 17044108140563)) (node (lf 12148170899) (lf 139652339056726) (lf 12148170899) (lf 12148170899)) (node (lf 1958097) (lf 738675561106538518) (lf 1958097) (lf 1958097)) (node (lf 16175194343) (lf 9445615762534310641702) (lf 16175194343) (lf 16175194343))) (node (node (lf 237595) (lf 15033172035) (lf 237595) (lf 237595)) (node (lf 31339772813337) (lf 9371846803936382615596) (lf 31339772813337) (lf 31339772813337)) (node (lf 12618104422856248672278) (lf 1130538757541249062) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16577880247))) (node (node (node (lf 9597689991) (lf 3178765) (lf 9597689991) (lf 9597689991)) (node (lf 15637733541) (lf 1144026463994478659) (lf 15637733541) (lf 15637733541)) (node (lf 12819292335) (lf 1130494775062216712) (lf 12819292335) (lf 12819292335)) (node (lf 141302345490641) (lf 140754333728856) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 96217938911371) (lf 3350935) (lf 96217938911371) (lf 96217938911371)) (node (lf 1433647) (lf 105564793733166) (lf 1433647) (lf 1433647)) (node (lf 13490495625) (lf 1130504671069667342) (lf 13490495625) (lf 13490495625)) (node (lf 1908841) (lf 9445615749340171108366) (lf 1908841) (lf 1908841))) (node (node (lf 100615985504407) (lf 3252619) (lf 100615985504407) (lf 100615985504407)) (node (lf 93091568025196665124454420) (lf 1080962876816392216) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14027432137) (lf 1130533258909286422) (lf 14027432137) (lf 14027432137)) (node (lf 132507192107185) (lf 1153018270220746800) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 8117414155484147122316) (lf 711654507528044572) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115288703129) (lf 1080976072432517166) (lf 106115288703129) (lf 106115288703129)) (node (lf 12691792317210438565912) (lf 1130534360165761072) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 17248985321)))) (node (node (node (node (lf 90119) (lf 70927023792239) (lf 90119) (lf 90119)) (node (lf 6510092317) (lf 783720904101576748) (lf 6510092317) (lf 6510092317)) (node (lf 1564851) (lf 1080976072969388086) (lf 1564851) (lf 1564851)) (node (lf 2056403) (lf 1130537659237564472) (lf 2056403) (lf 2056403))) (node (node (lf 13490004103) (lf 3359007) (lf 13490004103) (lf 13490004103)) (node (lf 1044936279761125512) (lf 112160387203096) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 565315) (lf 1107970729612066824) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 1153059509289091182) (lf 1925351) (lf 1925351))) (node (node (lf 29139004497941) (lf 3490133) (lf 29139004497941) (lf 29139004497941)) (node (lf 131403384938639) (lf 116560447045686) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162629) (lf 1130485979774369812) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742797) (lf 882787996242837526) (lf 7315742797) (lf 7315742797))) (node (node (lf 48929945346069) (lf 3539327) (lf 48929945346069) (lf 48929945346069)) (node (lf 31339772698647) (lf 7527046288075924013086) (lf 31339772698647) (lf 31339772698647)) (node (lf 1089988771796639890) (lf 1062939682415673380) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 9445818463007429755056) (lf 9445831951809099235396) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 872488965) (lf 17249067249) (lf 872488965) (lf 872488965)) (node (lf 10773348927598900822020) (lf 864790095440904244) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4094074925) (lf 1144046259633373248) (lf 4094074925) (lf 4094074925)) (node (lf 15101304989) (lf 1098986071620747332) (lf 15101304989) (lf 15101304989))) (node (node (lf 24740957888523) (lf 3391789) (lf 24740957888523) (lf 24740957888523)) (node (lf 24741897609229) (lf 123155772080156) (lf 24741897609229) (lf 24741897609229)) (node (lf 117111747289221) (lf 882790748511567884) (lf 117111747289221) (lf 117111747289221)) (node (lf 6778560549) (lf 828737104132898824) (lf 6778560549) (lf 6778560549))) (node (node (lf 117110136316053) (lf 3539291) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953460911) (lf 16107765832) (lf 12953460911) (lf 12953460911)) (node (lf 130306960629957) (lf 137998642118676) (lf 130306960629957) (lf 130306960629957)) (node (lf 1067481769849749676) (lf 8560226089090658467876) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 48932092846089) (lf 12885450816) (lf 48932092846089) (lf 48932092846089)) (node (lf 135801968418967) (lf 7527055302971760164908) (lf 135801968418967) (lf 135801968418967)) (node (lf 134704470204565) (lf 1130517866820010022) (lf 134704470204565) (lf 134704470204565)) (lf 16443547829))) (node (node (node (lf 13221601413) (lf 3285391) (lf 13221601413) (lf 13221601413)) (node (lf 10847144912192639614982) (lf 963875879145463872) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4362592287) (lf 138005219033115) (lf 4362592287) (lf 4362592287)) (node (lf 14967038111) (lf 1130538760359821392) (lf 14967038111) (lf 14967038111))) (node (node (lf 918820095354028164) (lf 3506487) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 103915728511141) (lf 98967589650476) (lf 103915728511141) (lf 103915728511141)) (node (lf 48933703852101) (lf 1153006726154289164) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986864231) (lf 9445561705045130936332) (lf 7986864231) (lf 7986864231))) (node (node (lf 30238650327059) (lf 3195245) (lf 30238650327059) (lf 30238650327059)) (node (lf 8929043885775664726162) (lf 1080949682676662296) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1663119) (lf 792718756635082774) (lf 1663119) (lf 1663119)) (node (lf 16175194287) (lf 1153012772662607910) (lf 16175194287) (lf 16175194287))) (node (node (lf 1269907) (lf 17046683715) (lf 1269907) (lf 1269907)) (node (lf 1405158271937331224) (lf 7822230230848925761582) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 14967038103) (lf 1130504673351368752) (lf 14967038103) (lf 14967038103)) (lf 16577781975))) (node (node (node (lf 10134610055) (lf 3162383) (lf 10134610055) (lf 10134610055)) (node (lf 12416508041) (lf 131955623100483) (lf 12416508041) (lf 12416508041)) (node (lf 17114325167) (lf 1130504670667014152) (lf 17114325167) (lf 17114325167)) (node (lf 1153045214564942032) (lf 1130534363923857512) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 10671480967) (lf 3547567) (lf 10671480967) (lf 10671480967)) (node (lf 61026184060943) (lf 117659421818926) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107132035269) (lf 1130517865209397262) (lf 128107132035269) (lf 128107132035269)) (node (lf 1621353597059760200) (lf 9076861011850404134926) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 118209782161559) (lf 3449251) (lf 118209782161559) (lf 118209782161559)) (node (lf 101716973625493) (lf 7527136356769936703512) (lf 101716973625493) (lf 101716973625493)) (node (lf 16174948553) (lf 1153006726825377814) (lf 16174948553) (lf 16174948553)) (node (lf 141303419363537) (lf 9445795912016963928112) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 34636696838159) (lf 864776894858919964) (lf 34636696838159) (lf 34636696838159)) (node (lf 12416622745) (lf 7379517383576880857140) (lf 12416622745) (lf 12416622745)) (node (lf 761883) (lf 1130538758212337712) (lf 761883) (lf 761883)) (lf 140753999134952)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14093884494345342271550) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1297089473536032792) (lf 900814494413422636) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 1466539) (lf 1144046258962284598) (lf 1466539) (lf 1466539)) (node (lf 9224371956932425629850) (lf 1153059505665212472) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 13490135177) (lf 3195173) (lf 13490135177) (lf 13490135177)) (node (lf 3154485291) (lf 16107372568) (lf 3154485291) (lf 3154485291)) (node (lf 46734412161093) (lf 698136016963354636) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990819) (lf 1153059509691744372) (lf 1990819) (lf 1990819))) (node (node (lf 83418980840614172431630340) (lf 3490135) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8781505959783715651726) (lf 139650191573046) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928551661581) (lf 1130494775867523092) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315497005) (lf 9076861016248450646038) (lf 7315497005) (lf 7315497005))) (node (node (lf 31337759301641) (lf 10940022812) (lf 31337759301641) (lf 31337759301641)) (node (lf 65425170161703) (lf 7084369466302363254814) (lf 65425170161703) (lf 65425170161703)) (node (lf 48933972254741) (lf 1098968479434702884) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662547) (lf 9076861048134287851600) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 1409392645) (lf 141304358904001) (lf 1409392645) (lf 1409392645)) (node (lf 12148056197) (lf 963869282075697204) (lf 12148056197) (lf 12148056197)) (node (lf 499757) (lf 1080980472223924296) (lf 499757) (lf 499757)) (node (lf 6510338135) (lf 1153029265336860699) (lf 6510338135) (lf 6510338135))) (node (node (lf 42334217805837) (lf 3178801) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926672416805) (lf 95668115193886) (lf 59926672416805) (lf 59926672416805)) (node (lf 1026937276696404100) (lf 85221547114508) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15638241445) (lf 1152996279988191240) (lf 15638241445) (lf 15638241445))) (node (node (lf 117110136283269) (lf 3490145) (lf 117110136283269) (lf 117110136283269)) (node (lf 16174686381) (lf 16107798604) (lf 16174686381) (lf 16174686381)) (node (lf 8117504253868195217548) (lf 1130533258775068692) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826438291503) (lf 9076734923155465437220) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 101715094446217) (lf 13691543628) (lf 101715094446217) (lf 101715094446217)) (node (lf 7010591510958326464662) (lf 9371756731943835041836) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098995421161226388) (lf 1130531060959739942) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 69826975260759))) (node (node (node (lf 7231862348606289805445) (lf 3514795) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12282290311) (lf 918844286085726280) (lf 12282290311) (lf 12282290311)) (node (lf 8523341879) (lf 1130481580922486792) (lf 8523341879) (lf 8523341879)) (node (lf 1843297) (lf 138004279394392) (lf 1843297) (lf 1843297))) (node (node (lf 918828892453707908) (lf 3277113) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 130304007577741) (lf 112161729380396) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933166948361) (lf 1130485979371716622) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577798375) (lf 9445831921022773657612) (lf 16577798375) (lf 16577798375))) (node (node (lf 84022336846697872777953286) (lf 3211631) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 29140480991253) (lf 7084324427007554584600) (lf 29140480991253) (lf 29140480991253)) (node (lf 1958031) (lf 1130511268676403222) (lf 1958031) (lf 1958031)) (node (lf 17114718439) (lf 9445561724836340236336) (lf 17114718439) (lf 17114718439))) (node (node (lf 33537050976269) (lf 900809545872900120) (lf 33537050976269) (lf 33537050976269)) (node (lf 101717107974297) (lf 7822239238048180518958) (lf 101717107974297) (lf 101717107974297)) (node (lf 48934106603593) (lf 1130517867491098672) (lf 48934106603593) (lf 48934106603593)) (lf 140204310192311))) (node (node (node (lf 1237127) (lf 3424531) (lf 1237127) (lf 1237127)) (node (lf 11879620745) (lf 1144031961552699459) (lf 11879620745) (lf 11879620745)) (node (lf 4362543153) (lf 1130517864806744072) (lf 4362543153) (lf 4362543153)) (node (lf 876645) (lf 1153059508886437992) (lf 876645) (lf 876645))) (node (node (lf 1204243) (lf 3293509) (lf 1204243) (lf 1204243)) (node (lf 61026049777679) (lf 100067638165556) (lf 61026049777679) (lf 61026049777679)) (node (lf 12175328511995280900106) (lf 1130531059349127182) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1908967) (lf 828743701202665492) (lf 1908967) (lf 1908967))) (node (node (lf 118208171532423) (lf 3391869) (lf 118208171532423) (lf 118208171532423)) (node (lf 134702322458773) (lf 1080969473886257176) (lf 134702322458773) (lf 134702322458773)) (node (lf 132506252353741) (lf 792723704772952100) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057856721) (lf 1153022668267257912) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 999886538786652302) (lf 774706001822973982) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1515673) (lf 1080976072835170356) (lf 1515673) (lf 1515673)) (node (lf 679963) (lf 1130511270958104632) (lf 679963) (lf 679963)) (lf 140753999036600)))) (node (node (node (node (lf 1335429) (lf 9445881521099733975230) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 963864884029186092) (lf 1368227) (lf 1368227)) (node (lf 2056363) (lf 7822338327135587500096) (lf 2056363) (lf 2056363)) (node (lf 6510321693) (lf 107762542116932) (lf 6510321693) (lf 6510321693))) (node (node (lf 5033271307) (lf 3326245) (lf 5033271307) (lf 5033271307)) (node (lf 11611234443) (lf 95667980976156) (lf 11611234443) (lf 11611234443)) (node (lf 97926681115941660810297348) (lf 738675560435449868) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 6789068426640514777096) (lf 7852597349) (lf 7852597349))) (node (node (lf 99516339626131) (lf 3277145) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737416622125) (lf 117660629778496) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912724082885) (lf 828747553519894548) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307900154029) (lf 7674638258362913259556) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3825410069) (lf 11544059948) (lf 3825410069) (lf 3825410069)) (node (lf 93696104730989123407855638) (lf 7896071241543333707806) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762089264516544363790356) (lf 1153011674963247140) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9224480056519836713138) (lf 1108015258624950360) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 4630683653) (lf 17248821441) (lf 4630683653) (lf 4630683653)) (node (lf 125906229502117) (lf 864791194952532022) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559197) (lf 9371900864724097204300) (lf 12953559197) (lf 12953559197)) (node (lf 6376054815) (lf 138002668650576) (lf 6376054815) (lf 6376054815))) (node (node (lf 95118293049483) (lf 3309873) (lf 95118293049483) (lf 95118293049483)) (node (lf 59926403915789) (lf 109961766567966) (lf 59926403915789) (lf 59926403915789)) (node (lf 1646727) (lf 1062934733606715404) (lf 1646727) (lf 1646727)) (node (lf 16443547845) (lf 9445372553860781031436) (lf 16443547845) (lf 16443547845))) (node (node (lf 7822230218758660702340) (lf 3309923) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466419) (lf 16107864148) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898083468) (lf 1130537656821645332) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203907735787) (lf 792724799788285990) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 828746454143238280) (lf 14362632278) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076653869361651826838) (lf 1080969475228434476) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426915254295) (lf 1130534359494672422) (lf 65426915254295) (lf 65426915254295)) (lf 13798732086116386390070))) (node (node (node (lf 2617319431) (lf 3227913) (lf 2617319431) (lf 2617319431)) (node (lf 8486322024707295297670) (lf 1144024264971190339) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953575607) (lf 1130485978969063432) (lf 12953575607) (lf 12953575607)) (node (lf 70925010280529) (lf 138004682096728) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 1215988393071165446) (lf 3440955) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 8707655931444491223180) (lf 16107536428) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729796874249) (lf 1130494775464869902) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911015) (lf 792711605648752654) (lf 16040911015) (lf 16040911015))) (node (node (lf 87421443301523) (lf 3482023) (lf 87421443301523) (lf 87421443301523)) (node (lf 64325255864341) (lf 6715425574329711493144) (lf 64325255864341) (lf 64325255864341)) (node (lf 1513262256791060552) (lf 137998776336406) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 9372026984762366017710) (lf 8707800048277673082928) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 846763051944411276) (lf 1008895936929988632) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953526455) (lf 7527172397661583638574) (lf 12953526455) (lf 12953526455)) (node (lf 53332287332425) (lf 1130531061630828592) (lf 53332287332425) (lf 53332287332425)) (lf 16577896633))) (node (node (node (lf 1188963496369373188) (lf 3162391) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 15637717129) (lf 85772107743256) (lf 15637717129) (lf 15637717129)) (node (lf 96718788228421268288241712) (lf 1044920334828765192) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 876647) (lf 1130537662727225452) (lf 876647) (lf 876647))) (node (node (lf 10134659219) (lf 3391821) (lf 10134659219) (lf 10134659219)) (node (lf 97318524477583) (lf 116560312827956) (lf 97318524477583) (lf 97318524477583)) (node (lf 1925323) (lf 1130534357884059662) (lf 1925323) (lf 1925323)) (node (lf 1974505) (lf 9076861015148939018260) (lf 1974505) (lf 1974505))) (node (node (lf 7896026205551489900690) (lf 3506557) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9002839869819446395028) (lf 9371864807339775852568) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839167571) (lf 882795697320525860) (lf 5839167571) (lf 5839167571)) (node (lf 141303419314385) (lf 9445831945212029468728) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 2080612377) (lf 900806791725080606) (lf 2080612377) (lf 2080612377)) (node (lf 516123) (lf 7379562420672666271798) (lf 516123) (lf 516123)) (node (lf 1810635) (lf 101165472350264) (lf 1810635) (lf 1810635)) (lf 2056427))))) (node (node (node (node (node (lf 155653) (lf 1711438234393477180) (lf 155653) (lf 155653)) (node (lf 6510092319) (lf 1008893184392585246) (lf 6510092319) (lf 6510092319)) (node (lf 1548459) (lf 7896107283534492270646) (lf 1548459) (lf 1548459)) (node (lf 2056415) (lf 1130533261190987832) (lf 2056415) (lf 2056415))) (node (node (lf 1188989885655097348) (lf 3391773) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 828759099600830600) (lf 100065759117336) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1153027620231151792) (lf 1130534357481406472) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1925349) (lf 1099009161364930670) (lf 1925349) (lf 1925349))) (node (node (lf 1220629) (lf 3375445) (lf 1220629) (lf 1220629)) (node (lf 131403384971431) (lf 105565330604086) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928551710789) (lf 1153006726288506894) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943787) (lf 9445525681745670045718) (lf 16040943787) (lf 16040943787))) (node (node (lf 1677910037) (lf 3441023) (lf 1677910037) (lf 1677910037)) (node (lf 31339772796951) (lf 7822320292945868685340) (lf 31339772796951) (lf 31339772796951)) (node (lf 16309215443) (lf 137999715860516) (lf 16309215443) (lf 16309215443)) (node (lf 9445818464107210014896) (lf 9003074065242245660740) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 1335435) (lf 8658083905) (lf 1335435) (lf 1335435)) (node (lf 10773132750418740527108) (lf 900815593925050414) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4362575917) (lf 9371909865326282195008) (lf 4362575917) (lf 4362575917)) (node (lf 761885) (lf 1130533261996294212) (lf 761885) (lf 761885))) (node (node (lf 13624270987) (lf 3309863) (lf 13624270987) (lf 13624270987)) (node (lf 1417261) (lf 112160655638556) (lf 1417261) (lf 1417261)) (node (lf 125908377215173) (lf 1130500272888872972) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693605) (lf 9445471630853560107016) (lf 7315693605) (lf 7315693605))) (node (node (lf 117108525703317) (lf 3440987) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702701) (lf 116561655005256) (lf 11879702701) (lf 11879702701)) (node (lf 130306155323589) (lf 936833944576983060) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080994218402152620) (lf 7674728330355460833316) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 3825410057) (lf 12215148598) (lf 3825410057) (lf 3825410057)) (node (lf 135802102669479) (lf 9371909846634584522782) (lf 135802102669479) (lf 135802102669479)) (node (lf 117112149942421) (lf 882796796832153638) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443662549) (lf 9076897092324469669996) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 13221568645) (lf 3195139) (lf 13221568645) (lf 13221568645)) (node (lf 10846928735012479320070) (lf 900825483422752832) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1564735) (lf 138004279394331) (lf 1564735) (lf 1564735)) (node (lf 15101321375) (lf 1071971070926241872) (lf 15101321375) (lf 15101321375))) (node (node (lf 112711552835717) (lf 3359031) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292645) (lf 16107421726) (lf 97318390292645) (lf 97318390292645)) (node (lf 1892487) (lf 1130537656284774412) (lf 1892487) (lf 1892487)) (node (lf 7449944167) (lf 9445471633052583362572) (lf 7449944167) (lf 7449944167))) (node (node (lf 30238650343447) (lf 3260777) (lf 30238650343447) (lf 30238650343447)) (node (lf 16308936883) (lf 16107962464) (lf 16308936883) (lf 16308936883)) (node (lf 1712271) (lf 1130493676490096662) (lf 1712271) (lf 1712271)) (node (lf 132507192058031) (lf 936839987864404006) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 253979) (lf 1966243) (lf 253979) (lf 253979)) (node (lf 35737953558553) (lf 7822338316140471222316) (lf 35737953558553) (lf 35737953558553)) (node (lf 16577650899) (lf 1153012774474874918) (lf 16577650899) (lf 16577650899)) (lf 17114783975))) (node (node (node (lf 10134560903) (lf 3195149) (lf 10134560903) (lf 10134560903)) (node (lf 12416589991) (lf 963886874261880899) (lf 12416589991) (lf 12416589991)) (node (lf 12819292319) (lf 792718755695558664) (lf 12819292319) (lf 12819292319)) (node (lf 1153045214564942032) (lf 1062977065811017832) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 10671480971) (lf 3375425) (lf 10671480971) (lf 10671480971)) (node (lf 26941189349415) (lf 109962840309806) (lf 26941189349415) (lf 26941189349415)) (node (lf 15638077641) (lf 882790748645785614) (lf 15638077641) (lf 15638077641)) (node (lf 1621353597059760200) (lf 936826793724870670) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 118208171548823) (lf 3277175) (lf 118208171548823) (lf 118208171548823)) (node (lf 93091568025198314593222676) (lf 7084369463003828371480) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 15101206733) (lf 1130534358420930582) (lf 15101206733) (lf 15101206733)) (node (lf 141303419363561) (lf 8707908134668730171440) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1302559) (lf 783715955829489692) (lf 1302559) (lf 1302559)) (node (lf 12953526453) (lf 1080980470479093806) (lf 12953526453) (lf 12953526453)) (node (lf 12691760790363645214744) (lf 1098975076504469552) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 17248985273)))) (node (node (node (node (lf 155655) (lf 14093889002893308969022) (lf 155655) (lf 155655)) (node (lf 6510092313) (lf 783720897659125804) (lf 6510092313) (lf 6510092313)) (node (lf 1564843) (lf 1080980471015964726) (lf 1564843) (lf 1564843)) (node (lf 1728667) (lf 1130538758749208632) (lf 1728667) (lf 1728667))) (node (node (lf 10268778629) (lf 3490079) (lf 10268778629) (lf 10268778629)) (node (lf 1044936280432230536) (lf 116558433779736) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 614467) (lf 1130538755527983112) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 1130538762775740532) (lf 1892515) (lf 1892515))) (node (node (lf 46731190542357) (lf 3359063) (lf 46731190542357) (lf 46731190542357)) (node (lf 7010555477762724118670) (lf 117659958689846) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535388872717) (lf 738675560972320788) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742765) (lf 9445615753738217619478) (lf 7315742765) (lf 7315742765))) (node (node (lf 1677910025) (lf 109962102112323) (lf 1677910025) (lf 1677910025)) (node (lf 65424767508519) (lf 7822194193255813709854) (lf 65424767508519) (lf 65424767508519)) (node (lf 1744981) (lf 1130533259848810532) (lf 1744981) (lf 1744981)) (node (lf 1990771) (lf 1044949469739286608) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1409359877) (lf 17249067233) (lf 1409359877) (lf 1409359877)) (node (lf 12148121765) (lf 864790088998453300) (lf 12148121765) (lf 12148121765)) (node (lf 4094074909) (lf 7822338331533634011208) (lf 4094074909) (lf 4094074909)) (node (lf 14832804045) (lf 1130537660042870852) (lf 14832804045) (lf 14832804045))) (node (node (lf 42333143932939) (lf 3457325) (lf 42333143932939) (lf 42333143932939)) (node (lf 59926403964965) (lf 16107405340) (lf 59926403964965) (lf 59926403964965)) (node (lf 1026937276964864197) (lf 1130511268005314572) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 15906709733) (lf 9445561702846107680776) (lf 15906709733) (lf 15906709733))) (node (node (lf 99516339626117) (lf 3318163) (lf 99516339626117) (lf 99516339626117)) (node (lf 16174686383) (lf 116561923440716) (lf 16174686383) (lf 16174686383)) (node (lf 121509793800333) (lf 1044920335634071572) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080994217999302828) (lf 8707800041680603316260) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 84122774184073) (lf 13423108168) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015642742935) (lf 7084360466799689891884) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098999269653364932) (lf 91269867700262) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16443416757))) (node (node (node (lf 11074183301) (lf 3293443) (lf 11074183301) (lf 11074183301)) (node (lf 12282355879) (lf 1008911880586788928) (lf 12282355879) (lf 12282355879)) (node (lf 8523358271) (lf 698134917183275016) (lf 8523358271) (lf 8523358271)) (node (lf 2089183) (lf 1153035864219058256) (lf 2089183) (lf 2089183))) (node (node (lf 918828891447050372) (lf 3522871) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318390243469) (lf 100067101294636) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729796874309) (lf 1153059502712422412) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927719) (lf 1152998479011446796) (lf 7449927719) (lf 7449927719))) (node (node (lf 47830836371475) (lf 3244397) (lf 47830836371475) (lf 47830836371475)) (node (lf 1482805) (lf 6641539518842936737816) (lf 1482805) (lf 1482805)) (node (lf 16040681615) (lf 1130500273559961622) (lf 16040681615) (lf 16040681615)) (node (lf 17114718443) (lf 9076861025044543668262) (lf 17114718443) (lf 17114718443))) (node (node (lf 1269899) (lf 711652308504789016) (lf 1269899) (lf 1269899)) (node (lf 1405158271937314840) (lf 1080962878292787246) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 16577650839) (lf 882802294390292528) (lf 16577650839) (lf 16577650839)) (lf 16577781943))) (node (node (node (lf 11208351879) (lf 3244303) (lf 11208351879) (lf 11208351879)) (node (lf 15637880999) (lf 1144030862041055299) (lf 15637880999) (lf 15637880999)) (node (lf 17114325151) (lf 882790748243132424) (lf 17114325151) (lf 17114325151)) (node (lf 140752589668560) (lf 1130537662458789992) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 11745222791) (lf 3178821) (lf 11745222791) (lf 11745222791)) (node (lf 25841409253391) (lf 123156980039726) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912455598217) (lf 85221681332238) (lf 114912455598217) (lf 114912455598217)) (node (lf 197919140266056) (lf 9445831922122285285390) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 100615985488019) (lf 3187075) (lf 100615985488019) (lf 100615985488019)) (node (lf 134702591025317) (lf 7822284261949826400280) (lf 134702591025317) (lf 134702591025317)) (node (lf 16175079633) (lf 1153059503383511062) (lf 16175079633) (lf 16175079633)) (node (lf 141303419363505) (lf 9445831940813982957616) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 52228882882575) (lf 900809546141335580) (lf 52228882882575) (lf 52228882882575)) (node (lf 12953526425) (lf 7822239241346715402292) (lf 12953526425) (lf 12953526425)) (node (lf 778315) (lf 1153018272033013808) (lf 778315) (lf 778315)) (lf 1153056760913526968)))) (node (node (node (node (lf 1106053) (lf 141304358887615) (lf 1106053) (lf 1106053)) (node (lf 303139) (lf 900814488306475052) (lf 303139) (lf 303139)) (node (lf 1466523) (lf 7822320312737077985344) (lf 1466523) (lf 1466523)) (node (lf 6510321749) (lf 936856485035114564) (lf 6510321749) (lf 6510321749))) (node (node (lf 900803497552822404) (lf 3227941) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7181017131) (lf 139648178307096) (lf 7181017131) (lf 7181017131)) (node (lf 97926681115943860034904130) (lf 698139315498287116) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1089999768121016482) (lf 1153059509825962102) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 86321931657363) (lf 3539287) (lf 86321931657363) (lf 86321931657363)) (node (lf 8781505959783715618958) (lf 109964048269376) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827939109294114947140) (lf 792714901499109396) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13429720636300764741676) (lf 9445831926520331796502) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 48929945346057) (lf 10469531676) (lf 48929945346057) (lf 48929945346057)) (node (lf 65424633159703) (lf 8264961087021922041886) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327403610133) (lf 1130537657895387172) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662515) (lf 9445804936808404729936) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 2483134469) (lf 141304358772929) (lf 2483134469) (lf 2483134469)) (node (lf 15369412773) (lf 1008905279020490804) (lf 15369412773) (lf 15369412773)) (node (lf 499741) (lf 9371900862525073948744) (lf 499741) (lf 499741)) (node (lf 8523620447) (lf 1153029267149291588) (lf 8523620447) (lf 8523620447))) (node (node (lf 9887652997285959254020) (lf 3211569) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 33538393350157) (lf 98966650126366) (lf 33538393350157) (lf 33538393350157)) (node (lf 1026937276964839556) (lf 137998105247756) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16443613413) (lf 9076861008551869251592) (lf 16443613413) (lf 16443613413))) (node (node (lf 6641530511650192507012) (lf 3514795) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132504104607917) (lf 139651667968076) (lf 132504104607917) (lf 132504104607917)) (node (lf 8707800064226900869260) (lf 1071941933398343700) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1648386740300103782) (lf 9445669804630327558180) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 828746454143238280) (lf 13690830915) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076653869361651925158) (lf 1080963977670213676) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002017000365523092) (lf 1062940781927301158) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 69826975260727))) (node (node (node (lf 1105927) (lf 3547567) (lf 1105927) (lf 1105927)) (node (lf 15503646887) (lf 1008916278633300040) (lf 15503646887) (lf 15503646887)) (node (lf 4228243487) (lf 698139315229851656) (lf 4228243487) (lf 4228243487)) (node (lf 6510338137) (lf 129752774836312) (lf 6510338137) (lf 6510338137))) (node (node (lf 1171471) (lf 3309881) (lf 1171471) (lf 1171471)) (node (lf 130303739076749) (lf 116559775957036) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259970569) (lf 738675560569667598) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908967) (lf 9445408583757311688718) (lf 1908967) (lf 1908967))) (node (node (lf 84023517438318590189256710) (lf 3244399) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 64324987412517) (lf 7527046284777389129752) (lf 64324987412517) (lf 64324987412517)) (node (lf 1071978771065159822) (lf 936833944711200790) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 140203773452463) (lf 8707746005082144538672) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 85837127663780156267462668) (lf 954852741401444376) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12416639157) (lf 7896026214343152943150) (lf 12416639157) (lf 12416639157)) (node (lf 48934106603545) (lf 96767425839152) (lf 48934106603545) (lf 48934106603545)) (lf 9372058511608756486326))) (node (node (node (lf 1368199) (lf 3522835) (lf 1368199) (lf 1368199)) (node (lf 15637815461) (lf 131956429054048) (lf 15637815461) (lf 15637815461)) (node (lf 70922862534705) (lf 74772696489992) (lf 70922862534705) (lf 70922862534705)) (node (lf 942181) (lf 1071986464089030764) (lf 942181) (lf 942181))) (node (node (lf 1543675923) (lf 3342661) (lf 1543675923) (lf 1543675923)) (node (lf 91276186993368266130636814) (lf 105565196386356) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1679563) (lf 1062934733740933134) (lf 1679563) (lf 1679563)) (node (lf 16175145189) (lf 9445561709443177447444) (lf 16175145189) (lf 16175145189))) (node (node (lf 118209782210711) (lf 3416479) (lf 118209782210711) (lf 118209782210711)) (node (lf 6936804533563976614036) (lf 9371810764144247308312) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 132506252353737) (lf 1130500274499485732) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419347153) (lf 9076861034940148318264) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 999903581552459926) (lf 810734798842003486) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 499763) (lf 9371864822732938641460) (lf 499763) (lf 499763)) (node (lf 12765570287955020955674) (lf 936849887965347896) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 140753864818872)))) (node (node (node (node (lf 1138823) (lf 9445881521099197104318) (lf 1138823) (lf 1138823)) (node (lf 1400995) (lf 1008900880973979692) (lf 1400995) (lf 1400995)) (node (lf 2056347) (lf 8265060184905422045248) (lf 2056347) (lf 2056347)) (node (lf 6241820749) (lf 138001863344196) (lf 6241820749) (lf 6241820749))) (node (node (lf 9597722763) (lf 3162407) (lf 9597722763) (lf 9597722763)) (node (lf 15772000427) (lf 98966515908636) (lf 15772000427) (lf 15772000427)) (node (lf 97926681115943859833552900) (lf 1130493675819008012) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258181) (lf 666607517547266056) (lf 7047258181) (lf 7047258181))) (node (node (lf 117108525670547) (lf 3293529) (lf 117108525670547) (lf 117108525670547)) (node (lf 1369129474381430828) (lf 123158187999296) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 114912724082829) (lf 1130504671472320532) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057823949) (lf 8707655926492527198244) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5972893717) (lf 11543273516) (lf 5972893717) (lf 5972893717)) (node (lf 93696104703966975552176150) (lf 8265006123018195828766) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 102762974726248130400632852) (lf 1153059504323035172) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007157) (lf 1153052355081388120) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4630814725) (lf 141303419248833) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 864791188510081078) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12685058221) (lf 9371909871923351961676) (lf 12685058221) (lf 12685058221)) (node (lf 8523603999) (lf 1044949473161969744) (lf 8523603999) (lf 8523603999))) (node (node (lf 112710479093899) (lf 3375413) (lf 112710479093899) (lf 112710479093899)) (node (lf 90671650296583557193433100) (lf 112160789856286) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15503909065) (lf 1130533258238197772) (lf 15503909065) (lf 15503909065)) (node (lf 16443547813) (lf 7231790286609372577804) (lf 16443547813) (lf 16443547813))) (node (node (lf 7822230220957683957892) (lf 3342691) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3691421747) (lf 139652204838996) (lf 3691421747) (lf 3691421747)) (node (lf 1712331) (lf 1130538756333289492) (lf 1712331) (lf 1712331)) (node (lf 16175194347) (lf 9445525690541763067942) (lf 16175194347) (lf 16175194347))) (node (node (lf 101165338640520) (lf 14362001475) (lf 101165338640520) (lf 101165338640520)) (node (lf 9076653868811560468630) (lf 7527172396562072010796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104422856315822162) (lf 1098969578946330662) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 13798700558169410289718))) (node (node (node (lf 1543626759) (lf 3260681) (lf 1543626759) (lf 1543626759)) (node (lf 11879637157) (lf 954875276826345539) (lf 11879637157) (lf 11879637157)) (node (lf 12953575599) (lf 738675560167014408) (lf 12953575599) (lf 12953575599)) (node (lf 6510288977) (lf 138005084799064) (lf 6510288977) (lf 6510288977))) (node (node (lf 1215997189164187654) (lf 3473723) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 8707709976289488486540) (lf 139649520484396) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57730333745161) (lf 792718756098211854) (lf 57730333745161) (lf 57730333745161)) (node (lf 2023655) (lf 8707655914397899292686) (lf 2023655) (lf 2023655))) (node (node (lf 100615582834835) (lf 3195253) (lf 100615582834835) (lf 100615582834835)) (node (lf 64324987297813) (lf 7822230218754297856024) (lf 64324987297813) (lf 64324987297813)) (node (lf 1513262256791060552) (lf 1044920335768289302) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 132507192107241) (lf 9445669811227397324848) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 990878240020267148) (lf 131952335323160) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12416639129) (lf 7822320302841473335342) (lf 12416639129) (lf 12416639129)) (node (lf 53332287332377) (lf 1062946279485440048) (lf 53332287332377) (lf 53332287332377)) (lf 17249001705))) (node (node (node (lf 9740205143286557491204) (lf 3277079) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12416589961) (lf 86871619387416) (lf 12416589961) (lf 12416589961)) (node (lf 141300197695665) (lf 1130531058946473992) (lf 141300197695665) (lf 141300197695665)) (node (lf 942183) (lf 1108015258624950299) (lf 942183) (lf 942183))) (node (node (lf 14161191059) (lf 3440973) (lf 14161191059) (lf 14161191059)) (node (lf 131403519221927) (lf 117659824472116) (lf 131403519221927) (lf 131403519221927)) (node (lf 1663115) (lf 1098963530759962638) (lf 1663115) (lf 1663115)) (node (lf 16175145161) (lf 7674584207470803320854) (lf 16175145161) (lf 16175145161))) (node (node (lf 7896026202252887867526) (lf 3539325) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9002857884217955877012) (lf 1080950782456741916) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5704933395) (lf 1130511269615927332) (lf 5704933395) (lf 5704933395)) (node (lf 141303419314353) (lf 9445669822222513602628) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 4362330141) (lf 918821190502998046) (lf 4362330141) (lf 4362330141)) (node (lf 417835) (lf 7527136373262611120182) (lf 417835) (lf 417835)) (node (lf 2056413) (lf 138001058037816) (lf 2056413) (lf 2056413)) (lf 8658002029))))) (node (node (node (node (node (lf 286725) (lf 1711431637323710524) (lf 286725) (lf 286725)) (node (lf 4362313753) (lf 131951999082526) (lf 4362313753) (lf 4362313753)) (node (lf 1548443) (lf 8265042165009354391606) (lf 1548443) (lf 1548443)) (node (lf 1826971) (lf 1071957876786708536) (lf 1826971) (lf 1826971))) (node (node (lf 10268778631) (lf 3490077) (lf 10268778631) (lf 10268778631)) (node (lf 1044936280432230564) (lf 105563317338136) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1153027620231119024) (lf 1098963530357309448) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1990885) (lf 1130537662861443182) (lf 1990885) (lf 1990885))) (node (node (lf 15944596496403) (lf 3391829) (lf 15944596496403) (lf 15944596496403)) (node (lf 131403384971407) (lf 109963377180726) (lf 131403384971407) (lf 131403384971407)) (node (lf 42336231399437) (lf 1153059502846640142) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234301610) (lf 7231952421693516349462) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13745439023113) (lf 3473791) (lf 13745439023113) (lf 13745439023113)) (node (lf 65424767508531) (lf 1080973872201269276) (lf 65424767508531) (lf 65424767508531)) (node (lf 14430134419) (lf 1044925283906158628) (lf 14430134419) (lf 14430134419)) (node (lf 8892402629997261095088) (lf 9076861041537218084932) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 729663413244969092) (lf 70927023611969) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 10773348927599370608674) (lf 918829992434565166) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 4362575901) (lf 1080987068756918336) (lf 4362575901) (lf 4362575901)) (node (lf 15101305045) (lf 1071964473856475204) (lf 15101305045) (lf 15101305045))) (node (node (lf 7453250302387237781643) (lf 3326247) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941055131685) (lf 116558702215196) (lf 26941055131685) (lf 26941055131685)) (node (lf 117111478853765) (lf 828747552983023628) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564549) (lf 9445480638052814864392) (lf 7852564549) (lf 7852564549))) (node (node (lf 99516071190661) (lf 3473755) (lf 99516071190661) (lf 99516071190661)) (node (lf 106114751783085) (lf 117661166649416) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912724033677) (lf 1130517865612050452) (lf 114912724033677) (lf 114912724033677)) (node (lf 8855504637150434525356) (lf 9445615761434799013924) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5972893705) (lf 12214362166) (lf 5972893705) (lf 5972893705)) (node (lf 135802102669463) (lf 6641611587432091074604) (lf 135802102669463) (lf 135802102669463)) (node (lf 134705007206597) (lf 1130511269750145062) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443662517) (lf 9445840980998586548332) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 10000375941) (lf 10000375941)) (node (lf 10847144912193109418018) (lf 918839882200670272) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 4362592311) (lf 138004682096667) (lf 4362592311) (lf 4362592311)) (node (lf 1827031) (lf 1130534362313244752) (lf 1827031) (lf 1827031))) (node (node (lf 112711552966797) (lf 3408183) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390292621) (lf 139648580960286) (lf 97318390292621) (lf 97318390292621)) (node (lf 126458200129670) (lf 1107970729880502284) (lf 126458200129670) (lf 126458200129670)) (node (lf 7986815079) (lf 9445480640251838119948) (lf 7986815079) (lf 7986815079))) (node (node (lf 47830836387863) (lf 3309929) (lf 47830836387863) (lf 47830836387863)) (node (lf 12282388627) (lf 139653010145376) (lf 12282388627) (lf 12282388627)) (node (lf 16040730767) (lf 747682760361295894) (lf 16040730767) (lf 16040730767)) (node (lf 17114734831) (lf 9445669805729839185958) (lf 17114734831) (lf 17114734831))) (node (node (lf 1286299) (lf 1966147) (lf 1286299) (lf 1286299)) (node (lf 35737953542169) (lf 1080976072298299436) (lf 35737953542169) (lf 35737953542169)) (node (lf 14430134423) (lf 1153059504457252902) (lf 14430134423) (lf 14430134423)) (lf 17114783959))) (node (node (node (lf 11208302727) (lf 3244301) (lf 11208302727) (lf 11208302727)) (node (lf 11879637129) (lf 1008922875703066708) (lf 11879637129) (lf 11879637129)) (node (lf 17114325175) (lf 1130500272620437512) (lf 17114325175) (lf 17114325175)) (node (lf 123709958095056) (lf 1130533264412213352) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 11745222795) (lf 3408193) (lf 11745222795) (lf 11745222795)) (node (lf 26941189316623) (lf 112161863598126) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027399305) (lf 1130511268139532302) (lf 14027399305) (lf 14027399305)) (node (lf 197919140266084) (lf 9445669792535699652622) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 100615582834823) (lf 3309943) (lf 100615582834823) (lf 100615582834823)) (node (lf 99517816152213) (lf 7896026202248525037592) (lf 99517816152213) (lf 99517816152213)) (node (lf 16174948557) (lf 1130537656955863062) (lf 16174948557) (lf 16174948557)) (node (lf 132507192074449) (lf 9003074054247129382960) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 2080563215) (lf 810733699330375708) (lf 2080563215) (lf 2080563215)) (node (lf 12416622745) (lf 9371900848231422787630) (lf 12416622745) (lf 12416622745)) (node (lf 12691792317210438467608) (lf 1130537658700693552) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 16443580601)))) (node (node (node (node (lf 548871) (lf 14093889002893308837950) (lf 548871) (lf 548871)) (node (lf 1297071879068287000) (lf 810742495423397932) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 1564827) (lf 1080981570527608886) (lf 1564827) (lf 1564827)) (node (lf 2056395) (lf 1153022668266995739) (lf 2056395) (lf 2056395))) (node (node (lf 110511187370117) (lf 3244321) (lf 110511187370117) (lf 110511187370117)) (node (lf 1044936280432214152) (lf 117657945423896) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 680003) (lf 1153006725885853704) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 1153055653616320539) (lf 1990891) (lf 1990891))) (node (node (lf 46732801155093) (lf 3408215) (lf 46732801155093) (lf 46732801155093)) (node (lf 8781505959783715651750) (lf 123157516910646) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 51132727140365) (lf 1130493676355878932) (lf 51132727140365) (lf 51132727140365)) (node (lf 7315693645) (lf 9445669796933746163734) (lf 7315693645) (lf 7315693645))) (node (node (lf 3825410071) (lf 10939990040) (lf 3825410071) (lf 3825410071)) (node (lf 65424767508503) (lf 1080959578684112926) (lf 65424767508503) (lf 65424767508503)) (node (lf 48933972369477) (lf 1071946881670430756) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986913395) (lf 1062963868517204048) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 2483101701) (lf 17249067201) (lf 2483101701) (lf 2483101701)) (node (lf 11611185285) (lf 900818892459933748) (lf 11611185285) (lf 11611185285)) (node (lf 499765) (lf 1080976074177347656) (lf 499765) (lf 499765)) (node (lf 14832803997) (lf 1107993270875504708) (lf 14832803997) (lf 14832803997))) (node (node (lf 42334217674763) (lf 3359023) (lf 42334217674763) (lf 42334217674763)) (node (lf 33538393350181) (lf 139648446742556) (lf 33538393350181) (lf 33538393350181)) (node (lf 954875284611965060) (lf 936833944040112140) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16443580645) (lf 9445615746041636225032) (lf 16443580645) (lf 16443580645))) (node (node (lf 117108525670533) (lf 3375457) (lf 117108525670533) (lf 117108525670533)) (node (lf 132504104607919) (lf 117661435084876) (lf 132504104607919) (lf 132504104607919)) (node (lf 130305886822541) (lf 1130531059751780372) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 8781587017975575740452) (lf 1957999) (lf 1957999))) (node (node (lf 101715094462613) (lf 13422362691) (lf 101715094462613) (lf 101715094462613)) (node (lf 135802505322663) (lf 7527082324569524437036) (lf 135802505322663) (lf 135802505322663)) (node (lf 990909030104334484) (lf 137999850078246) (lf 990909030104334484) (lf 990909030104334484)) (lf 1103514964915290292))) (node (node (node (lf 13221666949) (lf 3350935) (lf 13221666949) (lf 13221666949)) (node (lf 11745419399) (lf 131954280783936) (lf 11745419399) (lf 11745419399)) (node (lf 4228309039) (lf 1130480481410842632) (lf 4228309039) (lf 4228309039)) (node (lf 1826975) (lf 1153059507275825232) (lf 1826975) (lf 1826975))) (node (node (lf 918828892453707914) (lf 3178809) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 130304007577765) (lf 105564659515436) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535120437257) (lf 698139315632504846) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798631) (lf 9076861010750892507148) (lf 7986798631) (lf 7986798631))) (node (node (lf 47832447049751) (lf 3309933) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339638579237) (lf 6715326495137909162008) (lf 31339638579237) (lf 31339638579237)) (node (lf 1958111) (lf 1130504671606538262) (lf 1958111) (lf 1958111)) (node (lf 140203773485231) (lf 9445831935316424818726) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1286173) (lf 819738699561877528) (lf 1286173) (lf 1286173)) (node (lf 106115288719541) (lf 7084369475098456277038) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108007568553951382) (lf 1130511270421233712) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16577650871))) (node (node (node (lf 1171591) (lf 3260687) (lf 1171591) (lf 1171591)) (node (lf 15637733513) (lf 1008923970718318659) (lf 15637733513) (lf 15637733513)) (node (lf 9371810785588483047582) (lf 1130511267736879112) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 140752589652176) (lf 1108013062084804712) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 11745353871) (lf 3195205) (lf 11745353871) (lf 11745353871)) (node (lf 61026049810471) (lf 16107552814) (lf 61026049810471) (lf 61026049810471)) (node (lf 1044949476249731208) (lf 137998239465486) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 197919140249672) (lf 7674584206371291693076) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 118208171532435) (lf 3219847) (lf 118208171532435) (lf 118208171532435)) (node (lf 134702591025301) (lf 7896071238244798824472) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709085556937) (lf 747687708499165220) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507191877809) (lf 9445615772429915291704) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 86441664369572064459407374) (lf 1008895937198424092) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1581241) (lf 8264961099116549947444) (lf 1581241) (lf 1581241)) (node (lf 778267) (lf 1153059505128341552) (lf 778267) (lf 778267)) (lf 140753999134904)))) (node (node (node (node (lf 1138821) (lf 9445881521099734106334) (lf 1138821) (lf 1138821)) (node (lf 319523) (lf 918828892922937388) (lf 319523) (lf 319523)) (node (lf 2056371) (lf 8265042170506912530496) (lf 2056371) (lf 2056371)) (node (lf 6510321741) (lf 1130517868833275972) (lf 6510321741) (lf 6510321741))) (node (node (lf 1138699) (lf 3260709) (lf 1138699) (lf 1138699)) (node (lf 7181033515) (lf 86871887822876) (lf 7181033515) (lf 7181033515)) (node (lf 97926090784102505085681668) (lf 1130484879725854732) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 9445363544462503018504) (lf 1876069) (lf 1876069))) (node (node (lf 99516071190675) (lf 3178841) (lf 99516071190675) (lf 99516071190675)) (node (lf 8781505959233624260750) (lf 112163071557696) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344237589254090412032012) (lf 792718756500865044) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057873101) (lf 7674593222366639472676) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 48932092846103) (lf 10940039198) (lf 48932092846103) (lf 48932092846103)) (node (lf 93694038668630720082395158) (lf 1080963976730689566) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327135043605) (lf 1107975678689460260) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880275) (lf 9445831958406169002064) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 4630618117) (lf 17248952545) (lf 4630618117) (lf 4630618117)) (node (lf 15369281669) (lf 131953475477556) (lf 15369281669) (lf 15369281669)) (node (lf 12953559221) (lf 1144046260170244168) (lf 12953559221) (lf 12953559221)) (node (lf 6510338079) (lf 1153059506470518852) (lf 6510338079) (lf 6510338079))) (node (node (lf 9887797112474035109892) (lf 3244337) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 59926672416781) (lf 100066161770526) (lf 59926672416781) (lf 59926672416781)) (node (lf 1761481) (lf 1044920335097200652) (lf 1761481) (lf 1761481)) (node (lf 15906676933) (lf 9445804897225986129928) (lf 15906676933) (lf 15906676933))) (node (node (lf 7822122132367603810436) (lf 3162467) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16174817457) (lf 117661971955796) (lf 16174817457) (lf 16174817457)) (node (lf 8707854109071898132620) (lf 1130534358286712852) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13503584176538450182190) (lf 1153011673150980132) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 84122707067016) (lf 14228414548) (lf 84122707067016) (lf 84122707067016)) (node (lf 9076653869361651925142) (lf 7379562415175108132908) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269653250196) (lf 1130533259983028262) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 69826975031351))) (node (node (node (lf 1006706695) (lf 3178761) (lf 1006706695) (lf 1006706695)) (node (lf 100617059360903) (lf 131954818441288) (lf 100617059360903) (lf 100617059360903)) (node (lf 8523341871) (lf 1130484879457419272) (lf 8523341871) (lf 8523341871)) (node (lf 8657838175) (lf 138004547862616) (lf 8657838175) (lf 8657838175))) (node (node (lf 25840603750411) (lf 3359035) (lf 25840603750411) (lf 25840603750411)) (node (lf 6936768500368374268044) (lf 117659287601196) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57730333810761) (lf 1130493675953225742) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638257831) (lf 7674584203072756809742) (lf 15638257831) (lf 15638257831))) (node (node (lf 84023517546404981246148614) (lf 3285391) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339638464533) (lf 6641611576436974796824) (lf 31339638464533) (lf 31339638464533)) (node (lf 1712209) (lf 1130517865746268182) (lf 1712209) (lf 1712209)) (node (lf 16040911023) (lf 9445615768031868780592) (lf 16040911023) (lf 16040911023))) (node (node (lf 103914386137229) (lf 954846689523949592) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953526455) (lf 1080963977804431406) (lf 12953526455) (lf 12953526455)) (node (lf 53332287348809) (lf 138000521166896) (lf 53332287348809) (lf 53332287348809)) (lf 17249001717))) (node (node (node (lf 1122313) (lf 3195157) (lf 1122313) (lf 1122313)) (node (lf 12416491657) (lf 131956428505155) (lf 12416491657) (lf 12416491657)) (node (lf 8657575993) (lf 85221278679048) (lf 8657575993) (lf 8657575993)) (node (lf 827459) (lf 1130534364192292972) (lf 827459) (lf 827459))) (node (node (lf 5570207763) (lf 3293515) (lf 5570207763) (lf 5570207763)) (node (lf 91277957943850287122169894) (lf 109963242962996) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15772262603) (lf 1130533258372415502) (lf 15772262603) (lf 15772262603)) (node (lf 1908965) (lf 9445669795834234535956) (lf 1908965) (lf 1908965))) (node (node (lf 6715326495144419672198) (lf 3441021) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9002857885867424759972) (lf 8265042148516679974936) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1080987069898653896) (lf 828752501791981604) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 141303419347121) (lf 9445795916415010439224) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 999903581552459918) (lf 864777994370547742) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 499739) (lf 1080980470881746996) (lf 499739) (lf 499739)) (node (lf 1827037) (lf 1130517868027969592) (lf 1827037) (lf 1827037)) (lf 2089211)))) (node (node (node (node (lf 1204359) (lf 9408965512754617893054) (lf 1204359) (lf 1204359)) (node (lf 1466531) (lf 131952938606636) (lf 1466531) (lf 1466531)) (node (lf 9224227824150015983770) (lf 9371864829330008408128) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 761941) (lf 1044942876092203076) (lf 761941) (lf 761941))) (node (node (lf 11476770955) (lf 3211559) (lf 11476770955) (lf 11476770955)) (node (lf 11745452171) (lf 100066027552796) (lf 11745452171) (lf 11745452171)) (node (lf 117111747322053) (lf 747682759690207244) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258149) (lf 9445399573259522048008) (lf 7047258149) (lf 7047258149))) (node (node (lf 117110136283283) (lf 3342681) (lf 117110136283283) (lf 117110136283283)) (node (lf 167129056133164) (lf 16107700288) (lf 167129056133164) (lf 167129056133164)) (node (lf 130305886871749) (lf 882786895388696596) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057823917) (lf 9445525689442251440164) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 31337759285257) (lf 11678277678) (lf 31337759285257) (lf 31337759285257)) (node (lf 93696104730989123407757334) (lf 1080969474288910366) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726246480931749908) (lf 792724804284579878) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7852679221) (lf 1153055653616320600) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 9463472261) (lf 1157564758318907584) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 900819991971561526) (lf 1368103) (lf 1368103)) (node (lf 12685058205) (lf 1080987069562224716) (lf 12685058205) (lf 12685058205)) (node (lf 15101321431) (lf 1130531063778312272) (lf 15101321431) (lf 15101321431))) (node (node (lf 112711552835723) (lf 3391797) (lf 112711552835723) (lf 112711552835723)) (node (lf 90673421238059478307651620) (lf 116558836432926) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14430052487) (lf 1071941932861472780) (lf 14430052487) (lf 14430052487)) (node (lf 15369543845) (lf 9445399575458545303564) (lf 15369543845) (lf 15369543845))) (node (node (lf 7822230220957885309060) (lf 3178857) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3557187603) (lf 123159664394326) (lf 3557187603) (lf 3557187603)) (node (lf 16040730827) (lf 1153006726691160084) (lf 16040730827) (lf 16040730827)) (node (lf 132507192090799) (lf 9445561719338782097446) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 101165338624136) (lf 15033172003) (lf 101165338624136) (lf 101165338624136)) (node (lf 1515577) (lf 7822320301741961707564) (lf 1515577) (lf 1515577)) (node (lf 12617996333166656897046) (lf 1130537658029604902) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 17114783987))) (node (node (node (lf 2617368583) (lf 3293449) (lf 2617368583) (lf 2617368583)) (node (lf 12416508069) (lf 963882476215304259) (lf 12416508069) (lf 12416508069)) (node (lf 12953575583) (lf 1130493675550572552) (lf 12953575583) (lf 12953575583)) (node (lf 8657838169) (lf 138005219033176) (lf 8657838169) (lf 8657838169))) (node (node (lf 1215997190170861574) (lf 3506491) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 8707709974640019669132) (lf 98967723868206) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027399365) (lf 1130500273023090702) (lf 14027399365) (lf 14027399365)) (node (lf 16577781927) (lf 9445561706144642564110) (lf 16577781927) (lf 16577781927))) (node (node (lf 118207768879251) (lf 3277173) (lf 118207768879251) (lf 118207768879251)) (node (lf 93091568025198314593337380) (lf 7896017195049270280216) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 184723389907016) (lf 1130531059885998102) (lf 184723389907016) (lf 184723389907016)) (node (lf 141303419363565) (lf 1062946276331159600) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 990895282651873428) (lf 131951596429336) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1515703) (lf 8265042160611307880494) (lf 1515703) (lf 1515703)) (node (lf 53332287234073) (lf 1130533260654116912) (lf 53332287234073) (lf 53332287234073)) (lf 17249001657))) (node (node (node (lf 1188989884648439812) (lf 3293463) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 15637881009) (lf 94568200896536) (lf 15637881009) (lf 15637881009)) (node (lf 869299194305118384) (lf 1062934733338279944) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 843843) (lf 1108015261108060268) (lf 843843) (lf 843843))) (node (node (lf 12013723795) (lf 3457357) (lf 12013723795) (lf 12013723795)) (node (lf 131404458762415) (lf 123157382692916) (lf 131404458762415) (lf 131404458762415)) (node (lf 1679437) (lf 1130537656418992142) (lf 1679437) (lf 1679437)) (node (lf 1908937) (lf 9445471638550141501462) (lf 1908937) (lf 1908937))) (node (node (lf 7896026205551489900678) (lf 3359103) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9002857885867424645268) (lf 6641602571436743295004) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430150867) (lf 936838892849070116) (lf 14430150867) (lf 14430150867)) (node (lf 132506789224625) (lf 1071964470836396100) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 6509813789) (lf 954849988058832926) (lf 6509813789) (lf 6509813789)) (node (lf 11584834534455200006170) (lf 7822284278442500816950) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1810587) (lf 1044936279022436408) (lf 1810587) (lf 1810587)) (lf 1711438234930479196))))))
set_option maxRecDepth 524288 in
private def p38587 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44ac02e81e70022036a875c2671e36024c04681830b1a12cc34b86bb1e621bbc4a2895708e6234c875513d83061b8c245869d09a241ec4a0894712de24b4477885f227a06b4777803b227f164c24d513d9d460a3c018808105f6015c76b513b80b244e60ab8005010144de1ca9128a26b238c4a486e6a26700bc0158ec2a263251c040912f925a217a1ddc6dd00d2131a1dcc3b908160eea896c03f21c544ae02e81e702a941f610a907ca253085c88b512782fa006404a5125842e0e3412590a50dd9448e10b82e704920364890c8a1223f258c436511d803200540bb511b802a05e288cc217049242c404051178d9201841254189842e03d40c4838b0496055c88ac8a306ff255c43e437b86fe100c1bd51138c7e199a888c1650c96173a887c1250c5e16c2886c56d2217190433551098c9a1d1c40b501588d640520bfc42908662eb20bdc17f003e05ea830c7c920c13f3e07d81348aeb15d441b866c8e5b189c3334729804602f47e746858e5a1a143945107858244164bc88ad92b622b2881c29305f1440635f823ca1ff169430950fd8e061d6a87dc09d019143e620384010c8a07da87bc0e5004d43d6232846904b543ce23183b28d271a4c01350f181f605e2877c83b0cd943b647189488453085401a82bb045143ae3d083cca1d303ec09d50e7813a03c2872c6470c25438e04e80cca1c303ec04e8026820307240808612a1a7047486950df8436437636f825a8cdf0fbc24341f58c9e07d2336c66f0bee19b286dc62b20fd43664c588e187fe23ac47050d7873643564c288c992d62322869c62f1f59434616c82e10536032a867c469202d07860e381e0a19b0fbc23f50cb8c8a199a864c09d0195431e0e681c7019543162c0879a92bb25bc4ae50c3843a0a6c01350c1871a092a85fc0210d2942f602785b0a177225c4afc95712bd42e61a0841ea16f101c20c82d6a16b086c36d8694a167092c858cfc310ad42be03f8893912642b64b78858a157250c45bc963116d42a637490a7849242967e1893ea14725b445950a19c160d5c69d509f8b3242764bb890992d6242284dc0450965426658f8aad03fa2b1284bc6950ff21e5c3095095809e12ca849c3ff11ca260446b5091889211ea847c4291001423624584989d7b00d401e8ebca11717fc3088532a1130854114508780ca0252842ca8f150a053c53e47938ff21e4a841c48b0d3a133424c508189ea14ca83fc6410ccd1e4e3c98612a0fb0d5c34f8039045541ee34e84d10dd541e610b80610716092483bc3c920eb22744b688cea0e70a6405180f0a0e303ec09b40d38ca211b440e40cf819e005c0694fc988ca3f22837c62d093e14ca836c4330e262012244c1c903e904fe30a85db0cc104e609c8019027d121e2448401090d211e02784ae908b004c42388448a3b028428e80cca0d725fc4975001801e0004800506988d6207a833c6b10959419604285e520662172831c69f045141862338818a0bf168c2d3861290971b14376430381460c0c0784843919e234c421884b12c2251482ec7bd0cea1baa81ac00f000240d282dc349083d41663d687f0a0af139482ac6d5098d414e1a083b4a0a3013c09d504f809e16ac09d504da06e2342822c00d000241141e45031838e40c2825c0fb02f9207e3fb881ea093255c4695047843201440135045822621dc468452b8d6e14ac25650438d6e14ac25a50418c5a184a81fd03b0dd521de4b7887692a325b44a8503d99f633e4309503ba06e250281cc6bf00a212c2479c92d11e540de4b78892913716e42f2484f909e226a053c1cd014d40d634e86eb1ff2126a800c5e52002126a819c957123540c6309840903c540be1178026a05b1514815c543062540a63fb825b0db61b7c40f50278436096a812c0fb02ed3ebe3158faea0470a641928312a04311040ef501f825e407608e8026a0370464094802683bf18bc0ef50198c5a16ba80bc64f039203bc0fb5009838e402280ac7f70c9a1d6440e501384361b8412d486792c6219a808c62f024a16da43cc95710f125364b1894ca01f25bc477500d801e00043518715093225344b188f0921b260448648ab92ea22aa489c935122521464288910a017244c49a88caa01318c421d81e0a00f23cc4968898a00b1bfc27750038bca4006477896f12313ec63188fb09fff0fcc0df48198fee20627fec00f00021a7424c8ffb8dd63fe6477896f12813fde38187249feb0cac7f54ff3918225ac4bb4ff185320c3a7f7c133095616da7f6c97f12e13fae1f6847e9fd30f8c7da4fe788260c5a7f2c0c303c13f8e10e821f083d3f8614c82dc9f9b111c7e6488592ea22127efcfd508f53f76116843d05ad3f6e07481f6820304040fa48bf92ea22fa7ecc57b0b813f5e14c843d083d3f564b988e69fa710fc0918fac9fa32a241038aa29f9f07840ee843f02753f3619e839a9f9718944014fc98392058c0fa4fc78d7612ca7e2c8911f8725b444e48e9931611ec42ac85511d124de42189370d013f060438fbf82ce06f2458c95b116122be4c088ae9f7b03ec0134fbb839207da7dcc57f0b613ede119828a92e725d44b9488b9302222a446c935111925fe4c0897e9f6b10dc23f4fb3887a0b627d8c1c7018e3ebe22081e090a7214c44341df838e04940ef4fad838e077a7d5c093037d3ea638384190c25) (ReplayFast.packedGroup 6 0x470413485531e363b5c02b913900f60e0442f825b125a0b8c45d915ca3833cac3ec8f330fc63cd424c80751e42132436a84c70c8e3604797881710161bec1348f1b08ea121c615517fa2fe3b0a8dfc475079544e679580752266458c1348f1b08ea44e285ec5550bf613d425890bd20cd44e603d9139079546f649688d490db22844b1886d234546ee0cf835b20ed252e4b7894aa3730a0c75151b789ea184a8dac2811e3541de1c6907722e546ce06e91b192da21aa4aac96312a946be15b86a30a26461a8d6d0a3063d463610b918ca35722744b688cf22bd46a639c91a5914e238c4ac51a383ce037a46bc98111ae0ffa89cd13911a5468643e913992ae217224ccf2b0932015403a807300d23c5c77e8ea323421f843f38f291e663cc40ca83950d9e16ec3c787bd12ca25a44ab88e310ba220489c51a180ea3c5c10b80691d4601cc77e80551e42064c1c591a100e601a403a8f171d463c8402a806f1dae3bf40c990b30d9e3ccc3ec8f310fba3cd41c591a31e361b3479787690daa008417191a50f7e1b543a691a78dee1a528d2c75b0e061ff479651a3842e0b9c8d0c083216209128cfc461106612128adc21722b546664ab887d03ce05628cbc6ad0e061d74393519388be07c224cc4991d463cac1418f210daa13a4263826f1e2e41948cb8f29232646648cec0410129466e89080dca3333c8477781a31511464e0d69192a32f09bc2db8b06a2fb1b3c8b9878f0f7a45f445345b78f9e0ee22d9c5b30bf216da8caceef1e423cc41bd835b1505464e7778f2105023c6c2398b15090e1f8c798837b06b62bda8c8c1a91e51463e31781dca31b092419090a3a14622728c5c96d10f519e633c867123130e2c12550c1809643028c1c4f50aa945ce10b9172a267460c8995065871a0e2c8328f32a30f1c0438a41f583ea439a8c2c0471f79460e36a8d811afe00a4018802d1e4a3bbc35884e1096212cc2968521098e1694872517f8d62012c27084b1096614b4013916d8b06184a346c68d004d43f6356804b09c2430629784b0913714b4290861289333cac24c86790cea19c48608f2d22fe3ccc44d8f1700b6460c79087e90fce3ca479a8f310daa45b4353886110be3c94471892d09c225a445284c7049216e417187b91012202c797875d21f9460e02d838d049622744b688570106458e0d58f289137458c79481ab0106218442f88e3125a247c46a88bb113546060b581bc9137226c1348f1a91371b5c10d869722ee0e0412d86ff05c6226c79887e322ba3cd228fc51f0c2545fe34b86d30fc21f647948f211e6206ac35380831e4a2184471891f09c2226a8b3c7bf0d29430633c86750ce21a843518f311e4a1f643f387e31e523ccc7908f350356020c430885f11c624b44b488a5117613848b38f1700b643028b3c6d7098e16e43de838122ce404a8bec8e312d124e64b789390d0145ee4b68960a2f300140ab514b8046034224ccf2b09321ab479491791e421f9c798826d1e2e016c8b6885910c225bc47188ef123e069c36a889b09c23c9424580312295226e2639095113545e679481ab01062184471891f0daa1ab437f84c70b7217942f390951e621f8c32f8f34a12b163484a5177879609a42398f1aa2eb085c02d91738d9e43028b8c7030e4d020e0418001010945be24580310935412e0d7904aa2cf09a4171915d1e35457e23983ca89333cac79684991e2e459c79087e90fce457a8b6c6d51b0235fc041807f032a0684014803122663bf47778f2509c21ac425984b1098e15fc2d485210b96184a8b3c05b1e521b540d5808310b2217c4b7892d11de22948b6838b071a3bf479985cd22cd45b610b824b0d9e3ccc3ee87d922bd41962e68efc8933458c7968f290daa06ac24c901304d20b8c78d86f70dfe131c2dc9065000200a401880831e4a218425988e30b1a247c2f2506583560214832885f0b1a24b445d915d1e6a1f8c79890958b22165479290951ddd45a6150841e89333ca40d5821b0daa0e048b48efd07520eb424c8f2509c2131c0b586fb16f112660d5803109320214856d0ad11dd12660d58d811afe122c018849b0932164c042858d0a263bbc42f8ec301f624b402388d5004e0f2404f834d083e45ae0eb813ca2d30e0479481ab00b2020c42c886110be215c4b788e3125a25b4477891f11aa21ec1e591691e6616ec2f3820502b145a636a87cf22cf1f642638f3109c23c948b2c0312299458e1368f20a2c3079c76b515f9e6a1ff4798515d88ea0c82859c21703260e2c8598082a2b70b9c124515988e60c828abc46d0ca212228aac249226b44d445342d1a0ee44a2163c2d1058e107a8a9c36f0275054e10b818f0716054c88a824aa2a31a64375514f85d209228a6c48b0d4e452e2c8849aa29309bc1338f2b1e36212c23990ab0641426e271909aa28701d437084e3008a131c3239143035a06cc2e7857f09661ac43f8514380ea1b8427184c71e623bbc8a181b104de1fc28a1c6470b7201140c18f331dfa09ac79091431e561ac425991478afe173a8a1c6c70f1e0d6c1c787bd12c225b446783c8a1d73ca403480930dc2131c32385b9077e060c37190eb0bca246c48b895712da2514437887b10963cbc2a985491dae45048a151458f221aec34a51439b0235fc0dc85cd0b8e184c59285a70fe145060c181ad1dfa)) (q (ReplayFast.packedGroup 6 0x24b445280851e363bf48dc9189234203d47998f170702055410d807521ba0bec8b04b5f9e52021478d8ea3093247448f48b5f1e661b1c8f581af01f601cc132904b1e2e0e0410b805b0496229c4718949209d47ae8e880851e363a8c1328f1700b612647518f291dde2d7c79986c7239b47348e74b5fa3d247441d38b5f1dde01cc8254b5fa3a23ca40428f1b1d4612643ed82651e623c5c34d86c900b61bac5af91cea3d33bf47518f29032a47448f48f1701061264364886110be238c4968949114a1bac89b869b1e661f6c79851e9a3b2474624c86e323a20a2a8f3c031226241ea8f2c94723c724b442f8082a08b36046bf858d208a0d6c82f8f30a3a33ca47518f210356020c24c91d11e661b1c8e6c86111c647328dcc5bb237147467518f291e4206ac8e88082a3c3439c87a81f4a3a3126437180750dc2131c277821b10c2238c4a491d110c2238c4a491dea1ff16a487f51df89321bac8a8869b1e5a3cc48a2870310963cba8dcc38f032625a447191b892d31b1c4b451dd8b2e476e245849aa3b302141328f1aa3a7085c1255189842e1b248c451c580e2086c1d890dc92d325244b4905ca3732184440913a810b46e47518f29010a126418c86e30512471477e85cd034e474a8ebc04f004d474e24c8f330d8e13748e991d591c6218404151d3893247364a486eca38b126426e81950106126426e886111c625248e585b900ea126426e886111c6473480989490dc2086c8e291d18ce21bba8e2c49920f6471479251cd92d2252424c8381074a3ccc363905ca393210c8af51a180b2473c8d09162a09f41ec3758f250d363cc41b7904e810b46e424c8ea31e52137418c86e3051201d48e68efd07464724471886120963bbc01681a10109473e01681a1010147268e48498a39b126426e81950106218447191c9929247248e5cf330d8e1bb28e4c94909321f6c798869b0ddd471e0738026a38b126442586eb1e5e1a6c3a891451e61470e79791c19096234e4a2895711a6457a8dcc4990dc60c6414751958dc21b6478b8f2f229f085c8a749118bea24444b58924a2ff1b248ad517d8142184a899c69d21db1b1437450958e061c8a795c86121da1ba25afd0ed10c11ee63ac90688a5742b404044999e5614ac8dc8f2b0a563ca46bf8d810932132436a917d1dfa01cc2698f25098e171c32386b122ee3bbc0d087e71e6242548998b5f00b616e43f08f330f1e1b3c3f48f350df60fcc1f7807b10c2238c48f89690bc61ee44138b72a2fb14ac79587e71e621f84799878f16be1b3c794821700c216ec1ca87bd12ca255c451824aa2c703d40c58156927b229c34088e3127941962a8861296c301cc2e684c696bf14ac795826d1e2d14ae79586f70a563c5c5b08f330d9e3c8479586d5093213245af8069098e41942dc821722c61f8c798878f0f7a25944ab88a322f9458e2958f1716c23ccc3678f211e561b5424c84c916be01a42639065042e3cd48bf8eef008246548b1824b00c23bf48dac1ad0129465679481a91e4145fe79a852b1e2e2d8479986cf1e5212642648f2b0daa2d7c03484c71e42419410b81a322c645f6125824700be3b5c2a98f2f05d246d28b1cf210a563c5c79586d5093213245af8069098e419444e896d119e0f2c23a91b4a27301840c450758c5a16c25b0cf290932132479587d91e62425479086d516be01a426385cd1dfa065c2958f1700c21f7479a90650b72085c5b086cd1e5e154c76b82811e360b9c23a824520ea0f2a5f6cf311e423bbc1bd85b306b62fb25b0c19700c2085c12588a711c6247c32f85e296bf14ac78b8f21093213247958ea300b644e400a80731dfa0e2c5af8f330d9e3ca42dd84d312c206247928f311dde1ac42d584b296bf44e401080151d463cac36a8499099236046bf8f2909a63c9435884b3096218b45af85c50b921f0430984f70d292d7e89c80151e563a8c24c8f2909a63c9435884c9096612c431687d91e621f7479a8f2100e63bf40c9852b1e2e0e2c6c08d7f09ea458c2a786650c261694777837b03760d6c5b085d716bd458e02d82171e5e1b34125889d12da233c23b83caa2733a8c2958f171e423cac36a8499099236046bf84c722c616e4832864722723cc44b08f330b9a17143e78f2909a63c9435891771dde0dec0dd835b16b545de02784b3096216a48db51399e4214ac78b8f2b1d4644cc8b1805b0fb23ccc8b990bd913a25b442b807a92c3016c8be452b9e5609bc7948f2b0daa126403a821b1e423a8c8b1913309a63c9429582690aa6152478d8ed700ae01ec42f8857125a25b446a886b12c20374171825b0702457a4b0c49909923cac36a8075098e191c10d8d811afe025c04c917e8a5714ac7998ea322723cac794849909a63c9435884c90daa01d426386471e4225841c78efd0b8e42f47958f211d4644e429589610daa12642648075098e3ccc1c78efd0b8e191c37d8f2909a63c943588f31212a458c6c08d7f0a96184c59d85a9037e46524b0cf331e5e1b2c79586d50932132403a84c70b723cc43c787bd12c225b44678f2b22c645da8aed15f1e3514ae7958f2909323a8c2698f250d6201d4790916309921b542638647043636046bf85cd0b8a1f043e7869504b613ec15086fb0ea2184c383852b0b5206ec54951399e5601d48998f2122c61b5410d87e31e6a) (q (ReplayFast.packedGroup 6 0x10407d90f102fa1194125805f206a3b5c2c680e520e204ec013843f1fc5092e36482171d46092a008c4c90a3e3ca42718f2509321b24008415181e63c5c006851f0702024c03290130dc2086c25b817b21ea405a079c51f09c63c9479484c9096e126436483810a3e003403280e102fa03ec00840e189321b24006851f035a004686e8eee801b3bf40798f21031e3ca40798f211dfa038428f801100ba3b5c37082671e36054403384c70c8e154c797800d09321b146bf851f1b020b8479285a31e621a6c46986e685c312642688842801b004428f806702a21264794800d012a2a2402284d11e49003624c80f31e423bf407080110dc2147c0338151098e0e3c7998f290b8a017476b85531e5e1b14323800d000235fc6c082e1114e13447778f250b4621f479886e70b2a0d6c4a0887702250b860798f211dfa004428f8151071e3ccc133886b1e3505460a8849901e63c8428f8efd01c21324008805d1dae099c78d85532385054624c8efd01c2147c2718f250d3a03cc7908f29099200441c781511e66400404982670b2221bc5b840e181c23ca20acc1e708e605641e591bd10fd0b6e16d840505c122762fd855481c3004428f806701e60384264889d0932134479288d5808a025244ecf2900221b8428f806701e6038426484c70b723c8477e8907113a3b5c0f3815910fe24b446a826722b9168e02286bb213612c42d385a3236d2276483851f01e6038424c84d11e4a3c8400886e100ce132426386471afe36042a585531e5e1b1444e8eef21fe426c34b82670dce234c78d48a789321b8c370851f00ce13242688f251afe3604263804504ce171445387cf2025241e28f80f301c212642688f25008a004437080670992131c3238f211dfa1b8c6bf8d8107020e3c8098f3304ce171444e8eef22ee1adc4538ed716be079c56288df8e961e1a453c4c90dc2131c32391770d6e0c2c2a587870c2643fc2578629168a176c59d489d81e6220608281b890fb147c0228d7f1b021a5c43e91b7096121f628f84990d2e1a6c84d85a71e6103ce28f826b00233bf478b80f30021126e24d914d0b1a454c798487b8bea0ffc46f892890db018410b9163222a445a0abc51f093200a40228f2502ab13440aa40f380c21264364821701e63c6c0ab8ed70aa63cbc17482490bc7229c471894912b2062639c86730dcd055e24c80610d92085c173886d049103ce13e851e8023147c77e8f1700c201a424c86c91e4203841c584c92252227c453889d114625bc471896d12ae219448f88cf10fa3ca40cb84d107960f24792834d008a21ec0c4815902ae3bbc0798005002208140fe85e30b1a12bc84d813d09fe1a2405b8027017a3b0a43dc87b0a3d03867948efd0a3e1264790819701c23c5c10b86c90716445c45388e3123e252483d86eb1e4a1a5c271909b0b1a179443dc5b90b760eec79940e18a3e099c070486f8fae3cc2070c6e11e523bf479081970932147c0348f1b01c2220426385b910d63ccc363838f239121ae370851f00d2131c2dc84991e421f3c80982e321d63c944358f291e42065c24c851f06163b5c48387d71e6216442f289191236245c4b7895712da23bc437887b23a2450477749079e423cd423a890691030384049851e9087470424c40e189323c847948efd032e147c07086c70b760e3c42189690792238c1a6888122c6055c77780f3008204ec2c685e5123624744ab892d128a259c82e40e19e423ca477e819701c22a22435d1491e5d038679984990a3e138c7928f291e423c6c77e819700d235fc5b887d71e62477c809809101c21b147978309061612dc2a781f9210903861718f290b22126434e848b04363bf40cb851f00d2437483d8eef128224fc4a291d912de25b44ab88ef10d6246c8a684950bca000c01b84ff029e3b0c0708ed701de039c864901d16a1477e24c869d07021bbc8eccf291dfa065c4694b719e423c6c7948f3508ea19b4243865f16e1474601d8154a1831adc8604887910e0ffc46fc93511bd47361a6813aa14f085c42582e9214d472e0e880b6a37313d429b50a9842e0ba485450698c9241a28c9c7030d29437601d907b1ff20552796d1731d4742943754b5f843643d40f84907828235fc76b81e7162a464c55d42558436095412691e08e5318c4394451f9d46126404284dd1e51096e4ba8906810b3a8c0428f1700b612640428f170d922d7c7948ea304b63bbc7968efd0b8e172c86e8f250a3e217e4a3892d10be44fe0d38082a1bb12640d391e69e5b021478b84990d921bb47518f29032a479212dcea31e52021478b84990d924732042d1d901090556245869d227d02165af85b91e52021478d8ea309323c840d5815500aa016c02c80571e2e3bf476b821b0dc2173417d8f3304b60e048ea896882ab3c847948ea3035612645af815521ba171c2e685cb1e661b1c8f38f2523ca147e02784991b0235fc37591510d2e1a6c7968f310b5612d4821851ea1bb126437190dd00ea0a2a86ecb5f09323ca47908ea31dfa46e479990dd0dba06ac0428f1b2396474436286c91e5e3c5c17e87cf04b5474624c91e723be3c928e5cea31e5245860d591e4a1bb1264371904f84360a2a0aacf291d4612645af8eef239e2184471894902aa17348e5415596be16e47948ea31e4206ac24c8eef239e215c4b6887b10be) (ReplayFast.packedGroup 6 0x164c24b511588ce107a884ca911e4a29f2880c061231143d61b785aca1d70e542dd886c9b0336045f650dd8dda432e4a190c591b642a632e85608ddf1bbc5f6414d829a21125b3c197071e16ec5b350a78ca23eea83bd00f20e325043765063a11a4176478904591b6157a377cfc30ddd40a64a386eca03b1a7412550178d361baa5a8c03716a1404e35391daa0031a744954fef808a1ac42584fe585ce05427edc1e7169d3f3621d8fac9f97117c0f84fc788ca07c27d7c34302053ea6588814f16813cd61a381029e6718c40ee4f318ce24232797d1b101b53cb61c58b069e5312c425786bb0b611bbe49f86ed8dde19c43764f258c8a07ca790c6b723713c6e2d58fc69e2f01a482a4efd89f2029a777c64f03e53b5e8e9884d11493b0e286908c9d7b3fe45b04d81a14a2d826bfcb610d3a00ec4a0900f23b52fb602f917e96e31b241244b618d3a1ba25afc6d9098d037e02f82e70492448406f4b518a1a420a4c0c7f50f221fca4bac6b7096125be27e802692db2c54594896b9076121a4b4c6451f75259e31581dc92cb20e424349638d321b9a4b0c64f08da3eea4adc17902fa11943278fba92b31c048d449578dc2131a4a4c65d1651056602e815882a71b240a9493b80be448a49ac06b224d24ce3649124925b016c88c492b8d9242a2494c6c90dd9249e3648f2c924b016c83b4923843640a2490c7fb1f51247e02b917e923b0e344b0491b80b646ea48cc05b22b519e60308678922f0854831490b8c5a3fba483c6311fc9089e10a8226844b0854112422b842a08aa0eac1c303a912562458494892f122c24b449d89161272481c3c11f9907be0e281ee848b085c1224249842e0922123c217048d24062348fda91d713448e840f991d603e2466c8eb119922264758888914f24d445348ff926a24ca47dc9351215238e49a890090c3238c43044f3925a13ca426c92d109921c6496887091ef256c47f484992d62122460c96b118121fe4ba887e90e725d443948ef92ea23ea469c98111a523164c088c491bb255c4b248db92c6240a447c963111d21964b78864908325b4420468192761a022fac92b0be9236649285f491ab249c2fa48d3924217d2453c9290be921fe49185f489e723dc27943ff91b60ffa43ac8dd07fd21ce46c83fe81f321d407c484990e603e2009c849002521064208012909b2134009468f8d1e1c9243ec1c7231d21de31590ca90df086c87a486b8432440240ec7f9218908a6352822890371fdc884481780723af2181c06d06051ee60e38fae8207072c081479b8ff21e6a151c21d05451c1e3fb88168b471fdc40d451f8fee20720edc1c703b507760e381dc83c7071c0f1423d843208f224dc7fb0e0d0d2e10f834a83e707240f941f9839207e20f8c1c903e1126621a8fca85c319343dc41f78dba2d82069c7f701a5055e03a901282a3085c8cd824881e7149c25840e1882610341da401182b6009a006c00d0a3e09ac0708f20801b126428f800d09c63c9434e8f2909923c5c36480110306437483d8eef128225bc47780e11e420b8400080f30495003678b80e11e423ca424c86c90022060c28f81510aa63cbc0068f2509a241ec86e89411dde25bc477827d05c23c6c00090a6801b060c28f886f001905460068ed702ae172c0a841579dae017c24c86c90a3e003403284c704fa07dc36c8f1b0ce63cbc17391a9232903868c880118932004400680e10dc22d8479986c70a3e0194794815709363c9426890dd233a3bba24dc011001a1b845b0851f00ca131c2e5826b09321b8c6bf8d810b461fc20abc499001a1b845b08f330d8e147c03284c71e52172c1358d7f1b0205ac809913d1e4a168c8a140e189323c5c3648011001a35fc28f8d8102ae171c2e58f2901c23c840d8886b1dae152c30988771e4a134486e83e91dde010407d849a90ef147c00681b1002221be03288d490d700440a8c05f0a3e054424c86c9042e09f478d82e722a903860068f2909323c5c364851f00ca038404a804500823c94777875989a24372070c00d1e52172c2e68d7f0a3e12646c087590b463c9426880e08eb30efc24c85e38dc61fc20abc1571e5107de28f800d00ca131c24c86c91dae09f402f8f1b226a46520abc0110a3e003403284c70db23cbc34183bb1e66126478b86c902ae13447928045096213d40fb8ed70aaa017c179864f0eb23c842f19172908719cc39c475983620f7c0bd41f78a3e00340328045077612643718d7f1b0215442d1809503621fc20abc0110a3e003403284c70db23cbc1dd8f3309321b240ab8ed700be429c78d827d224a3c820abc0110a3e003403284c70d060eec79984990d9215442a5815103ee3c841c68f2d0dd625044b788ef0eb2025402081571ddd1d66006851f035a03847778f25208a426a0fbc06503620f7c89341519afe147c24c8d810d361a7479885a31e49004628f800d00ca35fc0088f1704361b840a8804101f606b401384b721e243d432780e503ed126e7e7862f0275054628f8f2900223c5c37081510932138c79284c91dde164c8e888ef12de24642f285b921ba3ca47928eef0b26003428f84990d8e1b147998f2f04d647141d8875917da1e443ea42e1801a03ec28f804109321a74245849a8023132428f8f2909c63c9407084990d92054434e800d00ca35fc6c084b70022)))) (q (q (ReplayFast.packedGroup 6 0x22542a491b1116e184c06e809701323b3a04bc31d054a037404b913d0c6203220acc8a3022741241e64013800a3da478980131d9e00fc0898eeb00ba01a40ac8fa109d209bc82a80951e9a16e40c1828305ce3dd41c582452332228a0accf9b02b21b147d185431f26135c86e41599e26044c775805d1f36056412a8f4d056a132427184e71f0e3e4c34e90cb0dc909562dc80691dd600147b482e721b209245af88a11f863e8c4aa893f031105660348f1302263bac02e80131d9e00fc0028f691fd23d34173824911460dfc86c8095030609540c180051ed206cc7ba838b02b1436626491c29fd33c4c7cd82b5012609ac7ba8197096e2a3a15ac06902263bac0098ecf1e263e6c4ab826b0c8e3dd42e7857f1fd224fc4a291b120920ad41c0815705c6449a7f4c2611e721a7c01f907b0dd63e1c26b84af0a4e3e4a12ad1191df5044e0098ecf1e263e6c0898f3904aa3fa47a6826b04de3e8410d84c9013a018c01f84e31f0e479c3628fa323460c2c8c84fe98992044c79c84e309d23e1c7d086c923cd09567cd8f1300263b3c0898f39000a3da412a8f7504d60a0c7a68fa100c21a7c8fa892b23990956031803f012a3c4c0898f39000a3da47f488cf20923f0c4a2916d04aa3e841378f4d00c2091417491cc84ab0efc79c8063000a39fc371869f050e09548d190d91f4545b6031838107163d3413791a31f423e8c34f90d98d8a1b9a7f4c2b507023fa41c58fa104de3d327f4c3bf03063ce4031803f000a3da4371869f050e468c7d186c50dce250481b907d1df611cc1e683591f4a3c6c7c391df23cd0ad600288791ed1044e04e80631d0239fc13b826104f63dd47a68fa100c21b248c48fc3127e41ec7c386bf208e138c84d854b0aa240e4316916c80273c4c7cd80051ed2004c77582b5022609dc130827b1eea3d347d0806123120e2c451904910f311cc8bf411380c602a40028f691e720b6c01a82b115a2477c7c38045012a044c1f98f748227060c0228f39000a3da40898f1b1f4a11cc1ac83cd209a0892089c3bf1e723bec07a8357159608941bd88970d7621e4259858d022522063559089200e476a15acf9b0126132478980051ed20ad47a688811eea09dc1418f391f4200d4158869f0d9224ee81f891691030efc0cb838b07722a1215ac0a9000a24ec7b4401381523c4c7cd80051ed2026400982b503ca024c4408f4d127709ac1308f751e720b6c0cb82b114fd22060028f6912761b242748fa0856b004c049801301323c4c02e80a909c613a42738f871f423e4c29a848b006e14345a889b1157a2a2c47681431081004e0028f6901523c4c7cd801300d2025402180411e720b6c77d82b1031629fa154ca81150e00ce18d8a7e802700147b480d501523c4c7cd80131df601040d98f7508e6079c8e48abb1572121c4108033087211fc20682dc806700147b48f1303ce11cc55c88811e72035473e8033056a0aa486c8fe910d609ec7c384d11f414366222845d08b611845598ab7158e0bac1c290d9101947260f881f31e4a117c3258b15163a175c58d488181aa02a411082b105b600ce5678fcb1561004e0028f6901323c4c02e80a901ea00cc44081d104ee3ce416d82150562267405a88670025001600291e0a387138c8e14005800a3bec140827d04e63e847ba8f390d921a7c884d07d02a740dc4a086e6800b3e6c02080051e2606b40a94f2d84d23e820a9c0652392025426484e309d2099c7d091c31e9900167968f9323923bac0f3805d0082139c140826704fa09cc7d08f4d1eea3ce48c4838b02a61a7c44f8005049640dc268822b1f0e0d6478d8fa49e5b47c426b865d23923bac0f38191028244240d98f7504ce024c7968f4ca3d7193c24451df899647ca8e4c2811f42477c7c391c9099a47ca8e4d1df1f0e0a047d091ef23da47248f951df89c601141398f3905023e848f58ecf006a1a7c13e8f7504ce3d34031809523be3bec78d81ad1f4a3c4c1ac806104563f148c451df84fa3dd41408fa11f3609cc79c91ef20fa40dc4a091df23eb135c8f9c5451f2547b68f691f185023e828f7c6c923c147b68f58ecf04ce3d3436491ed1f262d44807894123bd47b6133827d04e63ce47a68f7500c6139c34f86c9012a47b477d903f20f947b60d68f1300c20e2c80e4f2d87723cb28f5c03f0a8a3e4c133827d04e63d3479c86c923d63e1c26691e6a3d747ac26b8f9aa3d71a7c3648f7500c61ba44a08945206e412483e8efb09c63c6c04a8fa5030606b41ac83c907163c4a8f4c123087e18c47d651e7807a1a7c3748941201e40dc846908909fe0a9489651e184ce3d328efc2731e72476634f86eaa3a31b245b051cd8aa63e8a8e4c03f1d7a3b3a8e1c0911f0e3e6c7758d811ed2017c34e86c904fa3dd480e87590dd60e2c77d89411e2606b4807903701f609cc8e0cf39237b00f48ed822b0b1a47326c0c6c91b0114ee463839a8a6b14d42fd853a892f00ec24b51bb8e421e1a8d1c30b0db6409a8cac02702da03c275ecebd16a1464601380f1068e463e23283b6a2ff065c1e5516387b211fa8aec45b090145561a08374a2a70a8434a51498c0218242aa51438206009a8a0c2eb0e7144f618e80dd054a025c066512b89fe1a12893c05d2345449622f8484a24716b409d51218c623f3288cc0f52255445e2859082892f) (ReplayFast.packedGroup 6 0xeb49008fa104da3dd490b855f0db63a0473f915f083e0c14382875b04c6193479c85a306b247ba8afc15d0702001475a8f2d1ed248047d081831dd6015c9118f87006201ec42e904904da3dd40c1915ea44710141a692011f4209b47ba807104361ac41318f3906b20d5c7d28efb009e16ac8b580271dfa12d28b5c04722d545fe8bf90e11e7145fe34b86bf0d7a45fc7c35221921e16f2900c0051d6a3bac02b9200a43f012c2575217800a3ad47758057242e48067cd92072052001475a807f010600bc0d592011e7148660159218a43b1a7c872521b8d7e014425a5219a05201fa90bc6fb1f41485645b831ea4131a7c90552038e0a0a8a796cf2d0abe3bac0028eb52412480c0028eb500ae097479c802f00fd484e0188080a413157c0028eb52052480e26d91cd8a863e4a814d12f205143b634f90eca07f1a7c362903f21c93cae7958fa38056015c03f455f8abe48240028eb5239a020a2afd2091f46157c9018fa0a4230144259520f928e44bc03f520d80561b14905cf2b00fd481e00292071d6948260028eb50abe3e84903c4dd1f35481627f908ca40744bc4a3884aa403097c7ba51dd85e62dc28ccc1ab0105464626f85a6a31b061c04051858d56004a854c6b109d6169a431c04f1e35169e02580f28abf218c8548f69000a3ad42a28f932322000402c805b1e263d348c68f9b09b2020c42c855f201e40dc7c391f10a8a3e4c0028eb51f36136410d806f23e6169c7678efb013a46128c8c8630a8a3e4c0028eb523ba3e8c8548f69000a3ad48c88efb005a466403d88571f86453c7a68859206e218c2af8f870b4e47c61318f388b4f001475a802d0d5608ac870835d23e1157e42d88db10b240dc2a28f9300de3a0473f86b109c241542a5855f09fe419c81c913d0dca3ce402585a71d9e3e9435490e4a323218c2a28f9300de001475a8e811cfe47fc8c88029005e00c40158f391f0e3b3c35984e1096640e482a85a90a421b928ffc00523ba3ad28c8d0a91ed23e8c43185451f2601bc0028eb500fe216442b885b201e3f0c45b88db229e3d3410d91ff1d9e02740239191004e03ec78951ffa3fe01340278f3923e63e1a8ffc55f09fe14347c386b1227946460a08fa321523da48a78f4d0436218c2a28f9300de1b5404e80472322409c013826301fa0d1c13691ff076e100420682d90abe13fc06851ff9d0239fc0ec90658a9641928a7c6cd229d46468548f6905c60c8423984791eea1fa47d34863a1523da47d180051d6a3bac8c88f7510c63f0c8fe826d1e9946ce2af88db10b5218e8c88f752366001475a90a91ed2015c42b886300fe01ec8ff8ecf013248048cc8efaa40347fc76784c9000a3ad490091a31f0d48068d986b1009e09e42588f3909fe0ac405c51ff8992001475a91991df6011c8fd8f871f36136435891fea3f700148d18eb4a367001475a802f04f23ce28c8c0051d6a42a47b48fa323223b3c8fd8029000600bc0188f391f0e1acc7cd81ab2366215c04184c909b247fe0798f92a367001475a82eb00ae46ca8fec6cd123147d61ac91f4a3f742a47b48fa305d6001475a80572312216c45b9158a323001475a90a91ed23e8c1758057005602648c89189800a3ad48c4807aa3f313fc8fbc6ab21194706366802b238147d6354822aa3e71aac76151f19f4a1f9c7ba51ef8fc63e928f6c4f7093547861a083b6a09b41341e451cd834e3e6a854c27f1eea47347d182691e9a1b340028eb500b609d479c90a923c2092417985451dd547860028eb5005e42f28efd12f00f542a60028eb51f2642a48eec4d91f3542a61348f4d000a3ad402d82751e7200bc13f8f751f264734040885b11b642a47cd51cd800a069475a51c98fce3e928e1c6cd00b64706179807f216209228d1c4d31f354666002916d1d6946468d98856a31b001475a826d1eea46260d58f9aa2ff47747d2516d83423e6a89ec4e10961449e0f38b92a2333fec84650d980be4362872c03505624222870c03b06ae08aa86ec0610716474a86cc0991fc9432e11590aba0761bb2852c31f21561bb27f4c5f70b9d25b60af81029173456c852907a8dcb15fc87245cb807a1aac009835706ff23d4427822a82b311cc0d482128227074454c40138b26476a002cf9b000a3da40098029008a010c020803f1f0e3ce477d8ecf0b260ac435588812112132c8ef88951f263bac45b85431f46025e175831e8027004c7cd80971dd601940ac8f4d0226132427184e909ce3e1c7d08f930d3a1b243748ebd12823b3c807809d23ce23ac79c8efb04323ef2089c1591e9a01940028f69012a060c0d681b11df63dd4239837f1f4209ec79c855306ae3e8c1748321022622e21bfc0051ed2019404a81b11eea11cc8f984d70cba25b20acc00502b215141378f931f42154c26b87871655056610d80650992138c27484e71f0e3e847c986ed1282403c4758b511df64384767409780263e6c06a80970992138c2748f871f421a7486c8f4d0dda2504807903711d63bec0d680fb04c2470204bc065000a3da404a8183035a06c477d8f7508e6025c7d081591e9a098479c82b586ae41f412ad04d0799056602f82e70d92463204bc0051ed2019404a81b11eea11cc0d68efb03063a0473f826f20aa09ec7a685c70b963ce402f82e706ae00e40ac915b0ce21b341158fa31122)) (q (ReplayFast.packedGroup 6 0x3ad47ba81a508e20c14775805703a63e1c018807f10ba412442d888f10b2403c7cd838923b60f2c15c81cf04260ffe32e918887130c140028eb51dd6015c0e98f87006201fc42b8fc300fa3d3433886ab0d3a456c79c8fa104ea3da215cc07d1e9a0e0c1c481d31f0e163c2c68305000a3ad47758057006201fc42e904910b240dc24580b5020a085c73e83cd069a04f402680471e723b3c84482ab057202641ff884910890c7611583731e710c267ba807d1e9a3bac78983b903e20e2c0f38ab6860b157c0028eb503a63e1c26791cc85e3052c42241d383a63e6a111c69f005e1b2402b885910ae40dc7e189170456247c5b891d3067a10ac17682f111ae22a416041d383a63b3c1828fa121523e4c8ff8222860b001475a84dd0447088c002913f1d69088e03e8f4d000a3ad4775805710ae44bc7e1894706123e8436484dd123e088c8e98f6922d60c147ba430983a63b3c05a804f0abe3a0473f86b109c244f425985210a9e43fa111d12f128e01f47a680051d6a1b2426e86ea83a702d4027807d1e9a3bac0028eb503a63e8436482231e363e9434d8f9b09ba3caa111c07d1e9a001475a81d31f421b2477584c91f46215c7e1805723a644bc4a3830504463dd2182c07d1e9a1b2405a804f07163c4c37580fb0d2e1a7c34d8f391f4a0dcc2d5823d24363ec409e422380fa3d340028eb51dd6074c7d086c91f46215c7e1891922da3da20e9c6b1016a013c89e84f5016a1ac402784e1096616a489e855f0152150c29b4109805a134c00940db902a11ba05acefb000a3ad41828f75033e01f47a6802d1dd6015c05a847101b60c847c9807b10b2215c8078fc30446456c7b483091f420a2c0848f8716a2074c7674309800a3ad40168057033e01ec42e904904ea0c2479c42239dd6001475a80571df600b41828f75033e0c847c9807b10b2403c3388f9b09b2088c0848fa1000a3ad477d83051eea067c27081bf151104260028eb51df600b41828f751dd6015c0cf807b10ba412442c903701b602d4238907d1e720144084886a86130d5c1e641d390b240dc80780051d6a00b40e986970d6645fc26a8fa083a7012442e904908e2001475a819f047a04261a683cc81b70a9405a84711df6001475a83051eea067c03e8f4d005a3bac02b807b10b622dc06d80f79ed20b9c18e40db866202d677d80051d6a0c147ba819f00fa3d340168eeb00ae0c24338867706423e4c03d885910ae44bc81b8fc3128e456c12491d31ed20b8c17682f10706036c19c82a5016a089479c40db8abe001475a87691f42136c37640b5800a3ad477d802d00fa3d341828f751dd6015c0cf807b10ba40cc42b91b110b2219410b8e7d054a0b347678099017202d442284ff0a1a140c28781d301ee04247c388e1207217d426480db0c7618dc2f08f9a844b0d5c1124309861246267c983218a86157a184cefb000a3ad41828f75033e01f47a6802d1dd6015c2af807b10ae216c8978fc3116e251c8c483211ed21da41848fa0864301f47a68eeb0abe2fb41738fa106421d9423a8fa6a313001475a8efb005a0c147ba8eeb00ae067c03d8859201e46247d08f9b09b2004c7c384e11655468e19c8275054a422479c5189800a3ad477d802d00fa3d341828f751dd6015c0cf807b225e251c184c6c909b61baa182cefb060a3e841848f6900fa3d3436480051d6a00b47758057240e01fc8b6d12f128e1bac8b5c69f04e23ce2796c6bf24210c2603e8f4d000a3ad40168eeb00ae2fb4452912f22da01ea182c0051d6a45b40028eb504f23ce40168eeb00ae04e48e4422380263e1a09cc6a906ba01ec449822a80fb48047d0830500fa48047d080051d6a3bac7968f6900ae468c79c802f2312216442d900f111e0c2478981930446485c7c3834d06ae1aac77d83a922d604e2184c0051d6a069418451bd8d5646f2184d1a31e723bac2af86db1e5a3da49008fa1242e0d5c77d80fb00e2001475a802f00ae462442c903723ea3e9442e904900fa1f8c7d391bf0702409c812817d061247c63258fbaa34748041318fa080fb48047d08eeb1e5a3da40c1807d1f0e09b47ba91f104471ac490b835706b23bec7d285ab009e1384259407da4023e840028eb51dd6015c03e8fa5060a001475a80312312216481b91f523e101f60c192011f423bac7968f690fce3dd41318f39242e001475a80311dd6015c7968f69030648047d091fb00fa216481b82631e721aac87282231d9d45ae0e781e708e6083a111d2011f42088c35591f084470d340028eb500623bac02b818324023e848fd807d10b6223c42c9037201e476c846858d09fe3e6c0098efb008e098c79c9089054a088c8a5813c8753001475a80310b1a468c8ed42239e5a3da49008fa104463c4c0c18eeb039e079c1078473060b09b47ba4223830648047d080051d6a3bac7968f690abe1b6c10d80571d0239fc038826d1eea0ea4813826305c60c241828f39005e01ec42c885b201e40dc45b91f51f4a1abc90b834d06ae3bec07d8f9b08e60c7411182b11d9e488c7c384d323b616348b5841f0f2b1e541a55223808e16ac01384b5017a04f290bc0051d6a00bc02b807b10b240dc8fa8fa510ba41243f18fa723df11d41e643a9a4023e841368f7503063bac1c083a923e2001475a8057005e01ec8afc85d075b41241e443a98752) (q (ReplayFast.packedGroup 6 0x206a836c6171f0a41b293cc293058148a63a49278a1b72aec886922921b615b4595527d824a16ba93dc169037949e6235851ea4ef18ac7e9526f930a203a914caa303fa2c5241ac461106a498241ec83d24514436937910ca4eb02a40ed5273824606fa938c3ed12c949be1f68965165549b608a926b8b0e040a4b2c33712c93fd622e8ff4a4d320ec424526788ba499a768c0b31da1499e21d926587e24992924c3f12491499641d8482a4c718ac41a925aa4c310dc1f18482a4bf07dc4ab83b4a46348c44bb525d88b218f4408525b8c8619a292cc4fd014d495e09181da911310c440a87a1111225f4922525588b611fa929c7970b1540961d18071204922a646b88a9057d44368868b2aa4a30f94241524f8f92168a886cabb221a080c544510d965220e455d8a8903f64434551435386a607527f9cff306bd4436315910ca49b20bc80a524b820a076a924c43b0905491e22e832f090949163898623100d490e321882d0cd14906311906ca47f18ac8bf523d89ea14c291dc3fd054e0d7a91cc33d246f1e848d152358df60a3a919c3e7037d48c6484859ca45f095c879484d909a1a0238cc71f0e321a52916c44d101d48ae41b92298ada19b28b1c45b22c525ae1f8896a9eeb20e47ba5227885e1e8440152258bce17021ebc3d708fd488e116834306e9467e19a919ea42f08b41ba521186820de2903c8d3121214062808598a4031adc25951ff9fbe200a8fdc2051651473612983b296ef0fcc5bb45e18bc2145286ad0d5101d472631587b91f5a011c05d8115004d468e2178f131005462635d84b0a2ff19042b68666a2db160c0814f938c563e4a8b5c0870379452e21c83f1090541360918378969f08b41bb432788720c9c5a75013866a400e41c8fdb87e2121a7dec3f10662121a7dac12b06f13e9e043828e9f4b162c1844fa18c563e6e41d8f938c8219a27a6c62b1e993e1e41c84849f0b25ec47f86609f0320ec3374f7587ca121a7b4c461105e12127a6c83d22193ce63228fc89e57441415f4f1b91620bda78bc45b07b6120a789cff306c13bee1be8eeb88260b62767c1311f593ad67f68802914f229c4c44e819212166273ec4930ba63e025a7c45d090925d63158fcc91c71edc407488f907619da43ac33d11ad212631f8668902b10ac30e80b30ed304440ea46778c4e19a22f3c91313111786471897a8b53013c4ba459788b60f3c7da455f849a0c32295c62b03c10f6622d83d90905148635590e48a1f068c2c9803b2006476a281c4e91e2d0ffe8fa835920990ee635786b11f090ea602b807a8713067c87083219126020a18ec03d23ea401c8a64309808e04f40e381d90c250c16358917685f301ac7de42b9a15e4392109c6710491001600285530abd084634f802f10b2215c81b8fc3122e08ac5b8820f88560a4c0ac41d3805e42bc90e41598d92016c5b891d3067a055622782f9116221d207bc031035614ac8a640db805a473c8568154816b165c809407d8d921baa002c305000a3ad4775805703a63e1c018807f225e251c03e80b516c23e8205ac0051d6a3bac02b830503a63e1c018807f016a216480780da80fb02d418280051d6a3bac02b81d31f0e00c403f8859201e01f47a686c91f42036e0028eb500621f9c10740b5860a001475a8eeb00ae074c7c3803100fe215c7e18859206e01f47a6855f01ee02d41c091d3048a19c436482e305ce0ae205ac0db042602d42878fbb0c9e143a05ac21303063e6c18280051d6a3bac02b81d31f0e00c403f885b111e2164807914d1f4a0e2405a80fb07520c740ac885d20660c840398f930cba08442f381e50b72060217fc6c920f50ae67b48fa10ed2468a109c005037a3dd403e8f4d1e260e2c0028eb50326036c77581f11fb5036e7ba80051d6a3bac03e8f4d01b6069415c82131e260e2c0f38eef169d084e06d80051d6a3dd40d282b9016a03ec1828eeb00ae074c7c3803100fe21748198073042605f215cc0051d6a3dd40d280db060a3bac02b81d31f0e00c403f885d206602d403e83b908ca03ec039817904273e6c2dc83ff0bcd036e00281bd030603dc7ba8305000a3ad4775805703a63e1c018807f10b6223c42c900f016a01f47a680fb1f3645347d28389063a0ea41ff81590426084423b81e51f4e036c1c0901d0fc63e820acc0b5039e140c09e40db8abe084c0ac84771ed23e9c17f80da81ef3dd418280051d6a3bac02b81d31f0e00c403f885b111e11c40d282b9088a03dc0e783090425143e05a80fb00e605da07bc0051d6a0c14775805703a63e1c018807f10b2403c07b820f9f4a45347cd40f788e20c140028eb51dd6015c0e98f87006201fc42d88b7016a01f47a6831d041e3ce402686bd047a0a9419880f6841f0c7418280051d6a3bac02b81d31f0e00c403f8859201e0e248ed908d0c3a02d41d481a510b6223c81b8e7d211208ac215834f0a1e083c109863703ce3c4c07d813d1f36011c2c78ecf0a0e0aac43d450f854a0c740028eb503a63e1c01883051dd6015c03f8859201e0e2484684ff016a0ea428180b3027a452c767431d87120c140028eb51dd6015c0e98f87006201fc42c9037016a0d3418e4503800a3ad40e98f8700620c14775805700fe2164807908d206e02d402680471e723b3c059908886130ffc7cd42b9816a0c2407d8141000a) (ReplayFast.packedGroup 6 0xa41c08b5510b2217443290490172144c6bd804f1a1a1e341e491bf06b6366c3f18d929297098c1368d769177101c20c82dd0c2217fc29b800d0fa3144456940d78832035c17192bb080e0b743e880291176252c6268045008632ac95a8c9b0d46253a5d5d0371169252e15b831f116a252c81b91af04522e9e5d38051008a31725d3cc6d008635ea45dc6110bfe32fc64182b7008a14e4713851315a51f4620c840f01ae0c3c18982e3257600a445d92b50fa21a944a7d0891243485444a48bb8832103c06b830f06264aec02681cd0396411c1718029039224845d38bab129e0adc18f88b51176252c89791af00f634840c18187033e35446f88bb3874644725d5c1cd0396411c5d5807e974f0b8c65f8e27056e098c73484d5214924860e681cb208e24845d380831757216442d900f116e0c7c15b8cab192a1a8c0848cb2974f07340e59047174e097c5d5819f035634a25d5c701194e37c415b851320192e9e69a819f04be381a490c00b1242253a5c5c5451c89253e65584cf0a8a32ba490c2b7063e22d443280b90a8a4b0a3e8c029256a326c6c7831f116a22ec4a58865225e46bc6bd804f1a1a1e3403d800b017214443e8478d839607240c1819f030e35dc6a186d7874605da06bd2bb080e106416e894f256a035c5c5878d18ba1b5c8518d6e8daf253c5c5878d0dae3174203841905ba4aec06b92b50dc2409c490826d1aee2d5442d88b708e60c8a5aacb55126e020a5aad2b5005218442ff84c9126e0ea403d8cd500b2350c2a2895702d614dc006851116a924de0d58d82924300a462e828f1b0e0e8c6a18059124201fc03d84d5030e35ec0278d0c92431a64380885910b6252c45b8715012e144466a87d18a8a00323c6c6d7080e106416e92bb129e035c95a8229112a253445b8097235e07340e48bab256a4aec02781cd039203c4203841905ba071c0898cce8daf2e2c203841905ba4aec4a780d7256a17fc30386110c1a24840148c9b189a1a9484488911f861b5c64f805b229d1b5e3808c9b0d4a00a48448895129a1c5481b8941113244bc44892c9196e1b5c1369027194e1e3496185451966324c0d583a88f1b329c64d82150036101c20a804f0d6232541ba869506ae1e345078ba7126e1b2c3998cc70fa22eca964c6c50dd213746594b8b880e106416e92bb129e035c95a8b8b19361a940149089112a22dc966809719252e2e2ff86112576011429c840708320b744a780d7256a07340e48b8b045222544a688b7235e025c5d5c0f119c92e2e02281cd039235ec2898bab05d603c466a40d7a56a363c3528cbf005218442ff8229112a2264433912f11e6035c022804f190634d495985371c8a14445c552b38c22181c2ff860d03320ea49644b8b838e4aca06bccbf005218440e385ff039214e4713851317562e045c5908d093a035c6418041011a34d40868b5481af184430385ff0c1a133c05c8e4501ae4b262a2903c929f4aec203841905ba18440e581c70bfe0734823804d0a72253c7138cbf1a6a144c15b92b383a22e024a7c5ff0c2207340e590470a724aec203841905ba013402181cd0396411c014823325660adc4a78c6d1a424b246d290a385d21b3402d831f21460922964c1cd0396411c12f82631be2387c0cf86c5257a47968f29150a57b137470d494f856e071c28986a3235e2eac5c08baf129e0ba4479908d093a04446888c5504c6135469652b38e02010c0e681cb208e00a46558c4d0d464af464f8263196e135436292b322a232bc4a0900f222d4af617486cd00b646a68d48248a5774b1c95e840708320b740e5840f039a4b2496892bb061d4b4695a92b7259a072c0e692bb259d4ad696892b519754b4615882b71b154b3e96782eb05ce36e2967c6110c0e17fc3068cd905d240f2966c1cd039203c2964d2bd080e106416e81cb081e07340e48ddd194637846b982bb004e086c1878d9f256e0bcc0788cdca57b101c20c82dd0396073495e8ddd19464b1c6b982bb1336009a963c1cb039a4b0295ec1cb039a4af4960c219004d4af6207840708320b7495e8553061a4b040e581cd25924b1c01352cb9b4a0b9c67252c9993e324c64d82e705664ada963c40708320b7496082b713354b16858807ea5874b0c288850b19554b0e65785131c294b06203841905ba072c0e68027197608646c582b113354afe17180f0a57b072c0e692bb8436009a95cc153122d4ade0e581cd1416009a95ac2b319354ace0e681cb208e32ac0148043009a313464a84d50dd2251c89792b3033e097c65352b38752151464952b18e2e1c7434a52af8d6e1ad42d652ad8c961f3c0ba85cea557087410d830c814b18bc052809d0c2610240f052a98416083453d52a782de05cc01352a58afe16ba951c37325114a8614f8312a53f1194325817509113096319863518494a76232816303e14a6e325816503e54a66325816509114a5e05e8026a52b11940b881f0a527030c0f152918c12180c2e751838ace460a5d0c6350c6e2e82947caa103fe2ae28b8c76122e147ee30f87a1100e4274886c57b0baa167286dd10d1576436c8fd8b14a51b19342d1528b82460dea93cc425063649e2944c6bd04794a1e37d87f2a50b0f741298284862b1f1c32485a286230c542068310a507191c0af85cea503049443e5257887e495a93fc82b0f8e))))) (q (q (q (ReplayFast.packedGroup 6 0x72c0e68091004d050e1f98dd501ae376403c81cb0392050c0bc817707020e8c1d38d9f1bd226348518e07049634e402d894118ca403c75e498d839242b40c5c4b721b5050e6ea81cb039a352c806818b0286009c10d8d9e8317072c2ff860d039a373409a8d170b5e164c0c589d5004d04d60e581c70bfe183409b90f50269050e6a580d71bb21b2403c8dd5201a42b465184190396101c0e69047004e0b5c6b980350286263c0ca84e318c9050e0308217038e07244e9898d13da284c4fc80ab0286051476b50ad8992134426b8dcd1ba2409635b8bc4a01b352c6ea80d71bb240346cf9025214713742688c65212b01146e650258d92381c3758941128e403c8978ebd18ca0654041500d84d637640148d4b0c0e183463284dd032a40346e690251bd2173c2dd8a8ea04b020c42c900f229a1f6c6f2500d80b21374703802900a2013c6b98d17239e21648979037128e08ac1ae8de51a721f6c6f44ebd808a01046e688eb1a2d381e34e869f1b9a01446b94d398d8e1baa663c051009e35cc83e8d168d27072c0e68692978b14942584baf899a3af206bc1cb039a035c5d78026977f06ac0404baf80f20864203841905ae1a4435686fb0e492e160e581cd0d1924b63ae90948d171a2c39540d781ae373401480790d5a10642038dd5125a1d743818b8518ca010c02082d71ae6345c39386ab0b2613fc24e88f5109e0a0c8708dc8970b24b403c86ad0e061d7406b854300ee37546e68ca31ba2422c5df8b84925b375406b8dcd19462ebc63284d3125a37442868bbf1a2e06844a58496977f134c01481c9009a35cc8f988f510c2020c03f81830356065402d8dc91a9640946cf492d81ae37346ea8baf18ca134c01480790832101c3b9892d009a0b5c6b986ab177e2164807912b21192efe89f8dd4925b035c6e68dd5175e31942698de10052345c02981a10106216480781090ce2098c6cf892d05e6151466e4baf9baa035c6e685ff0c1a010468b85af0b2609bc6f08419081e367c18792cd19ba0bcc5744b8580a608bc39340d780f21064203805105ae13840228c6501ae1dcc5aac5250d09035e6ea8dd109b21d9a03cd2bb00f2377465180d71b9a013c68b804518ca01446b980291baa06845aa84d91ba2151466e805704522e06449807a96ab0114632804f1a2e37540d080511ae60c86190822881af01e46518ddd25761a8c06b82bb1ae6010c0268c651a2e375426981a10212252e8ea88f481af17fc30884910a7201e46518ddd0a264aec203841905ba035c026894b04662eba4a5cd17038e2e04248894a81af17fc30884910a7201e46518ddd0a264aec014840708320b7406b8c651ae6144c3518229113223cc846811389a6375206bc1c7170201040e88d1680f34aec203841905ba035c65d807918fe010c95a811290cb14345694113808234c40e381128ecf072486d41078a8a33d203cc0d7080e106416e92bb020e388c65d802900f2362c02687671cca135443285531cea1b1475e85b490cb035c203841905ba4aec0838e23005232ec03c8d8b009a1d9c73284d51a6233d402b80db1ca91d9e71187670ffb134c72a47679a621ff442c900f1a62388c0e385ff0c1a39542d784970b26143472084e5177e02cc5c2407990ca148444c88f3225e22448d880791f4647cc3b34079899e01e472085430a8a39d467a894f81320bac06e48658a42226489780830752133c3b3410780520144022804f256a362c63f8d31020e1ff63fe8e54830f01640c3807a8ffb068404183a909b21d9e67a85b58a8a3902083ccbb10b240dc844921d044a1aa47328e030fce39e206bd2bb080e106416e80d7020e1d9c2ff80450c2214e42da8045056e150c9618ad28ecf101c20c82dd2576035c08385b50a861d9a05cc09901711d9e15b840708320b7430885ff0a6e1f4463845b58c2217fc62680450086010429c92b50a864b0c64a8cab0bfe183465985af0b262f12083c0d7020e4aec01481cb039a150c65785b5208e32ac96186a3099e418a2dac10701ae4aec014840708320b740e392b519361a942da8895113222dc89783230aa6324c1d48207153116d695a90891935041e06b85430b6a0adc06b92bb0052101c20c82dd0c2217fc29b87fd0a224b0c71e8051001a085490e8891113244bc2a98ce900ae041c1d445b581ae4aec2da88650c2217fc29b86a521ca2264897889510ce224410a82b70052101c20c82dd0ece01ec083c029038e2b4c54c899d0a224b0c056804f1082041c69247678016015c05c85110ecd21962a180d68ffb0adc203841905ba18442ff853715a51d9e2a98ce88b6b035c15b92bb0052101c20c82dd0c22072c2ff81cd10ca1ff4823804d046609e429c85b50ece144c6f88da51a42067c02d807b10ae3f0c8b987d91c5d252e2ff860d12951d9e0e38b81175e17fc3068767129704442d78bc48ecf348437f8bbd09a634a22dac5ff0c2214e40e3860d0b6a1d9c5d78b81178a1e840888d388ecf144c9618df11c5634843b3835b17611ff603b82850fce364c3fe87e91b3524de84688bba15a01fa432c94b01ae0adc95d80290bfe1834131855319aa22ec4a78099126e216443280b909fe144c6bd804f0d6213ac83390b50f4a16c24a7c94b01ae1b4495d840708320b7466a8099129e1d448134937805224dc1d4494f856e) (ReplayFast.packedGroup 6 0x14c2d4810d2146422a4a7c0530b5218440e585ff039a2ea44a790470a6604324a7c0790b522ea43ae870300a61ab43088419080e17fc16b894f0a661c9a5d4c2b918c2014c62685a901ae10640e58407081e07341878c8305d22f6c82384e105ae31741588ba897b731c462686110bfe14cc636850d17b61bf45f1492d8d5a105430687030d2a1f9c3f0879a8573035c02985a900f21ab430885ff0572327c02d900d198e14cc84a807f10ae3f0c8a7892d197d331e80682b9193e016c06b81cb039a411c8518cc7197e01fc858914ea01b0ae40298e85995e136465942b980a60ae42d4900d21463a1472284d91cb1428e2038419039a072c82382d70b52035c03c840f0eba154c186828507de3f3a742c419039a014c3088607081e07243978e84a01b014c30884190c0e103c2ff81cd039214cc0868e85861e03c42aa45619b52133c6d2449780b642f48a7410d80f21ab420c81cb080e0734381875d0e4e043416b42b981ae014c2d480790d5a18442ff82b90a6624b401581cb039a158410c8027009a3a1402d807f10b2215c8078fc3229e39147138d350a1a125c72c4e858ac207340e58219004e01346d48da51a2214348d98c2f81061cd60d08dac8ac300ac2b08da91b4a35bc339c521200e47ca2b0c02b00b601fc42c8857206e3f0c8a78d8f0a42389a15cc0d700a616a403c84190396101c303840f039a411c27082d7129e0ae402d80591b7235bc6a382b103ee2f0440f8dc10ee22f0c4058dc4857307340e59047005601fc42b885b12a222dc46d8c2f1b5236e46b782b1057215841918bc10ce619c43b88735104e3712617c02b00fe215c7e181cd0396411c8a78d8f05721aa414287e71d09253e270875d165516a6029809701ae072c0e68cb718f638f46d8900d0b5239a402d802b0a1a133c03f885910ae403c7e1908d0ce2246461745a980b600ac0e581cd05d2453c45088a5116e44bc18f807f0562133c6c390471c3d014e04b80d70a8616a465b8e6918f6014c8518db100b6453c450911f129d428e73481cb039a086c013804f009a387c6c38521112246c44a7c94f0a8a33c24a7c057129d014e04b85a901ae32dc2a18e690832072c203840f039a15141898cf105d6014c82382d71b0e3f961588ac880a7035c04b85a918f6150c2a28cb719e2026473482eb00ae34b401581cb039a3f946d8821b004e014c12f80dd1bfe447c0cf885b07513f9604c80570d9a3f92806ce1f208e0a222d4c419080e16a48065095805600c4655500d8a861064207900d205f1514189500da01a101c20790cca01b01e43b980d71f9f2bbc58f831b15b53b5e02f8fe49d7b31a4203840f191e120423a8bd897970d6c5e54e0787aa0de26a1cfc50491331e017802b193530be2a98cf09757013495145a985ae07340e5810d843240ba05cc6ff0ecd025e04b854300f2025c381810d01ae10640e58407039a2eac35b904705ae16a46268c5d056200d490e889510ce154c62880b909fe1caa2d4cb830219025e08681cb039a16a404b904717572eac26a84db1c292eae63884cd18d9025e2d4810d01ae07340e48b83189a320c62e82b1243a225445b8097063e4afc6284b8389ba136c71c45a9821a132406b8079170630bc26e84d5196600ac5d58d8f1c4e487429285a9113234d489792b2975715146c18ced056248745d58096985f2e0c06b8c4d19063174362869f02a648725c1c10d01ae10642078b83189a320c2a28c5106260bac57781cd0396086401381c70ace2a6c573822f01662b225c1c1cd0396411c4f6c4d52579043608689ec8daf39648998e1a85ff015c676410d8a860bfc65986110bfe07340e586d7208e14cc08682ff0dc638e470d84ef0a1a30ba36bc0d70dae0bfc6a182ff1b05043636b80d705fe331c65986e30c22072c0e385ff0c1a073471c8d431b06086482380271c3614cc277804d16a214342d78d2911ea2e0c616810d23a9350e0e9903f00ae39642a98cec998f01e43b089ed81ae1b5c17f81cb039a32cc72c86c5207e360c10c9047004e386c0268b611a52251c897819901051b5e63b82ff81ae072c0e682ff0dae3134636904713da317236bc0d70dae32ac376802b1282251c81b912f243a020c03f8d7b0356016c6f8825f1b491b5e06b81cb038e073482386d719361a7c01786ed1282251c81b912f0456020c1a68183032a068464c8c9513f3013c7e746d793da07340e59047205200ac0e581c9010601fc0c181ab032a016c6bb8d430dae35ba4f6d0ab24390bfe06b9029227e0bfc6268c6913da1b0c36386c9191631841d2902704be0b8c62e82b1214927b601b869d0396071c375875912823154807903723b64534290858d190e31741b7804d02790bfe34e81cb038e0bfc37587591282251c8079037225e46646268c55006e14848ed914d18ba1634643804d131b0dcc09e42ffa0e21b240e581cd201e40dc47586ed128e44bc8cc8c4d18c23154290821b18ba013401341438e0642d206bc0791946035c6ec8dd5028637244c68c65005613740d5808310b244bc8079037128e27b46e6869d229a0bfc83d8d391bca367c36186c51bd21ad43c8821b232637824f6c1cb039a411c6638d73004e1a7c10d86eb0d92367a4c6c0d7028626344e9c21904360a1a4c6c98d01ae37646ea80790ece134484a90ac931b)) (q (ReplayFast.packedGroup 6 0x3e8c6c58e6510b21a7c8079037045647cc8fa907d069a388c73c8d31009e16ac09e415184ca03d64208fa32162026402b8db502a2358410b802b1f46216442b912f201e40dc06c894705ce377462691d3225219fc3678e65108a001407a87e11a62380c1dc82751b150ee62ab86110bfe02a429b91f323ea388c1dc804f227931361c58243072a380c00287e11cca09c48ec8d8a82a336d4015805710823e8c42c8857201e31347e191d307020542626c6710d921b3c7328e7f03ee13847618e229083136472a415183960724039818b0301052e17986cd02a1036610b91b11f86092412280d90cfe052c4204bc589b61b249044a2785ce2b9a4f2c1cd0392018c0784693838e072434981c70392289a490cac303f62aaa45acdd11c8a453c6d448b38c4a10d44024761831a125a349c693152e08145554693841607f456144798c22181c2aa42a99242487206bc2e9235a453a048c053012201bc628409180a601cc62c8c6500ea3184173840f01aa10641868090812f40e429282dc812307240f38ab280a7014c04b80930122072c0e381cd0392009c4cb899303f6263a04bc0790832101c154809705ae08c4117871b04322e143498694812f014c0e581cd116a0aa402987611166279406b82b1178a014c23c8096978b151404b44798392436c20c840f1b0613446c3826f205a02ac23c49e58396071c0e681c913362ac454c802703f6023453f48b381ae01e4029809709da071c0e48c4d0aca2ac454c81ff15b1148601e86ab1d0a14823b0c761012e1064207902f0a86025a3b0c07900a6025c06b8407081e4b34649847905d60b9c65f8c9f0ec209ac393c47f1f9d11e60e581c7039a072454d8ab3133e07ec013808d15010aa603c8053012e035c20c8407038e072439380430082023416b82a922e211e496688b3197e324c1758a81153607ec55948b3838e072445982b11562279453f48b3838e363c66a8d0d05d6074454d4479812e01e4203841900a61c9c02182d7055245c4207902e8553025c03c88b30ec21dd420a840700a61c9c02180410d6a0df420c82d7011a035c20784850a8a40b41548c9b192a330c65f8c9306ba0bac56f42a985520ac46cd8d8f19aa11e41758ae2944f4a3c58e42a9838e07241548ab113cb07ec54c48b380f2101c20c80530e4e010c5d4486589a2436a393c1cb039a1c9c34480268e4f072c0e6802700f2014c04b84ed01ae106420381c7081e086410d869105ae1c9c8b88773061e4b3496792b7144a27945138c4d016632dc2688cb289db1adc02284ed1789025e02980970436219406b84190396101c0e6826b04c20b5c7378027001a37d42038415008234941ba88b290cb18442ff8053012e086c806853301ae10640e58407038e10540e68cab04de09ac13082d7004e0104048808d06ea2c8c43284cd189a348454c8a7f02162b2a432ce1f1b0e0ac44324e85a00e4232655c053012e086c8068cab039209bc65b84cd1d0a024486d4e85839607340134e6f995e0ac40064c4d989a32aa5f1c3e1021b05ac4a740b9821e47ea04bc419081e07340e4809701720c3c07840b98aa6025e203841917c60b5c086805301ae01e47428097259e02e405582b110e2487444c88f31cde2d449654e6f93364032438ccf105ce36c2055cd6f05ce335204bc0d71d0a103c20c830d080e2f8c16b80790c22071c3038e6f0d121a4450589e5056202ac6b78cd500be155406e8871114a025c6b78bed1b0d39be08680d71d0a103c20c830d080e2f8c16b805300f218442ff900d0a6639bc7f28ac9056235ec2668d869fcb18443038fe4a01b072c0e68045004d39be7428419080e2f8c16b80530c22072c0e385ff039a14cc73780269fcb465c2aa4e858832101c5f182d7021a014c06b80790c22072c30385ff039a327c64985551fca009c022853319563a148cb8d81196d3f962078419061a035c64f8c9305ce267a742c6110bfe14cc6559197099a32da737c09116472c8c55180b315a1331e348872a989b0ac46bd4be380a6072c0e688b58432010c013410d821a16a620c840f039a072407882258aa60c3a086cda9195e014c06b84190396101c20781cd061a33a4173899f004e010c16b8fe5001902e63568703012f1d74392405380a6025c06b81cb039a043410d8027005202e465b8c7b1c7a16a4823804f1b0e34b415886731ca20684041885910b640dc45b8225063e37fc171815707020e8c1d28d5d1cde16ec8d0467389b239422d4c0d7012e014c05c8c7b021a387c0e681cb0436009c0148cb71c7a0ae46c3804d1a5a1434267825f1bfe067c45a42b9899e19ca05cc2b90172014c2d48bdb97b6386c2678e3897b7134c26c8e1497530b5c3424ba79be206ac70d494f8f9e0eda45ad1b301050ae627082b90ecd0c8e69481ab1a350ae606b805300f204342038419039a072c82382d705723a140e681cb0436009c0279047080e1054191800d1a4a0ac413683751bea22ce1ab8aca864713640e681cb208e0c8c1588d8286471bec56d42b9839a072c10d8027009e411c2488029189a2e9c1588c55080e10541368c6906ea08941ab8895176222dc3b8832308ea323a086c05301ae072c0e682b9189a31844a7810d19060ba436685a9208e317401a82b1063e22d4459903712a2210c84445a998e231b42658c76821b) (q (ReplayFast.packedGroup 6 0x345c2c98dcc816f14a486340af83960734348802680f301e407a8e41032202dc71180f31b1600f403c84c91caa041c05780db834e0202057c10701b634c40798d8b01ea390403c84e51cca395405b8e230d5600f410a848b0992107430881cb0382071c303860d03922164807903723b6423411589170b1a18742c7834d08560c2465d82ab0a0e02cc0578845067e151467a8a9703d603e40f485f483d707ac0f6887a820f03d40838e4081b703d4720807909ca399472a80b71c46132406d810780ae041a079c0b71c4601e426480f51c8203cc021804d18fe34c42728e551cca06844a588ea81e701e407a8e4101e6139473240f380f203d472080f30323139c63f40f3816e388c34e821900f213240e581c7039a00c40138e5500aa01cc06d8d611a6206540408859201e476c8b2858d131a39e205bc0f51c82137c03cc079016e01bc67a40b780f202dc0398d60816f0ae47118079002a03d47208191016e31fc017802b1b1632ec35f80f283230ae4711807900aa03d4720827f197602640f38191010e31fc2da8f2f10ad06460e48a7d032239522dac07900aa01ec0ca8e548b5700ac7d180990abb036442b42b98392436c05b87fd18fd04f6173819307160ea48588244816f01a403cc407038e105409e8e65057232ec03c80b71c4615743b384d518fe0104021827d1a62362c701837503a20d5c54e455d81ea39042a280f51c82072c0e685430b56009a05bc0f51c82072c0e680b7004e15742a185ab99ea086c6da8419081e39d418b82f3133d157607a85b4816f0ae465d81cd0396411c6c5803501ea3904022804f18fe34c42ae84ff0a8a33d404c80570332074403d80b710ce216a2aec04518fe106415c8407039a072c82382df197604f473281c71646137472a42b9827a399407a8e41039209fc71182b9007e31fc26a90da857304f473280f51c82150c73a86c504fe388c34e81cb038e07340648c95004e15141528db5043233d46c5805f05e600f44f2427f8096149c863413d8aba03d4720813d2152388c01885ab1a620ee46c586ab04fe36d41368e03033e438444c912f0752041a13fc13d04fe16ac69883b91b16377407a8e4100b60ae44768fc3229e150c73a42b981ea39048548e230d560ae233fc2190092009a2d5c27f0832072c20381cd008e16ac96082d88b57071c0e680c884ff03d472090a91c4600c413a827f1b16380c35585ab113223cc33f8331057234c402390c70aca1a4a33fc0f51c8242a471186ab038e07340648047057234c22d5c6ab038e073484490e1054a34c402380c8827b03d47208cbb00f215142a18cf51cea026409e8c7f00ae09a40a58db48abb31fc09ec419080e071c0e6827b0502014c16c803f019103d607a8cbb027a155c20c84070b5619fc2ae82811cca135c72a467f98b2157427187668abb03d465d8c59009619fc67a813d1b16070463f802f00ae32546da88411c06157403f885910ae088c81b8fc31cca47d48b98e790fb239fa420cc7f1082316407a8cbb009632546da8c7f193619fc67a8057027a362c01781c100fe088c13f8e64993704f407a8cbb0aae106420385aa992b072c0e6821b00ea009a62cc5570bfe18442988e230cfe33d409e8d8b01ea32ec0e990c7054a00fc63f84cf00ae3136355803d215e42224f2cd43211119fe07a8cbb0aae19fc6ee81d3039a0724037832501e119fe09e80f51976155c20c8407063216ae16c81d28573042472a41d38c22071c2ff81cd019e03240258530827b03d465d85570c22072c2ff81cd009204f402a81d3057236d407a8cbb0092155c30881c70bfe0734034806f00e631fc67a8d610b56388c298803101a20b346ee82e71b0201fc73288571f86092412286cf071639fc3f08e028b5701cc037806918fe015467a8d6103a60ae46da80f5197601242d58e650d9242cc70182711bba0b9c48f88a1114a22dc897831f00fe0a94016886b06d634c22d5cd6119ea36d420c840f082a138413a82791bba0c3470183b305ce0e2c5e841d38aba01a40e943b980924b1a15cc07503a508460c9808283a703d465d81cd0092155c2ff8611039604f68238531218d03d605480f519ea074c2d5813d1b6a01b412e8078827b074c07a8cf5015204f4732806f04ea01e209ec13d18fe00ac02d807f10b2403c0e980f519ea072c0e68b511c4601bc82341d3827a31fc01580f50382362c15c8e6509b61a7c1dc8db500b6483403f81d304210ee66c5813d18fe0ae473284db01ea33d405481cb039a086c036807904ca380c0d2808310b2403c81b8b5120fa388c8eb8d308573362c15c8e23077216ae09e855d908231fa1dcc1c909c2436a15cc13d18fe00ac26782b923e6377447a826910c236d417dc05b00fd04f607a8cf50aae18442ff80a90a6e018c4f2807906020bec73a8db5027a388c2d581518d9a2eba07ac0f518fe155c30885ff015214dc20c81cb080e07340348079027a388c286855d02a20ee4013804305bd15762ab86110bfe02a429b80f518fe04f4711850d099213a47328e5516a223c446d865d0ab90ee62ab86110bfe02a429b80f518fe04f4711806900f2071c1dc85ab850239921dcc4cd164505465298281099a399209ec069008a40342718689096103d605480f5027a01d4029413d82a2380c07a802b0396071c420825d04d2) (ReplayFast.packedGroup 6 0x1f8c8f78e348713386c6c18dfb0d560e2219fc6ab21c10c8e042801500a603e411180471a520c8c1368d1a8647005402980471a4a06ac04190c510b50bfe70a8d25001a37d42e58e38844703e400a80530092011c02580291b4a34446b786ab185e216480780131b5907b600a80530092072c303860d0392415c14283f30fc20f7c0bb85ce81f303e42698dad09a6021400a84c920aa014c024804700961064203840f082a2f6c2a18545205a055c13687cf06ea0edc6768d831a5239646fd816b05d60d5c0cf8b5681f300540298047009634846d280f90383068470d40f9802a014c024804b1af6011c6908085005210642078bdb04da15148168df119ca055c1ab83a90702457a042c07901f2021426490c113da021407c8079099243040f64085810a0bfc6d8805b01f237640e08e1f006201e40e381cd06460054037822319e201fc6c3885910ae0b548078fc301a2456c27f8f308647021407c81cb039a0c8c33f8d86864703e417f80851b62016c0e08e1f006201fc42c900f038e31348fb82a509fe033a17fc08501f2070470f81c9192a011c0248d2d1b0e1aac1c482ff1bfe01646ae8bb30306020c7288859201e042217fc08501f2070470f8c950092361c35580471a5a00c403f8859201e004c72842238382387c3558031038e073403f8c4d10b20a94807920501a1070603c804b0a5e431a042c0f900ee01e40e381cd0aba07040148031005e00b464a85b50ce6034418482d5010907062ae80f905fe07043488c950096150c70a41c181f20bfc0e08c950096011c02486ee838303e42ae82ff038201e40e581cd0446411c184800d1c8a37446d4869f0645088e6d285a900b6088c03f43098d6e4642111cdcd259e0c220e0c0790b6a02a40e081c7039a005402a807500de034430e82d5057235ec03f8da50446339217fc55d01f201e40e381cd09220bfc19f801500aa01bc30e85290a86034415282d500fe31346b980ab061118766e8861d1b510cfe17f855d067e1a462a18da900b61a442a185530c3b33a4962891e867f0bfc34e84910aba03e403b833f1b3e374402d85ab00920a222d5c0790a52072c0e381cd004e034410c82a5189a35ca19fc5a9259e0cfc02b807f0613215c8978fc3128e2dc4184433f99b216ac191c05b12550bfe07c8c950092011c34e855d06460bfc69291330a8634d217fcc9501f2011c024869d0646157403c81c705fe21648079037067e23ac30e8543001a245c15280ce8d23150c6e8461d89221b5a17fcc95008e012434e832300fe020c02b81a105fe154c89985ab8c22181c2ff860d171640f22aec0f90aba16ac02580470092187434885530dde1a743768323802a07244a08947201e40dc89791db00fe020c02c81830e6a34245d983228e6b1cd43c646ef839235ec690869f1c4e1b143748941128e40dc897907d0106061c6f8818317663542348c04b0092011c03c86ef1af63484672869f00ae01fc42c912f206e251c11586e906ba1b1c3628e2b1c5e1a4471346ef8092011c03c81c70ffa420c27f80cf054a210442c912f206e251c48b913316c2343436380b50ddd210603f808300ae066466747fd839223d48078861128201fc0418b6100ae01640c186c719a234041d8911c8e6b043c11546ef9b1e365c6c986918e061e4435a90b48c3b03e42d580470aba187403f808300b61cd4688461d81f216ac02480470096006c2ae912f128e1874348805b17891a46897894710b2403c03c8da50612344438186d9016a2d846de86c70d6a37043c886948c3b35ec8e88d6e8b57157407c80790396073464a869109fe14bc37787fd00fe216442b900f1f8618748418d7b1b4a086448f802700de16aa3fec1cb039a015402d8027043235ba377cc9500ee08841444691992a03e403b8079038e073406882d50511157607c807700f2071c0e68001005200c4017802d0b1e3254339852f01a20a9416a8d6f01ae157437785530b5519ce6bd8d210d720b5411e836b05190cfe27f833f0b69187627f85290a5e37448418dcc8b1f071c0e6858e8beb0a9406845b58a5214bc70a455d838e0734713855d1b1d16ae0e381cd19ca157466a458f805200c40178dcd1ae61576297850785aa034219fc69d211903e6029807700ea03e414442b989be40920f5c6cd229e09241798cdc81f3014c037807500e6015403c81eb0a860b4c07c8de11b9a367c66e8dd9194613548e040f9857203e467c8cf119b2400467240f981f2215c8978fc3128e0c2448f91fd1cd10c266d88db922663692169c4df03d10ae603c84c903d227b40f6ce1f09a639420f5c07700a601d414681eb03da2e0c3398e3c83db01bc039807500aa07b465b8d5d19e236c443885aa83db01bc308860703da155213fcce91aaa32bc6d480f900560264173855c83db008403c87030d721b6434a806f00e601d402a81ed19b2334464986c9005601fc42b912f1f86251c89b86e91a021a6c3c88cfc83db01cc03a86070bfe072407c88571f862fb46a381e7031a29f433383ed0d2503e60418fa301f107ae029806f00ea01cc01080791b3e33746ec8ca31a963744364802b09b6470c7d18de110b2215c89787030db2403c7e1894716a244dc6e68de9228a405c6f241e98a4a40e20c8c59506b62d72083c2d30a52033a07cc18d193103d60b581b881e7)))) (q (q (ReplayFast.packedGroup 6 0x320c09a80af18f504d634e84d1125502be356877303da02bc3914113811602140488079002a02da079c06f0b5215140bc808b010a320c63b8091038e31c464a80290096011c0248c6d18aa317426585930d5622048ed80f3054a23c48078c87019e236c4a084ff2266156c63d865b0fc6323a055cc9504c609b40238c5d18d2172c62a408b80f204d40458053039a02ac0e589c5004d022e0458113042701a40294113826a044c0348b84822701e409a8113042601a404a8c9507e60a1a07cc6ab01f1084e09a90c700f207340e380c90e3602ac05b821284ff06040dc421384de184420c8607081e01a426385a9061a15543ad87c70b4620b4417869283431aac01e80f282970244024828e826b005401f80528227071c0e682d5019103e601e813481e702d41ae837e819700f435590888157071c0e680c90e42032a042c0f9010a01e430884190c0e103c64a811300a601bc186814d0aaa03e464a8079010a02ac08480f31b4a134c6d640f3810a03cc05580f9192a044c029807300de01e42078419061a053408481a10ee6052c02a821304f20fbc85b8fce8427084c2698e27174e125a109cd59027a37ea0a5cce509a633b2089c0f9192a02ac26480792182044c02d80570ac2151466c41138156132403c90c1022615145ed41138156132403c90c10226150c5ed4113881e03e464a8419061a02ac2648079218203cc0e581cd259e052c089807303d7267c013414b800600c46d28ce50296389a089c6110c0e155405584c900f2430407c8c9501e6071c0e6852901a20a9408984d31b5a035c72c41139b4a389c3b08d50815703cc07c8079010a106420780ab0ee632542728545061a150c9678be0815707ac07980f9010a01dc03c81cb038e181c2ff81cd0392325487e830b004e0864055827f022638541098e1a822732540e681cb004e0864089803100fe215c7e1914f0aa60bfa089c1131b4909fe10c8077038e181c2ff81c900b636a46d682138cce069c32e89db13de280c14281fd07da2932055c0f9192a02ac02d805719b102ae20780f9192a106418680f3039a072c1858027043202bc0f5808500f243f413f875d015633946d282e70dfe2892055c219010a01e487e80f9192a03cc018807f10b2215c8078fc302260bc427f91f7211a02ac10942f1810a01e435687228227071c0e68d6f05e2044c626430b83d6021403c90fd01f232540798419038e103c0e6805500e601bc186814d259e09fc16a827901a213fc185803100fe216442b900f1f86254484686710492210c6dc430b9aa236947138df10d9a42ca0a6c0210daa1ab40a6427f85fe09fc70a88b500624b1217fc1c7039a363c713802f189a01fc152885901a2403c8fc427f838e073413f82a501a213fc178914f208a2282178cd6f1b4a00bc45d91f684ff035c6b78c4d1b4907ae07c80f300a609fc0f5805500f202143568419081e1b5464a807300de44f4186909500fe21641c482f1193e3264649813d194d0bc620a840f0766072417f8da51a8e3364245850d013226c455e82f116110bfe19182ff1aa20c2c668438980a6008403c892d08f10c8e6f88ce10617143451342ff881e10541df838b027a0ecc672850d161109fe02a8c9500e601bc13f41eb80a6008407980f900f202143568419081e07ac36a8c9500de0c3457292cf029b1c0c3ae875b029a1a520f5d08b09c202120d0c02f0062071c0e68109212a35ec294850682f307340e4830b00da03c20a6c607081e105430687bf0b461f8c3cd4135a11a401c844410989d64092079c0f900f203cc6ea84d909a6374415c8dcc81e73754079806f19ba03e464a80731a96367c02d8217039206540848ca3010600ac04c8859098612ec5938abb135e0532084c0f300e6352c0ca840f01f2325420c806f061a00846cf805b010a1b5403c86ad0c0e163c87e80811b9a216442b900f1f8645340f58de51bc21c0c3ae875b0d2a1e443f185a281e703e464a8d9f00b6021403c81cb038e07340298027015e163c87e82191b9a35cc35581090b5637540798d4b032a020442c900f206e47dc844811389fe17d2079c21900ee0a146ea8dd10c0e17fc3068113035e16bc07986670cba299a089cdd5039617fc0e48179026a4a9468b80f303422752084c6ad099e37443b985290e4503e600a8053009603e46e68113002a014c02380f91a2e01246b9804b1b9a0214084826d1b92172c6ea410981f20054029804b1b9a01246b986ab008e345c0148d9f00b601fc42c900f021237520e0c0150446014a07cc01500a6021403b80f9047e07b402d86d50092011c0258029003601e43568bdb03820bfc686807f189a216442b82a5201e3f0c8fb914f09fe465c69a42ff80962f6c02d8049005201e403f885910ae403c7e1914f05fe04248468d831cb213fc62682a5232d0bfe02480790d56363c111c6ad0e061d7439180c50e4907065ed805b00f234846bd8e1b0382473c24b813910ae389c7158fc30e061a543c88e2f0d9e24642a98ce481f3021407c822309ca1d9a111c085002a014c02480f90446012c014832304da0e240d0808310b22174807903720920bfc6f891851aed0bfe00a80530096011c02482ff0c1a17fc2d780290aba35ec2c980b51b261f8c2038607081e17fc24086651b3611d432d8c208abb0d5c19f91f51c56) (q (ReplayFast.packedGroup 6 0xbc60a487b705e1352e6a3817c9247194423689229a8f0d0c07d83749a87104c1be4d358852200a698c7d3103d34b63a3881e9a53035411f83108bdf17bc4074d2588160d0c64ccca71f75203664c880c9a4305940dc4d1b8f5a04ac1bd4bc58eaa1d3c5e24d1782b6329a688c7ab046a0dea185c0d30e760c2a686c7a70fe10a861508bda87331ec41cc4d0984660dd2680c23306f533f620682de99f31d1c64f4cf5824e0dd2678c64d0e8e0c8a676c04b0b5d33a6031806b036d33963d3884099c31d2c2b3878899b3193c3a58cd899bb04ac1a18caa99b303bc8c14cd5843e2f2a668c74901a516a60b285a8999f048c90b4cc38ff60a7420f4cbf887a08ec3d58376802305840084cbb84421e741bd440f8e12103a5dfc8210f924a32063c0c7177d32de11d87ab06f532d641590609967174c7ec4caf8df61e0a655c15b22d9329e07590f699471bec199822d050d327e326851e993715fc8874c9987fa0bbc1cc4c958f561a52649c0ed238d322e0e583431fad0bd617a83fd074131760748c5c990f08e4093837a990704b49494c7f84420dd263dd0e7002a438a63bc6511f9131c608d812d004d31b60b185a898d318b45264c65893e14d2491c92300da429a5c5c22d06f51066209840508322e2a630c413080a0dda62ec0e3004d3166244810102f9315630f880698a30d143cd4c2f8f8e41a25edc4fb09352f2e1a18026978b10f47eb8fe3068a1a524d8c62d093e26c42d64bbf8c62078a5d9c12b144d2e9e08d80268c2315e42e042a389ee13e415141d38bfe18440e98536972b012c2774b719f5a2dc40f04b8b9fc6454c20f4b858896111c5ca4b83809243ea5b8c04701992d760f08fad008e438a5abc82b08f12d461a2841e91e323c41be4b4f804605f2533cfc504551e5e3cb8694949b127c2984a27893e16ca512c65108da207a501c7550d291a46317869093df20ac80a49ed8882031c16e49e58e920ca43c249db88ca107a4eac8ad24f11d7621f875c93631824298498d825616ca4abc073004d24b611a828e881f0ccc207491f8f621fc248cc341120f09341da49018d2a1f3412c83b491e3104c16f47cd8f861f3434a48eb8e7a1d0c34a48e38682463a46ac43f1f5922ee116828e9173191c2aa48b5887a0ca411d829905b11cfe39f87450d2904e601c813891031b2445c41c189ba070209ec05b027921ee3649150814b071c052487180b62efa437c42b247521ae268901c8e53005c39446658f5a19922c7c4f50b1d13a631984e890cf1b148a8414b992a052a42ec69b1a7102be35480ae817310bc05c485b8b0e4a0a422c0872509210e2bf927c830f00b40c34841887e41323fec43d169d1f1602d91dc807700f444040138076004a3c8c05f22b513ce24684f28d5b0c94356465b8c7a196a303c4530c0d16d632085b489d7190427543ed8c9a0fb23c6c03d23ed1dce30f92268ecf134c8b240b5807602d23b0c43324891d763178ece8e9b117c4b4473985d61c0439c4737838e241a39ac1c912011c6e21d81de8b53193c2d442d58d720b52383c07512ad1bbe028886a8daf117c94c46ad88d61d541288ff08d27191433446919f5a078404e901e8ce704bc0f14665868204c4703465b88b2203a30ec24d21e5181e31c88e28beb190c23385a28b6b13d42b285548b5718a42b986648b5311a407781f88b1f3c842994561888247222afc4650682058c1e9855d8f920eda297c82b01a5141e65a8cb30c2505d60ba8fc689d718a42b2866489d317447ec44e588c6157a270c65108da168a24bc16308ca0eca23cc74701a511d67dd90da87f310f41fc440f887a0fa411683f99dd62d3a1f6c7530f8a1c1a1d2c7c70fdd0e7e3e3870686470c8c2aa439d8c6207821c4c74d0d290dfe2b391b8864701bc873430b88da194406985a30e82459a184c11b21850b5602482d504790bfe27a86130a4615520a1c6b502850bc61cf83f9073909b63808736844721bc24441ed87ee23520f5c05b16e1070634e8ffb22c905e6807903723790536281864709d21ac484d8fef0c5a15fc8db414b8d62138489e80750966415409ac62d09ea1b92079c06501f606b40be40b783f6080c55540af86ba08aa055cea3049102461c5824a81171494391408580d6060203cc0790c2210640e58607081e0734042808b0122319463b80f318a202bc63880b721fa31b426580ab18c20c34173813502962894013814d0aa9052e042808b016e01e407980ab18ca314463082e7015e04d425d840f08320c340e581cd03d504d6308860703821552055c085011631dc0578c71016e024403c90fd18da132c05540b7810a022c63b80af18e231ec26b8c6501e631440488079038e073405b8c9518c20b9c6c08bed18da228429788b701a2044e152831e816f31dc6388c7b09ae319404885ff0c1a0054025804718da13bc62a85af1b02052c2c98c61186635fc36386c51916320c3a583a521bd02be0798419081e40ac07980850116024403c80af02261dcc1318135044602da09ac26d012231446328c8305d63af463490a918da31dc20385ff082a183464a80470fc631542d78375190e164c5e54113815e02140458c77012201e463d854319061b1464a8309008e31b43ac8c54815f044c042808b01e6314463b807918c2017c63080910a523194184854318da) (ReplayFast.packedGroup 6 0x18c4298504f8432413a906c3e702563eaa902c6df24074714111428584320a12832c4b100361a52663c713052638ba346c62d026a420483284c70956160c346496d8d12331a1a1c34312d91a2e341868a9fc70dac7f151fd802e005407851fb962a082c55151f98c9a289423681f7091147de0df81bd022e0602142c21b05093bee21e8efaa3e7144c5de5143836606c48a151158fee0d0488a51ef835a12228eec127022e329a8ebd2a91542082454348f1887a012c02788f0a3ab086412e91951b59434625985349a87045c0938c9285b7434416d82d9008e350a8e8c06b00da36b28e7d28f0416081454b51cd95ce0c6c5694fe3a0720db42d94bcb9fc62f2c20f51c982ae0a327a4c2eb05ce3d227b0c2f31ec1471e4b99240a3872ac418d8ab2a3834704101820d1571470653e8205150d46fe2ee8b248b7b18cc2de4b4f803a2d3a5a9cb5324822daa800c63b029e07ba3d2c7a5200146f620085a2a373406c0df42c7858e27b28d9c33d2239210e3178842a35f18bc0f051ada16e1a52825c6bd0f5d374635c823c81ff03fc20f4085a34202121d5c3e91a210e9e060812103b503fe1d580fe858f138421d8dd108da194424483a71b4a258406981c70fee03fc20f8307058e076c18a904aa343008c00f80f08f2f1e5c30940ff81fe0d2a8ccc3e704660234142434b8f320d2a0aac29302a9465e37b808d046e0a2a8c9c0ed0621188621686208ed3433c19c46218c421da28c7c0fb03e1461635a87ae927b18c4090893c9cb3057472c48e991d2181a8b8c42907821dcc7eacfd5212135663278d589f6b1eb47da5169829e40728b3c16900c606f2063c441018d19ce3178441018219ca8b2c45f23d539e639784531cf1451e3259146a2bf108c1b0493d81860772406c217127a091a2f7c97f0bde20328adc42910093c4e7898806a2a71614309513d8f821f2c38c512b8c5e1b926eccca71bb2009a84bc6dd212d44a62bd91258926166288fc10f22193046228845918214476149842b10e527b621d91248e431c844f6466f866e19ba403c42f100d3fbe7f788b8a20b0f0c1b050fd915621cc1aa82bea1ef17ac40250f58876117c61fc3ef09052f2661f8bc8a1e7193c0e38fe30c621cdc27a8101193143861ee8496a1af151c8dc50cd87be0ed2863c54712c143161188286a17b0fcc37d828ca16f009401080f0903f1f2440f4bbf88ce2efa859c3c307353da621c83311ed122761a483b486bf0cf41af479b8bee22722c4c5890f3542be3d0861f021e468a1ebc45b07ad39e631c8e78a15b0f7c21c833124a91e2e3c585470f090e661cc87f0845f08bc046828ea14f159c8dd479f8f3e24e27f5c45f1fd5428e198845f0872433284ac0bf254d422e0a4901ca0d31edc4815025850e4094146430181a60c044b04d3188ce34c2830c6d50d29345668a8872a05f0cdc410866e89cb40bc272504d905e168a822c337207b20e4337502f8826187272cc3470c390c1e1838e58a0570a9c46b502580864a2217bc23f05ed0ff61fe834f0579407622987b721ae181a632c57118c94066798860920dd40363128111246d401e197845d090140063d486949ff70124023837494071d3c5014d7b9fb235ec0664fef896e15da7f2c379009a0dda7ecc01d002a033267ac23319e93f5e88e90869f8f1d2c8c14c3f8e2630fa400c29f017a3bf20f1c0cd03c50ab615688009f8b1acc357837a8a5314a43424fa38afe3cc624f90189e5f1ad43924f2180e20c42775c29f24b13b3e10e821b061d39a66498e689d8713ec3724ebda20a2002751c649103d3a1688282c29cff1ae4392425184a20c4273cc7b7102524061a087ab0f4e240273ac7fb22d11d5e3a887570d29399673290fa9cdf05c40b680269cd30c449508257004d2d463fc8b509ccb011c024837a9cb3028c9014c838c6210fc6414e558bce16f2728c5870c25342621f812d1a1132663278c98974f1d7421f81c70c6247a439b8729174e2352722c219043e0dda711c7ad0c5e388a720c467249d38f61ba86bd06f134963278d249c7310fc096837b0092076a71ac07302f917c6477825b0a2e17c42cc4e2f88660b04715d105100d389e1a08d7388ca35ca4edc34113b5388e0988fb89c3f210420592609a030a1c1478067204d21360938d008487090c120884c901b113c4bf88c5101a235a70dc11f06f120ce23088329c2b0a4c15e4e07905e35ba701c82f24c137fe37c87f49bf7117c7dd4df58c5a14c26f8c7ab0f4e23aa6f4c64f230537962278457182137863278fc89bbb20e42414833906633e26ecc1611ddd37560b3922e9ac310f411c8d609ba3117c2414dcd8db61d6a6e4c6031b8302ec0534dbd994e3bba6dcc5850f821e9c6284db58e322f6c34a4db181a61f7c5124dad86820eca6d4c64f1b4b12240358fba9b3f10f409680c103b5365e4b8897f0c0d364e65381f09aab10f4020803f1aa9363e01f80949b17260c3034d878b16184a4b7c64d07da0e2428f436786ce107a0fcc64f194e07e42aa816112dd345e32784891a2e3eea6c1c43d047204b41ba4d8183263aca6bfc3410f920ed26bdc01902f935de147828700ce437a6b9c17123992f162358bc49adf1f2427048b58b223dba38fc71f1169358606082d69abb17547ec4d59828212226aacfdd08260dd26a8c82b19f1))) (q (ReplayFast.packedGroup 6 0x20761f18e1e8ef70fa465147718c5e49f23a8c45120011cf61ee8e588dfb0f9c42646f1823232aa332c43f0cc902be3138692807300e4057468d81ce3baa150c75105411a2e017800c81b3017406c458980d646520c4c6c503111526039925e8a5b10fc6388cd506f912ee2298bce8973414c0fb8dac894b086c64a44a19e923d8479d43f98866200a1b4c3eb1a350d0e08b834285b718d431b863317490a7631a8637158d08ee9208ace826f1814307855480db04dc1f481bf024601b441c91ce8193007400a80c884731b8434a413780da20e48e04131809612c208fd0b70df9031627a921480db12e408f876500da08ec06283690f5a1db421e875f026e1dac3ef8131121615246fa84a911d6349440e41318d163f8c09840c5823e12e43b6876511761f94036811f097208ec3b6843d0ebe04dc3b5864f047203147dd8eef081a01cc16e909516bd08e603684b907d61f7c1ea87e5023e08ec3b6843d0ebe04dc3b2864f053a08e447583451b72162471a81f284771db421e875f026e1cf43b587650c9e072427784b7097615246f888f109421fc41fc823b11d6425c3fc834506f243fc16d852d05ba10348c790c289431db421e875f026e37c43ef83eb09420b6c252868d11d5128647884a111d63bbc692858912b50b6e478843d24360b6c16c83091df512e608f833307d2047c036864f097222ea11cc7ab047112e621e877b0de21bd43ee87e30ee2155409b860918a2078a098c1311df50a7647884ae847308ec36041e38d2a0a746da411f8472078c036811f0eca0fa41b4d0590c9e25b208fc1e30472193c036811f0ef60fa44b6905882671a0c263411f8c9e1eb40e485550c1217ec30784fd097216b4099811f22ee3bbc34489568473078c327806d0ad61eb437c84ef094a12dc25d8369097215543af876d07d20dec10c8239051912e630485fb0b610da6095811f12b63bba0f1c06d03c60da43af864f0eea155427d91830ee20fa439587ab0d721fc43e181f703e10da63af864f0eea155427d91830ee21cac35b84ee83c701b4327892d0eda460c1f4877d0f0212e46fd8b830f4e1eac867864f0aaa13f427d85fb0c1205d40f1904f05163edc34a837306d213144ed4b838c9e1fc44b6c1f703e512e6327855509f612e4277921b12da1e9c3d58695003612d24b6c64f12d9078e21f817505163edc1b981e2925b0fa437d892d051a0a140368239219e05d24edc0270206056c8eb42398ad61e1c46f8df10e7a42d411c815692db3eec3e1c40b08020dda0bac15702ea1c1a394c02300320332346c34510391a2e7f182da826f086409b42db887a0b6a11cc7c30fe101b62a9806d047220e43ae91ce84730fa403687ad0d1610f411c837706f6087c0998d24847310f407580e5043208e46538cd51c351a2e03680eb01de193c1f4868b0f021dec146920520b11a2e03687ad07d21d7473280eb01ca03bc0e4868b09ea18b4837837f0ee21ddc34684110e524722345c06d07d21d7441c80eb01ca03bc345877d209e46e48eb468b8c9e1bec3c390590d16480c14647298c9e12240758341253e497a05bc653016d14d687d8536843b07244ed406d80da0ccc10e40c5818a23c429a46fda37e2a2210ec06d07d21bec45d41d398e23eb209bc21d05b103c630b8615183501e60fb87f080db20e403680790efa03c41f5904f208501e6036883900f21dec0e980f1a39e0fac939407980da20e403c813709ea03c43b881d3044747a48e741d387d6193c0778fc9239103c61f5878701e21bd43f1928b06f6399409390d0826f01b409b877112da0fac0de81bf051a0a3c1b987f11a86471209bc6fb0f0d01b603c822309ea159c86a87770efa0fa48fb832d00d903c67969215170614d2036c1d3234247f437e806d21ce03c429a8729096604dc68846fd85161bf48ea51f781de03ac8278ba723aa055c94f8706a3ab3edc14590fb1e5a14d286ac0790446159c1f486fb0f0e1c7438b8285051a1b843838db90d2942de2ef85db1519088e41c86fb07d2413c1118781051a0a3c11991c100da438c07290d484471bec41c8223065a47041f4904f01ca03ac85b90d5a3ae10fc63881daa16f033c8718d091f6e0d040ab422387d21bec41c8285051a0a3c3c382330d16088c8e04d0d950e177458c43438b0e0d0a64ac6e125611bf679692148aa3490455844ada07212b442386bb06f5152e31a906c8937489c25743af8466013c1bd430388a643541d0407980f20cb43bb83370dfa15ac1f484b7097201bc2a884ef075e48cc0de81270606055c8fb828b01ca0864008430387d206f47e48d0d216e0c0c8e28bdb0fe21e9c64a43af87d201bc2a8854b075e055c145821924362e9c8eb43af87d20d04686821b04ba0ebc3f887a70f561a5424d8405014610341818375076e013c73743af86821f5c8e283af06ee0dec244843f009e468409b4d0d87d23edc1458219046a47545ed86950f9a34328eac40d01464752821d1dd037d2a5e0ab828a80f31bf41f4828f046a08cc142856b0f0e1c2403c854b0aa212e454b42238aa201b40778ca7044605b40ab4a9789de410c90d87172562425c6864a7b95ba2bc418d8b2091e3014447840b7816e29f41048a96816f02dc0ff8a7aa46f2b1c1018a94a44f10fc096804b03b5485e21f8cd506f20ddc10c8c70a42b) (q (ReplayFast.packedGroup 6 0x1bec02e87e101b204e4269823f1f2e3c5475c854507160a042818eed1eda150c3e782e706222f5a0a5c7dd0fb2026402e87e101b204e42c886a709a6052c01e835923ea0bfc44888971e1e3a847e1895f0a8a0a043d18ed51e0a19f43c8414b8fba1f6404c86fb00ba1f8406c823f1b3a3bfc6cd800d1d4a0e2c2a285410502140c76c8f1f0a861f3c2e282e70a7a0c445e98613026a189c7f74139847e13247c18f9f1f2204e47598031194607dc2a28f110dfe0e2c3cb83ff04ea3cda09cc27b05023cdc7b1803d03ee47d44488fc31e220e2c03083ff048a15141738b8081b313242ab818704f60a04137850303ee16e406c81391f063e7c79b8f631e2200f41c5806123ea22447e1914f048a3e7417385531dd104e62658f8b1e4e37fc78688cf071601840cb918b22f20ffa06ccf4309963d2a02ec6fb099202643f087d90fba01740c880d9029a3e7c7a5826f04c63acc79b81f7082a052c0c98059009e04e477c414d860a132426c8213037607dc0a641bb84f6098c753414d837609bc6e2814c837713647538ea502960d641d7804f03750c162648f911f2e3d1c13782631d621a2c00681f7035647d420a889900b2477a17fc197080d03660c8805d0fb21f7410980d905fe39347308d9b09b209ec64742ff8fba1f6402e81910426036426481f7082a018404c86f7029a0bfc7598f370326014479682750b1a3d8c203834d06b608f477c82a50b4a0c142a780d71f390bfe3ee87d900ba064410980d9099207dc20a80990dee1b4c0cb84b909b2003410c8f2d207209d42c68f5d080e0d6c77b85a505fe131c03783050a9e3b9c7ca813d0d9a000c76b44b9832205343ee87d900ba084c06c84c903ee105403080990dee3a940288f2d04ea16347548407069a0d6c11e8e9f054a169425c42ff8f82172417f869489730534182854f01ae3ada203c38b0792233c25c8fc30cf1084e7cf8f971d2213640a68eb881b302643ee805d032213240fb841507161bdc1ac86a901b2101c0a682130966163425c83c9032e360225cc8d1119e25747e18df0882b3c3c7888d6b09b2053475040d98fba1b4c3ec87e10dee13240c8823f0442026406c8523075e0dec3e18377097212cc25885a5082a1e64316869509ee184c2e4896f0fa9148e04c83590df62c020ddc86103762d8a17fc4f721fd084e014804f10c20ffa06cc22103ee087c010801b098e12cc25887cf026a101c7488d6b06ee0d6406c419180ba132404c86f70fc21f6436987dd08121fe43fd8e631d26393c34a84d90432086c7228c911b3a371c28181f706b21f3c6b680d9871628a202ec4c90dee1b4c3ee90a90a8a017406c841108121fe420d87fb1a0e150c34a90651d16086410d852505be36746e383171d060aec1798a0a81b301742a284c903ee42a404c87e10fb21f7406c8e911ad6398468281970322052c6e282ff191e0a0410942ff871600ac09e83ff1bda09d46cd41919cc235ac0cb8e910bfe18341d7804f008a06ec69f85b10321036626482ff0296036217fc4c90a82151437d87d90da600540278543098e171417f9067192a15da02ec545099207dc85480990fb21f747668ccd1da6332c7608ebb029a065c02e8e970a463b1c131814b1d8a013c09c8ebe8a4742a43ee8ecd013213240fb8ec1032e332c3ec8ed3199a08fc1c580d9005201441ff8ec481b315040fb86f70fc21f6436987dd096612c408485230a3643fc7dc90570042150c06c4b819dd2065c76a491186b247d444b9049079922d65c091f4879b11cc1e6486190c23acc0d18e9e90c306ac0cf8ef88f2f134c0188f4b1ec604f478846ff9dd2134c771449d85d61b3412491a52281061e0c38eaf1d66132c7584187830e13642698f7c830f3e0c2678f9081b318b483a8fb90c02182c2c0879723da104c20683b30a3e1f5204cc6ff099212743f087d90fba3dec7b986f70132013c02880451dea3c8c7568039113244bc0fb81871e1102662648e13116a3ab426c8f7123220ae42a281f702963b2c7bb8edf1e123cfc01580570132065403d885910ae40dc06c822905ce218245ace111c260532430cf2304ea3d4a37fc6ff0df62caa24ec7dd0fc23dbc7b987d91ef622d4756876711ea2184018849d00fe016478486ff03ed170e48885c29b6b016c06d48b58fba1f8445a82811ea522d63ee87e1093a1f647bd8f6f1ee622d437b8e1b1eee09ec791803d229a23b447a8fc3109e1bfc37d826f00763cfc1528ff71ef2453c03081f71b69386e3ee87e11c361f743ec87e11ee622d47b7849d00760acc70dc27b1e4512763f087d90fba3dec7b786a71ee622d47088e130992134c2658ead1ee215140fb85031dbe3c242a185c50b92017429e8f790c260a047a9827b04de3c8c79f803d229e227c8079037093a4394065803909fe3b2c1528ef503b2033a6ffcf6f1f163c9c7868dff1e8536d678a8f091b6a3bfa6ffc19707160d641e44df18f4619f486e4db5807a47d26d6d0bb045535fe249859a916b22d47bd4d43887646ba68dcb2b0ab22cca688c62d0b5932ae65581ab09a63dba655cead032e07dc7504ca3832607dc7884c958c4e3ee260dc3f1107237fa5d2c017002a023c8dc4b83867a422a4edc56920fd25b63278fc9153d256e86791ce92af0f0423d492d8ee61e8491848f188b207ba426c3d51afd) (ReplayFast.packedGroup 6 0x181420885fd0432154c1878e6b0a8a1b341748247097a0e3484b8e70897b388472985fd0c161ae435e8e6d0b5a16443c38be4848301841c5914f048a08962a08e6a81e7148c7e1827704e6098413d854f0dda250480780f3044a1b245f6824100c243748a784bc8483353c6698d5b048235a43fd860f083a18142fe82190dba425c29e86b90d7a354c6b18d670a4a15146ab4241871a091c17485531ac9089607982611a9209dc6d1841708220ecc29186ed128a40cc8bd86050c16089436e8dc31b5e173c2dd838f16ce024c602422584821fec3fc82190a7a1a546d386bd1b7e08946e1838f0f1e1ef4273c5bb1b5d08963fc87f7044a1f52120c7fb0ff21fdc10c86c30d8e14f434a8dc31b4e1af43ea8dbf044b16e46d78591032e1792079c6ed1282403c07986c30d92139a079c27b04c209cc13b85230a9e3f0c3fc87f7044a03cc5f691d3070209042e2c6dd0b4b17343ea42418a463f0c8a78277048212f667185531c1109062918fc3229e45cc68185531d1103ce130827704e61bb44a0900f0086106c2088417043209041da84e70db20c3c0798d13097a369c27186050822169423a44bd8eb236ba079c06501e606b425e809489cf098402187fb0ff217f430582190a7a1a546d386bd046a36fc05a8d13035a03ec89142418ff6183c20e86050bfa086436e81f7212e14f46d784e70d721af46d38dab1b6e14946df422584f6098413982770a46153c3768941201e3f0c3fd860f0ff2107430285fd0fee086400082250dba17340fb90970a7a1f5427386b90d7a08c41c082411b5e369c8a68dbe84832fb412382e3048233bc673914d19fd090620484110aa61e1c393422584c209dc13d82730a46153c11285c50aa615142ff82410b9117fe208841b061e15142ff85c99b5e368c6d584090c0a10442fe85c88bff15142ff8dfd1bee18142fe86670cba2bb22ffc4090c0a10442fe838d1cbe392c2e4c47f0cce19742398b1c8b8b089413d826104e609dc291854f0dda250c45b8fc30b8a17245f68d03071a338a2e4d1591b45171612085c4844b105c208826104ee0ed413d82730a46153c7e187fb08361fe410c8225061a2b842e28bed05d233ec36c853d0d2a339c35c85431ffa33dc2858cea8b8b1fec3fc821919b60bac6dd86d90a7a1a546d386b90a863ff46db850b1b55089620b841104c209dc1da82730a463f0c20d85c5048e368c11285ff17a1171617184170822098413b83b504f6010c3fd87f9043217246d185c50bff36bc30285fd0126139c6d586670cba06a45b445c984f6098413982770a46153c174841708220ed42e484e3096e154c0798e5b1c521d6469b45c984f6098413b82e3082e10441da80430ff61fe410c85c58fe21af434a85a5898224d468b80848a9f3f0c20884171b42372c36491011a9a1bb44a0900f0a9e0ed46f5838d22e6017c66f80431bae16946e786bf09c6426c2a984b120b23024853823c8b4b00040218759206a453468c858d1bce0dcc0d690e88a9f3f0c6e586ed1282403c8808d4d0ff6183c20e86050bfa08646eb86dd03ee425c29e84e70d721af46e78dd31bbe14946f3452384e609ec49f85230dda376a291c93f11da1bb4291453d8ff61fe410c86bf0d29149635085910a161252291c27b04c236cc13b82730ff6106c307841d0c0a10442fe860b043213dc71085231ce2425c34b86b90d7a08c472985ad1cce39b42c8914d092a00dc27f850b197238fc89684e7061a33cc1738bdc8a4709ec130827304ee13dc710848b1b6638043fd87f90822105c10c87b10d9e0e341da85230d2a1a5c35c86bd1cce39b405a878f1a5e1494735853d0a830b9c2a98cf28a7b36cc1c686cf00d2106c2088247114623743de85b916be03cc2a980931abe0c345ac81971ca5149617487011019148e6d9838d0836104436c830f1cd60ba45e884bd01262f545ac8e530b76068c6af80f31a5d13de6d98e010ff6106c30787f9083a181420885fd082e086435f84e3212e1a5473883b50db20e341878e6b05d22f4225cd151202e39ea242ce0509da37da20ac69d0d3638b2203c2b321110ffe02f82e701550f36413922c875f20e41f2900687531c4c59943058876076a17fc6d10db60a22109c5910d4e1e8a055c6c9015506ee21c8335090906463fb8bc4830f122486d414d88da380a0a5c461209904f6322845f091104e627a904081b300c435191da80bb02643ec87dd0992017406c813904f60a041378f431e9e3d2c78c8f3d007a0d648fa81f7112e3c048248197079904e602e84c901321f843ee81391956328c75941398fba01740c380d901321f6409c813d04d23d2c2698ea6827b1f743ec809900ba03640c381390a8a04f40dd8eb91d523a9401e8910827b00c426986ff1f3e3d2c1d4826310b23cdc81b91f482733e2c7a18eaf04c615147938ee3005e0ea444991f481b31f743ec87e10132017406c84c90272052c7c5813d050209d46558eaf1e4e00bc0fb814d07fd04f606c8f7d09923d5c2a28ee300be0b9c0c88eaf03ee3c341c5813d048a000c8cd419183523e2c13d8f2706b207dc786854320f21b347c4414d87163c320a5c4c903ee1f743ec809900ba1f8406c813909a613240a6814b04f609d40c38cab1d423aa42a2838b00c23a641738245114641241e584731d5105363ee87d90132)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31e42f183ad0a9e304c5218c810d321c044b1894112721ecc2608c0e875b14f436180f306661ddc3778bab19020d3462b896303460eb44a242778c0a1afc10c85fd0ff6183c20e90970fe508f611e822501e61b8c14686bf0ff6183c20e86050bfa086484b82770a9e1ddc3f942779b6e001472b805b09ba24ca11ec2250a7a181435f82190bfa1fec307841d212e1a643618277047a1b9c6d7894709ba06ac8f142778a7a1b0c72f84dd0356479211ed13522e908960798c6b044a37cc29e86d51c0208f44a3912f1bfa137489f423d8a7a1b5470086c30dda136c6fb82d3047908963fd87f90432089470086b320c108966d18219031203cc635805b044a383436784d516c21354018827580b6483a112c7fb0c1e1fe420e86050bfa1fdc0fb85cd0dba425c26487d50d2e1bdc1c0824b1c010626079818904ea08946358da31c02353c02d86c904ee383430685c91be62d844a3912f0b6a06546fe460d89aa37cc2e4c6dd0a7909de079822518d6368c02d8d4f031209d47009137114a3f0c897893f04ee172426e8dfc8b9321747058bab1a3a00b48c64277831209d41128e011b46353c89b8fc3127e1b24167823d92c63812112c18904ea09dc2e482251b66357c02d917503262294897823d1c4200c403d44e78a8a33ca11ec2751b6645d4452912f032608f4377834d124908f613a8db300b60b343068cb8844b062413b85c9047a08942a786751b6e1a6427384dd1b5d19d6112854f0d8e172402d9175114a3f0c897893f12c6358c0c98925069a19d42da8e248ceb153c37782cd197a1836015807a844b1b1c2e483330c1a1bb437384db09aa19d434c8679071a45d445188dd0f76202c1128e170f0238da112c6ef069a24940c982248cf336ac6d382d31b6d183649f8945128e3f0c824912f22ea352402c838f03260f242da834d0dde369a11ec2770d8e06242e487b104ea08f4199860d1a9236ec02c81930ede1db43b18dab1b6e136c34c86e90fda251c5d5912f1a2600b4040460d80b624cc26e84d50bfd08f62a7823d0d32358c3068db6847b1b1c373893f1f86139c26d9175047a36ea273c6c70dce139c02d892689cf251c897893f231635241c7819309ce44ea11ec4d50479153e3fd854e8c1b016c8b988a5225e064c041819300b645cc452912f0b6a13742ff423d8db214f411e45ff9c3a396c2f2c6d90a79172613a80f318fa318c62d91371f8624fc45188dd071a1b2407986e70cea1ef42dd8c788a9f0b3c73f4277831209d4079827718fa318c62d8c8d0d92440436e8fc30a7a24fc637907b18f109de3fd860f083a18142fe821904ee36cc6a48dc300b2064c36e90970a7a1af46d38dbf0b6a36bc2a7885884ef09dc36e8e711ad244040c988a5225e020c26e8e5e8b6b1354909427780b61fec3fc82190a7a1a5434b86bd04ee16d4364805b01221bac6a98d671ab6153c4a045b584ee357c7108e6d032600c404085a590b2394c2a7d00f0ecd09de13b84bd9c4212762698e5284ef137426a8e1c844b06ac6ad418981e60a34379821901e60a3435987fb0ff21a52079c7fb0c1e107430285fd04320984139827701e608940c484bd0dba425c29e86b90a46150c2a2849d19c6372c6d18dfd1be6017c44045238a4638742668e3a893b12746d78dd71ab6396c72b86c922020ba44ac449d89a2135c6a98da71b9e38947148e1700c21c042a2849d19cd150620a86e6897b098413b8189044a03cc26482730086181430580690b9e2d7c26386830979148e26884d71c2d12f620b841107661324204860508fe122425e85450a82148c2688daf1bae37f472f8d5b19de11cc1c691268a8310242fe84b10b4e16d427bc1e104f512f6204841108fe106c208830f082e0ecc27b84d71b5e375c6fe8e5f097a396a27bcd571ba636ac27b8df68a47354c6d38df31b9e13de880838b031e46aa13dd1cf15862c740fe8aaa847b150c70b4189831203cc26481f7044a09dc139826104f61fec3fc82190fe21af434a86c30db213dc29184d10479148e20d8411061e105c1da8e311b4e37cc6e78e29071a0ba45eb44f7883610441878417076a10247c3823d09a238c46d38df31b9e38a425ec38d05d212f211ecdaf1bae37f472f8e5b1c3a0e34174869d226a091a0c4c26104ee03cc26481f7044a09cc29e86c30db208f46d78dd71bfa397c72d838d05d2091c4508fc312aa24fc0c4423d883609cc130853d0db203cc26480430d7e12c484d827703ee089413d840909ae13dc27685a705ba08f227bc41b08220c3c20b83b51c96374c6d58df71c8e0e341748bd7237608f682c823c848313b473d422584e609ec6ed82611b6609dc12082251b6638046af838b082e10441d9841b0a46154c18784f68a4736cc7008d5f0716105c20883b308361502120c27b04c236cc13b8e0101e61324139841b0822105c0fb8e71076a0e3412085230a830c3427bcddb1c02102420884f68a47090413d82611b6609dc70080f3099207dc738838d082e10441da82731bb6106c2048553061e13de23f84bd88e62f3a120c27304f6376c1308db3044b0ba411240f381e609ec2918fc304ee38041308db304e6376c1208d5f0ff21fdc25e8cf305ce017c3c8824522e61b0c1c085a51ce112f613d826104e609dc0798ddb09ee148c7e18e011b661fec20d860f083a) (ReplayFast.packedGroup 6 0x86401680510dc2025c29e869703d208c43748941128e403c89781131be608446a942319c42357c018850b00b224da0f4c55709de01e2089c031222d0146015821900a2035e35f8096816b251c89781a501050146028802d000e00ac12f80d70d7208dc11a8e051c4a39ec25c8941128e403c8978275016a0844041858d1a6619f46b140d78056086404bc7fb0ff208e2028c02b04c61fec3fc82191cce1b8406b402d800e00ac12f82630ff61fe410c86c30a7a014401680d71ccd00b6015826304be001c361853d0432014401687fb0ff2025c06bc6b90d29025e73d86ed1282403c3b38e5680a30144016cdf31c421b1c71886ed128e44bc1088d530b9a00b2028c6710062142c83140078056097c12e826301e61fec3fc821918fa1b8429e86950d2e1ae435e8231046e32046358c890dda25148248941201e31bc24580750dc231e42928591229a31cc24a8007006e13fc6278543190a1b14633872f0e0224e43c78c8d00a2409c8e2838110f2316a028c41b0822438c189404d8062483a016c7f90fee1b7c1d887d4805703cc0158051005a318c0268da71b5e13543fd860f083a18142fe8219012e370c84b86bd1b7e41dc3b3409789aa1a7401887f90d8e34e43ac89411a26403c1b58275229a16348258dbe809b03cc0168c63005609c4028841b08121afc0268dab05a6464416e83e90ddd01366d784db0a7a1b646dd885f109500b601680f3005609c46338051009a24fc7e18bed18a6154c07980510d9200b4015827118ce013449f8fc317da314c0f483810ff21fdc642914f00c2316c04b85c51919025e01680f3190a044c648802b04e2319c026893f1f86453c00082e900a2106c208830f012e254436482790fee1ec440587eb04da2fa406b8c810f120b4c637411381e600ac138802d18ce013449f8fc3229e000417483e9012e31e44a188b71282403c3f28c89229a31bc08986ee812f00b4079802b04e201441f48c790992106c20484d109ae31bc63986bf2322025c37741e9848e0ba433c404d80a21bb401680f3009a31bc02886c909921b9c34c8c8103d208f6639822589ae31e2026c5c900a100b60168fc3127e227c8078051005608940268491047a38ec2ff84db10950896112804d809a1fe41b686bd0f5e163412282758d3a13548b742459c3a08f626e8928844b153c34c86ed099213740f48e56809b1b242a0402d80b601440158271005a137426a804c8277374c5f6914f0275067e2a18e288277391c2a98cea809b375c8a785fe805b0144015802d009a00c406b402d80a200b409d8947225e013401882fa809b016c015827100a200b4026914f17da38a42a98ce68277105403e404d8d92016c6e780310d3a035c6f386eb0d3a25044a3900f225e45bc05a85b50b1a34640c1804d06d604ec07d818d1a99035e34e87f906da1af43d7858d23b63fe403e402d80a200ac138853d005a035c36c884b1bc5035e4a3912f0106069c6eb402d80b60144364802b229e179406b836d06d63a1c69b869b005a062613a86e881af016c8a786bf0ff6183c20e86050bfa086406b90971d11035e02d914f17da33ec89b8d6500de035c90c8cc081af016c16a809d1cee411c43d80fb128e34dc897802d00fd014601582791b6603cc63e827107d2035c06c80511c41036624e8c7c81af0fa413c80f318fa016c1388ddb0ff61fe410c80511c4200c403f885910ae403c7e1914f1cd61b6434a86970d724234733850b0a8638fa028c6ef0a7a1b6473582a500b6035c6ed402b81e6104420b8189044a08f433a85e3051a36cc06c83b51ce2067c028802b0d160914697402b9ce245d4452912f00b60b3465c802b1ca606ac03d419f81b239c41c6860f0bfa38840cf8333059e0b3473385391972144c605419f806239c48ba88a5225e016c3458d2f033e1274040468b97561fc2122c19f12362494736834d2511036630280d9043217f43fd860f083a425a06cc0f30d061ae435e82370d7e08d47338e211cda016c3fd87f90fee07dc2e684c90faa0e0406c91d3048a1b341718e6b0eb61dbc27740d98062227c452900f225e02d406c80811a5e163433ec18321d1178e10c85e28ceb08f4079821918fa178e35983738ff61fe4830423d844a062407986e3051a08f41b98c6318de1b2434e85e30002017c62986750dcd19e62a98c848ceb1b244a0900f01e619d42a28c728ceb03cc5d79083189e13fc306c049059a438a2f1c0f30d921fe43fb85c9127e3f0c8b991d3191a0e042e245c98d3a153e36486e686e708f407986e3051a08940c4821906e6369c02d86c90b9245d47e1893f1266136c70b89631c4a1de42a745c98ff21fdc71885c90b9a1b740fb86970faa13241c0824a86e7135483b822506e6135434e860d225e251c03e85e28c1b08941b985e300b606942da45e39b7e1d9c6d7437389aa1a743fc86bd0bc61b1c3758941127e251c8078fc3225e45bc8ba858d0f5e0dcc689819f0105178e35e84d50d3a1fec30787f9083a18142fe82190d2a425c36186eb1282251c807912f22de178c2c683730f5d178e6e18d3d00b6067c2da45c98ff6183c20e86050bfa425c71843ad8356067c6954277a2621bb211ec53d0d861afc07986e3051a08943fd860f083a181420885fd0fee105c10c823d18c6085c84b86d9076a3234642838d04ee)) (q (ReplayFast.packedGroup 6 0x25a010c0551d2a181420884170c16062471b80211ada173c2dd87071b8e0ef41ca8c0509a2134c7398503192100860c48e3700aa3a5401081011ce6026426982831921026602a8e950312040473986d50ff61fe437b80990d2904060038d9d1c6e1aac01e80210ff21b1c26880d70eb241ec7498d4112820dbc07d81af201e05e40f480470b1a4614080418980aa062437086d51ce6091c039827700aa062437086d5048e371c26382fd192109de01084dd04ee3242123ce951ce6371c6b685bb072a21b429c87ea8313015474a80071b3a181430581891ce61a7c1238d39127e3f0c3388d6d0b9e44dc3838dc68ce3015474a81891ce6001c6ce869f048e34e44a0903700420bf4648802f122e131c6e3821b012e099435b8670898f001c6ce8e951ce61a7c69c802f128e44bc6da42fd80e6008413bc04503620252123c0551d2a062473986c70042137426b8c911c9e150c27685451d163a0c683896304d624fc6e38fc305e6017c124418980aa00843fd87f90c0a182c35890bf0d2a4194263801b09d6173c25980990bfa1f9c7dc81af0312177c37d8a7483131bec4ee40998df6295a02ac021077e015404c8e7280ab07dc6b680211cc60154648826b1b8e1b24030805d09ae13447278e370a8613b42a28e8b1d06341c38082f3235101760fb848080ab398c0fb8d6d032a001c6ce802f09ba016413b4021800e367470981891922008402a805d1ce61a7c12381f71cc635b426e8059048a02448978dc7128e437c375828f0d8a0bf4745453990c63502123c7f300bb01743f786af06e6017474a81891922384c73181ab00aa001c6ce821b1b8e0e344928a3f06ae134c6a088631c6d017670980071b3a1fec3fc8409082e1b4c37b87d900ba1a54749837706b228ba02ac24700aa1c1c2088417129e07dc3f9424780aa086c04b8e13000e36740c48c91005e1abc3588e931c6e47d444c88f30ece398a02ac411082e0ed40fb83b2804301d402a80211c261fec307841d0c0a17f46e382471d2a01cc84b8d6d1cc61bdc3fa86bb071639cc4358e36848f01cc70980071b3a0624648802f1b8e01548b988a5225e35b40c9807a831301a41238dc703121fcc10d8539012d06261238dc70dfe01741238dc70dfe086c73187fb1ce6134471b81890fe91bfe2088605030e086c04b81f70fe614e635787ee890318142088186848f14e41238d6d1c260e2c2088417047e0ecc3fd87f909021b7437f805d0dee28fc34a46ff847e1b3e0038286890308fc00386050c16173c82a8286848f08fc70985391bde10242088481082e091c45188dd03ee3a541da86cf071a1fcc3fd87f920aa1b542dc87bd0f1e3a4c357869508e628ea123c1f71d2a1b3c12387911d16154c68345399c26001c6ce85390dfe099c6e382811ce61b240348e6309a238dc02284ed012a3a0c4b18941127e40dc7e1907d220235040d68d6c8dff1bfc3b182811ce51d8e70980071b3a1a7c36486eb128224fc81b8fc320fa44046a08d6d0e4f010438ac06523691ba64a0807c8a73384c29c82811ce61fcc37486ff84ce371a374c0071b3a1a7c36486eb127e3f0c88081f71ad914e672782811ce6135c73141019c6e3a0c0038d9d0836183c20485fd199a0b7c29c82bb23e503f607e810108023eb236fc57f0b591b46209840506e90aa615882a887731a1435b853280a70ee402946bf8032446a359c7b109d11a9e21c83311fd51a8619a903c8d33208c920468b8656169233ec33707de48d233dc8390df21fca33cc43b22c519d60038d851afa16446ca46719d060acc6f745ff800e00341598dd28b93106c2e445e5906e19aa2f1c61f0af6043c4964239907208e2292c4370a49173634e803d2231172600382d88b8b10ec7fa45a5887611fa2aec461105e49222a7c8291a69150623683148a7b1eb44c64525879e457224ec4370939148623692988a1b0d04233855c899310a48ff44b9885e3f7c3b9449d86820f3c1bc449588be494220ac3e917150f364b987728763119c42643af8c6a0f321d6d06b0cc10e06314856520fd0db62a3866c86d71ebc3fa42fb88be47c216ac64505a718ac33442cf8d3e054c11442cd8bee3eb213cc3f3012909d621c919e84271e3c1094271886e0eba136c03f1729098e3c8867b0e29091e1c682e9048d084e354803d1b5a084a12fc05709b601fa122c059005e064c04042398876491a11bc43b0d2108c60d183c88423143429041e9807a476a0c4c6dd2289044e333883e81e71b240c440d98a4a403c4a0915081af45347fc907a816b1fec3fb82fd1b99013605b8921152100b68e08a91163a0804561402ba3ae2a4458e82071555001e079802b04c6001c370853d005a036426a84d118f100b66378e2109ba3872003c2190056025c11a82370d7a044c06b802d000e097c13181e904220134015826304be001c10c80970d7a035c0898237046a07a40188e6d1abe01642d2807e809b02d46a78059009a44cc2a18e08816b02d437642119c7e37dc6ab9029042107a62fe860b0b5a08c40188e011cda394c0f4894b229908c601882311c1637f483b914c846307a4814808283d3060c87483ac8227035c003802b04be098c6f98e210dda251c89780830356387206bc02b0432035a028d1610dd900b60158219005a1af404b402d800e00ac12f826301e6) (q (ReplayFast.packedGroup 6 0x6bc0e0806507be05dc2a98fba8383251c897893f1f86250481b8ddb000e35d434f8da11886319c01781eb04be245c107822a82b310cc0ac41138c0a17f43fb847d0eda044a0d0c0070d3e1a6c6ca413b847a136c26e8e3a8203004c0bc8021027604043b680b4820318142088ddb1ba6154c0808474827705e400982650275050e8e388e68277001c6ba82151bc6376c362869f1ba604ec10d809704d647646338941206e050c017822b1b9e1aec35b8de71bbe1e1c3808a590f3d050e0038d750d3e00f488c850b1bbe1ad46f381c11bad04ee1328ddb1ba6040626d826b18cd00ee90e86c902a5004e01d8069002600ec022827881b317f43058f28813336ac26b8dae8077004c0bc8021000e00ec04c810101b236241598e668203001c62f82b31901036618c802102f2004c01d809901a2136c595860508221e1c2a9847481a317fc7214099800e034406c800d18e61a7c0178917206e250437386c7013103660688319006203640c486e100ea0bf417182252149036626d8ad081a3036401d80071b12399c63e86a5005e422444888951f86253445b831f05c6034427f91871cd6154c36c8cf304c60402068c04b063200c420484b1095e1a24341813b19e601bc04e869101a104ee17182e7020336cc03a82fc81b300ec18c80310c1e17f429b80f901b238fc73387d11971036601d83190062036407c8ad109b6089207cc00701f204046c640f985660ac465e40d98632001c0068c7319624874154889105c63f0c06c8dab01e701d437082fc81b3016c09d403b863200c400387fb0ff21adc392872b094a0a22018c0070836102416b90c10b91004e0bc80070ff203640188d891c7e388401d82a5002631f42678c4d00b636cc10d86e10e322caa009c41b0632102400382d7054a3624355803d2112226447980f30366394c69784cb002503ce01f808380d2025201dc1790062388471f803b00ff132c729403b82f200c471080071b1238fc06c87fb00fe00ec39584ff20ba1e3201dc1791ca6001c6c486ab007a31142fe87f70c161ad438e92af1cda45342c888f5007630b461a884f054e0abc920822b12e20d5446b845307be300a03fce530ff617f430587251e5e4abc7368591186500c606c83190042001c3fd8031001a385c01e807f1c8e1b1404185230b9a13fc39586b51c92035c71d4083800e003470b803d054a245c81b89410a4644ca03fce17000e00343fd875f00fe31cc26a8083054a1a1479784ff1c921e34807894110ba02663ef8e4a810713543af8007001a00f43fd80f9122e13fc44c872311e61ad472487671c7501fe03f841104ee020c2a992aa80ff001c20d860f081217f404c403181b20c6401080070836183c20485fd01e61334018807f0ebe295c04180998a662ea2041c0690836104413b8283007e105c305809d2286025203fc4cd00fe396c30285fd0cce252203fc07f0d8a133434e80070fca19d481a826b125635c203fc6c5099a1fec10885cd23b213fc4a0903701960a9439586b500fe479c09b407f807a183c30285fd0c16331406b85068063008406c80f3099a1a7418c80070ff6106c30784090bfa00c429982d70e561a1435a875f00fe1b148998baf1282327404c8cc480ff001c6c88211198100c6010817901b203cc266869d000e1fe40c4803118be01fc642814319120264838407f800e317c01e87fb0d8a44cc2e6894109fe40dc06582a50e561ad464480d718f100c6010817901b203cc0c4821b099a1a74003803100fe1d7c6c891331282403c04b916f0d6a19d203fc4cd165500c60108179031213345958031099a1a743fd875f03421b1489985cd1282251c27f900f206e44bc0f480cb0456020c03f82a5021e016439586b50436183c3028555013a026469d8d6705ff011c17c42fd87be409a0d0c21b0c1e181420880970aaa1ad404e8e87034234dc02382f9030d062618c8007051103ce0038d7d0d3e062415282b1195a0bf46d382ff18de136c01780f285ff369c0038d7d0d3e10242fe803f0a460ffc6738063012a43ec0d98fac85fb0bf41358c6e85fb181420884db0e0e436c23a929f01de055a0c4c0071afa062463784db005e42ac48b418988360c64204800703120b5c3028411007e01a404a81b10a46061a13bc7fb0fee1b643ad418986321fec20d84110fee062463782770db21d7c2a9875b050709ac186427784d638a418c841b0822369c18782e9159106260038d7d09b600bc5e089170ebe40dc714894121d903660bc8021000e03640c487e50d81062671085231c42001c6be8e2505661a9470b85fd0c1e14c420d831908120b643fd87f9177a2f0450985110f0e1a5417f8cad216a44b46d383ff19cd03662fe860f0a620c640bc8021000e062435182770d820a0c17e80d9001a17fc01e92b881b30bf400384cd048e365406c8d8485fb001c20d831908120b643fd87f91b1238fc159850b178e285c3c382b78db21a52141c5fd0c1e14c4003841b0632102416c87fb0ff21b0c34a82831b1238fc159850b142d0a0e10d86c90a4636ac2858a5284ef1f9401042478d4600f4159893a8313390c73384cd0fca399c00387fb0ff21b0473d81890d861b2434a821b1b6d06260038d8d007a035c72b41798fd20082080c2b71939026601e900f206e07a43d0822a8043008473140558d76) (ReplayFast.packedGroup 6 0x27423a400f8012003c0098267000e36247008db3210e01040228d2f1c420d5c19f8897209207dc738838d0462394a009c0071b12002470080210812105c6af8013069a0ddc1ba88631c42099c355803d1b66018411588911f8645cc3eb8e708027003c0038d890012380400983571a5e01040414013801e00241338d5f1c02104420b83b31b660e2c0c78b5a801f0084004800f1c7e001c6c48e010812181420885fd082e004c0d683751a5e394c33383570cba07dc73882671b660ed41c68bee80270084004800f0c0a104424480130eee1db409b8e671c7e001c6c4860f0bfa018c199832d21ce32e429b823c802710443028187004200240078e3f000e362470084090bfa105c0098e211ca6199c0dc865d10c60ddc736835917f1004e03f8e3e801f001c6c48e010812105c3c085431cd6004c007837706ea218c0d682671c42357c6d986ab007a1b3453390dc8027001c6c48e010c0a104420b83571a5e06b41338d5f09120ecc6d9838b172e079c273400f9ca610242fe860b002606b46978fad001e38842d7859317ed004e7008411082e357c13383b31b660e2c579400f9a5e001c6c4841b0812011427680d91cce149c65c82df03a20aec5bf40098012003c0bc8021002631f413e800f02f20024010801318fa151467985431cd600e46d981011bb61b3486c8cb88027001c6c4802f0026376c23e87811ca61f943ef8e6d1ce2069c35485431cd61b2c1328db300b601ec42c8857206e3f0c8448249054a0b8c19c4013863200e4003807706320a22007c04f001e00240bc80210026001c3f287df03420624080805f1992370c01d8d9880bf150c0d083190836104418780070d8e1b9c4a080ab206e017c6b840ab8d8e106c18c8409000e0b5c03481a10a86250449f90371f862fb489b80f301f202ac089921d21123304000914e8227085c0038d911b2a0ba4380878f141a24e2079c00709da03cc872854519ad040603483f31b1d03ce30786050bfa182c28384d1195902ae0038d631b1a06c490e8d8f1979022e3ba852880bf4874650404f801e0c6400480398836104481680f2806b18142088474801f00240bc8021001e00d46d087df08361814208860b0e0e173c81683a302ad00d6003823f051200d400986c91bae13446e78069008a13b46ef8963128240dc1148ca50a4e363c0d980d8801f00840048035001e1e043f287df00be004c027827d0071013e36484dd005e135470e85431cb6013c3e280818a8a33ba027c89f1f8640dc49f908912c60a945aa8e5680731b2401087810ff632246468c790f1e13446378543190a00e481b894112c6320435b808a80731b2410a803918ae013c15c8c810e02258c4a089c71271017e004801300be09946d7405f89ba099413e8c62806b001c6ba8d850026001c26e827d18bd004e30284110a8a11d2004c021041e0024007c7e50341002601a8021002604040bc811302ee083c02f800f00b60efc003800900fa250449f8947206e3f0c89781eb089e1f7c6cc8c4b005e08ac48b8081067a4474463839b032a397a004c20f0042004c0808179022605dc01a800f0dd200240a8820f0042004c0808179022605dc01a800f0d92085c81b80ab127100260108013020205e40898177041e00d4007805b0d92002490541518042004c0808179022605dc107803500be003c1c883930d920efc3fb878f0f6a1bac49f87e507de3f0c6248e87183207ac1778429212611ea055c021002604040bc811302ee083c01a805f001e0e441c980ab077e001c3fb8151051211f460c842908f62394473897302b22f0c1998c3682b30a5438690f711ad054636480070dd624fc4a38fc3225e07ac39882971c8e3644623802f0456245c12f8158801f001c3fb8d711b5636ec6d082150d3e00bc13186c508fa47640078941128640dc46d87df122e370c152815112721c046db87770d0a20fc27f86530ab505463c787e51b7d017e01a820f02ee00840bc80130202044c003805f1b2236ec34f805b0495017e01a820f02ee0084003815100b6089402f87df1b31054610786c5006a05dc08080130042001c3fd860f0bfa35c46d58da1005e47644a08947206e44bc48b825f054a098c02c8d4904d6328411481511b6d09ae0808cdb0042004c6d0847d02ee10242fe809d21b62c1c4d68b1507ba39bc7e880471f59098e0038d71005e1b1490442258d8a001c02d91d31f8624fc42e805f0fca365202fc69f049500d6055820f02ee00840bc80130202044c0038c6718c6321462f869f00be314c0038c5f0d9247644a09037006a027449f8fc318e618142fe87df191a44dc62d87e51912199c63c80390cba315c52a82fe806b001c62f87fb0c1e17f462780350452245c64082a502a31ddc1dc87248157083c0bb802102f2004c08081130c1e18140a8855480bf0bcc02f80aa82a31044302818700c606c413e80951b42374c6f18045007e373c0a88ca4841f004c0bc8ddb041e05e40bb8224847b144415d8ad2844b394c71f86050bfa199c32e81a716ed05de0bc801302ee376c71f8e5309b2083e13e8c7c82ef004c0bb827d0275070688e88e682ef07046e941138226376c6e981770383135c6eb41778226374c6ed80071aea1a7c6d086c90e5e181420887e50fbe1bac6f38deb128224fc81b8fc3007244dc68c8d4d01f6)))) (q (q (ReplayFast.packedGroup 6 0x68c3ac9037056a369c4a08471008a0364375883f0aca0262002c03b0e4e002c02f86c9000a01fc02280d90d76421c259818300c2135c6fb84850a4e0b3c65440618b1a1a7c302841100fa11d44a290330bd219742a28df6800b105c208803b0e4e001c20487d7076a002c02f841b000a018403c804501b2421c04084d71a4e13b42938d3305be325c15d8bb48103104451f8d1721b501e669184d1181101861c687d71a790016364869f20fa068c1ab8759112e40dc8248941079201f41c684d70fae392c71884ed12c6001202fc007082e102439383751bfa36bc695835700be0e343eb8e5e80bf104420b81f7076a2bca01dc00b0ff618142088417076600ec6fe8daf1ab60e2c880889f201e40dc83e8d2b10c6387401e80cb054a3cbc72b91171c7612245cb81e7010100ee208800b0c0a017c6d18d49032e00ec689886300f2369a01dd07d06ae225c82483c90fae00ea02fc411082e0ecc005805f1a9e018468e87d721d6383203fcd1d0eb237ca030c6050822218c03c8df280bf1814208805f00c2342c4318d5300f313440c34061a0fa068c1ab889720920f243eb838d1ad1017e34f86050fee182c0cb838b00c244044358091113e228c26b9037209241f41e58471107e1f5c2e7805f008a218c06c85651a4d017e71885bb1619002e0038d710d9235e46c287f700be35143938d0f03461d646be804501b213fc3eb8d99071a01e4451894510d2474c000800b12c6363486091cb193901e6824807f0795017e3648007071601844358d7d10c6343c89c87d70b76366202cc00f0012001c0d0805f1af235c4364807900b21c9c6a29135220101e60038d791ae2361403c8d45032e0e2c16840798dc601e202fc009001e1b8c03c805e80ff11c41c0883e80bf00240078021082218140c380690c0a104402f85570a86122404184d100fe368c7048df31a9e1214364806112c6250449f90371f8608a41248ca905c60bcc8738ce280ff105c003840906ee01fc0558dbe80ff001c20b840906ee01fc6b380ab86b22c0203fc6c9032e0e2c86e88a31f86412449f83c900fe0d6427689631cf5020e20884170766001c20483771bfa36bc6ad807707162fc202fc0690ff617f43fb805f0db21d6c5af832b222620fa03dc07709ae020a02fc52300d2001c20b840906ee1b8c3fd860f0ff2181420885fd0fee1224333883f0fe21b741dd88b906620cac87391ad0b1e1adc01c805b179201dc32e80828073395c26b8e42801f003c02f8281007101de6fe83591cb9016e5d8871317e500e6007802100be002402d826900721f8c644403998c6001c62f8c6b0ff61fe42048411082e1e741ac837700721f7464640398f620e341da8a290071016e007805f00420024134800700ee3614055807b00b63652055c0071ae235e420d8411082e1364269800d1afa15142a186b10fba0dcc66b83171b220ed46cc82f3071a288a02dc0071ae2016c6bc80f71afa1ac40038d711af2104420b87dd06e60ed46cc838d147d01de007805f00420024134802f00ee01ec3ee80f901b6397c70680ab1b85036e01787dd01f2105c20883b5000e10241bb80db1bfa36bc1ac838d17d5036e36a8007082e10241bb80db035603cc1ac892481f3382c72e8dbf1d1a21c4858917481e736fc1ac831d145e369c358837281b700bc3be8e0b1b46016c079885901b503ce3fd87f9201e45346f986b114ae1a52055d1f5112621c203dc00f0fc6008203bc00f00be008400486d50fc609a43fd87f90822105c3ee86f7219a42fc82a85b900ee02ac03d8dfc81570dcc00d8007082e10243f183770836104426c80ab1bee368c8c885450a86042416f8ca919c60c5c7048e0505760bcc56440ab835602ac6df8359134102ae0558e8d071a2692055c05b005e22d203bc07700f6134c7168e31123a369a03dce5d1cbe24746d7405f801e017c03d40839bee0d64724407f9be60d64716407b8ff200243fd8285007101de6fe8df309a631aa02fc00f001200840038409082e017c3f1837680bf0084004800f00be01943f185fd0c1601dc3588045096646d42d840778fba1f8c03b860b0bfa16b403f8083011602ac03d84731bf902ae2398e0a811711cc6f9407b8b2228c403d4083800e35d46eb8de71bd6084c6e7407f8822102423f8a2b00f71bdc1b9405f80421f7402f40778fc6016402087dd0e2a017e30586050b9e140a02cc00700b235e46ca835b1a1d0166850835906ba3472027c00701f235d465282bb1bbd00ee1c78dc280731bcc8d3400f8012008400780390076001c20b840906ea376c700841108fe11cc57a403b8072004c00382871b1238046ed84090c0a104423f8473007606b40c38e53009e016415282b31cce430471084cb011638fa02ccddb08e6060c0038d89159e00c471082550195013e6ed80071b12106c2048cb905ae0ac4567403b8082019c04a4039800e36247008013050e019c1ab8d2f06b239b4302860b007206b438387d70b9d00e60038d8906ae46746974013800e0a3a007c0070012003c14586050822004c0c38c7d002612f410d80971c02357c0c98059000e362401786bb116a39b2009c21b18fa01c40fb80971ca6004c26980388027380472980130073388435d87f0802706ac0038d890c0a10442e5831d1a5e39b407d86b51cce0c8465c8047004e) (q (ReplayFast.packedGroup 6 0x1de18d909080eb1404469405b88ba016a030c8211f25015621d862b0a5601547d6405f8c9e01767dd8da50d21016e1f7868a80b3161c0b785ce80af008c00f921680ab04f4017874c80a30a6405d80e724b1013e1f581b8807b16c44fc85ac807718ac42440398c56496a01bc753071100c60478089004d00be04e82fe80533eec20081e080431f242fa40138e060ada007c79320be1eba006c56510ed002e2bd86330b7d0026324839e800b15ec001c61f1259000600080050436003c3718009012e1aec3f8802f00b9000601780050436003c00480011c3a025c83880071b0a00f434f900f206e1e34065822b00ee1ad43898e56800300bc002821b001e002400380970e0e1a5c2dc800b1af235f42878d0f0026001c6ba8d7d00ea086c04b860508221bb44a0893f201e46c44a8800d000200a40018037193a008423a841d0822027417c81f48043001c17180dd19ae03bc86d400d800e35f434b91db0cea1ad46c69117001a150c2a28d9119ae1b1439c4013800e35e4133805118bd002e002802f001e0024010800b0436025c13380130d2e1c1c37180070c0a182c3768941128e403c81b912f20fa00c401c803d03d24234065822b09fe1c4c44482a5170e1a143608c811a661f5c0d585cf0b6a2de40b5815f00ae04840ab8c9319ed00e663781ab048a2de46a9816521b500c603a87070dc20cb4813860b255a436a009c6971be600f400987770f021db47028df71c12142c3629118802700f434b80b51c121b1406b8b612232382c4a086b5206e381438980ca80170014017800f001200840188df30026002c6e58df30076013c7048039207e32a2027cdcb1be6001c20d860f081217f43b5875f1bee381416c85310566142c5de40399c1200e43628775048e381201dc7fb0fee37345f08e0905d61b1481f8ce323ce32a2005cdcb0836102420885fd0fee40b46fb8211195200e43a5800a8073382409b86c523cd004e37180128063003c3718009000e0a3c00780050436025c34b802f0dc6002401c803b007a432c007802f0012001410d80970dc600e401d87070dc200843028411069a00c42e586b50ff6181430587d70f4a173c0278055008243a202acd331a3234f43638246809f182c88890da8077001c20d8409082238b46e786b501020acc16c8bc11f0e022c5db40398c0a10443ce80318fe207dc0c3402f800a086c00786e300120084003841b0812104420b80550f3a0ddc01d802f0a46025c2a286c10eea00c426e84d118de35f403e8ce704ce0d646e7902d05d62f32018c5230a8600ec02a869b000e361470e8e5b007a1b140a991f4805f0084004800f000a00ec02a879d000e105c20483770436104401c8d8500ee025c35b8e57005e099c6eb803105662ec47c38473175900be0038d85027631e42a1802f1cb647d4362903b12c500e626b84dd00aa1e74003841708120ddc10d86e3012e1c1c35b8039009e04ec13380d1001a391c03d80310fe22ec43e7874b02ad013e03a87070dc2001c20b841b0822150c02c8c848073086c04b86b700ea1c1c37084dd000e105c371841b0822013c640803900b30114133902d00b1013e36284d709ba00ec02a879d000e105c20483770d361c04027813b18be15141ac8c5312c6250449f903712a208a41139141189e0a9463385270f02016a027c72f0436025c35b849100aa1e74003841708120ddc3718267009e00c4068800d0f0e01ec5d8403b8dc6001c20d8411082e37f401d84d709a201a4370870704ce37dc6f9902d008a01660308d0080ab086c02a8dfd1c16134404b86bb1be5015602a80590436017c26b84d100f201fc04b80818d761ad4712407f9c920904716407d833e148a03cc05f09a2135c02a80590436025c0278e490d76148a027c00708361c24204826705b21c1c10d80970dc2019c37184110bfa15148168d0102ea01e403f847f1f5a01f42b287cf019e1fc402786bb1776022c6e7407f8ada01f620484110bfa11fc7d6827a80f3104420b804100c3043404a405f80aa016410d80071b0a397434f805f0a46387404b8543007a151435a8e5b19de395c362870100f2254c81b840700c101e68a0806184ce375a02fc0071b0a1a7c10d87fb0ff21aec43186951a561b0c88440558436137426a8e5d00aa387202cc21b18f23224268805518dd001600786e30012001c002828a807737f426e8c6a806b3fb432d4005801e0084003860f0c0a17f4305800500761ddc3c0833300b200d402f8079206214dc0308b23193901862fe860f0042001401d87810eee0cb419980350012003c02c806300be01e429b860b0c0a40c43b680610d920cdc18c84170d3e47644a090370cce01f404a80d90b5e205c86d91fb0456125c60b8bdf180e45c4618407d811a00aa03cc4090bfa00fc7d690fa80c3001c6d18d711b6e36ec4338941206e41f4689805f8e4e120201ac021001e001401d803500b30cdc199832d0f021ddc2048605082217f429180450cce01647dd827b03c23eb4034809503be045425988470d124a5a02cc5fd0c0a199c022841d0812104403180590e4e12240fa84f680b3183c20485fd1f5a14d406c403b801e1b8c00486ce800b003c3718009000e0014143400b88fe41fc41f4005801e002401087f700b2002c34f803b0e4e017c3eb80051b86368c68986c720fa) (ReplayFast.packedGroup 6 0xcae245848f091a187c3d0832a861f00448ab41338266264211bc46d063e277a0c6c2051399051e319848f0b7a0c3c42883fb24dd04ce0c681470266278c0a489e908ca3562099c419031a04cc0a38149046e08340a089f7147a11948f54389877604e211bc141028e08dc7e58998846f0504037823722ca27fa1acc82313950636099841907120d641068999135606344dc43c98ca206121ddc58304d50e261ac8389041a27aa1c4c9e30c320e244f88651091e18cc2df8915119a20bc703814b13d21ec418783fb0122085c4f3438987760f221acc633038a18641c44321843621f20ccc62314c1063621d845f00bd061621d845f00b904ce1c989c30642122c0c28e19064206142c685b9033204cc0c68c7483330c840c283d3031b1854245848f031a06641ac800a87a7138c63a413380d204cc84d41858c2a18e4245848f07a60e24482818487fb20e410b43f588be03cc7e6432186420e4c1fa8a05141208341fe43f5880e272c23a839307ea11f610689aa88eb265420dc217058d101e20384198726270a203c407139506160c2859a880f083441789aa87ff10ec22f81a087fb281c41989f687eb11e453b43dd906629c21e9c48f091a18e4469430f891e0c3a1e5c62307110f2631c8388877b122c24686230bc249021ddc1c313290e262478388877325842a991f8876b13d4372857f039a072c26183b38496009c25585ae87470004309439f927a0e56236827c872748ac4e343918a8a4a6a1c7c48b091e1dcc3d0909e861f0c3c910438d822a0aba1c5c48f091a18e4453860687130c3c48785be86e74904389897911ee14621b7c79d100a1c244d84359921e096c2cd43558c8a18ac33543218c760714247848d0baa01f44878320867f13e4125432b9d022362190c48f028e16fa18fc64d1a590c761a083d51c7a09548f040cd8592033218bc34107a234246b98026844f0a64201834705b219fc113401b898218bc0e384b70986000437284fb09fa006a187c48d091e21fa185c6f90ae213ba17fc06f20a90bf632282f98562122217ac64f09ea18c413580fd0822102424482d51f5903f60e380fd0c250bbe51284671d461afa175c44103c10b9e2058fe6848b00fc03190c90432363a00dc01b0489017e00d805e805f006c0174031803600c2009c01b002500de00d803680bb006c02e40558036015216ac01b05f108de00d823685a3006c5d241ab803606aa167c01b0a5906a600d81a8859b006c8ee42bb803646e215cc01b18e10ade00d87a48567006c84b42b1803639ba157c01b1bb1004600d80108553006c89e42a5803636f20d9c01b03650a5e00d8756852b006c501428b80362e9a0fcc01b03f10a1600d88ea8507006c4b742818036364a13ec01b1a2d09e600d8c9884ef006c649426b8036329a134c01b18b9065600d819484cb006c348426380361c6212fc01b0e7d095600d87cc849f006c953424b8036406a124c01b2561086e00d901e8433006c2b04187803616220bbc01b0d29009e00d802682b303dc3048f308287076c0ee840101e717dc24440998f8e289200dc0f300360262079c9a9003603ca09dc7c323de0dea089c713220e490207dc14308f5034621992410e263caa057c6191f0a1dca012c6270c8a02bc3c086668037271419b801b065a267a00dc9a9003604ec0bb401b81f60c64199899b052626a437d8177003626cc31880d11382044c30c91e90049034632285730bc900962248429043608644d080d11382044c0ac83f3134a0a2c1e09171067a024c84884c9136e26b4472879d1936235c4dd85d71bf1006e0bb899b135210a400d802509fe4904066897d10aa42443278187134203441e081131f9226920c3c43f24ae14ac0c3417781a205da09dc829104a270409d89c8848b1e941224247849e464a122c62f203e3ee2121c8371091090637d832d047b0a34021828684630b34244422b8b0204e2114c1c70c9215fc44d8842844f0ca47f04225803200540be421f820a07520e9c46303a506ce1ea81b281ef18b407b400b8ba2002a10bc437092908561e18b82812f0f8404b40598c96016202bc01900ad084e31386de84230f54286420f8c7a23c20cbc40d032d0086416802083ef10ac87e41f5842e090a0f5cda518b107a622785ee83c7113c17a41d39d9e39a20e8cb4f1af506ce2318900835710fc0e941a991d6078a0d3c3f507f906963ae849a83470fac7da41a1866e3e1a0cfc3e719e9067610f8d24832f106c20c419590560c2a0c9c6471f8d063e230882f0629062614c872081f703ec4d44187822626a207dc993041603ea0bcc3c1067a457a0bbc997138208144d441759046181a0acc21b043e43820a9c82d01a60db44b0415187a2246209dc83108f104de41b85aa813304dc1f98098826f0344089c98f041a2702086c33d215d042630c854e8203186441183f881f703444e040f9910e205207bc571149903ce1f7809981322712077c0ef033a069c0d48e9a81df03bc755819b1d3903be0d281991de5037641b82d481b718ac4ed40d98282407206bc6410ced034691589c4819720b42a040b58f6e0242055c5790b3d026637d89d2812f05ac2db4091867a42ca045c3a915b502261898ecf18b9020e29e903906d102061a0922e80ff0d041e9837880fb187c43f407b88d225a203cc62b2485))) (q (ReplayFast.packedGroup 6 0x1eb45d941ed893e0c2a032c0651329077626180a4831b176c86d40a5817a030c013406580ca02940ee81ed031a08a42ee85d914da063c532422993c2275c0c785d113b106360f6822913c227444eb85d113b206343e3823685eb0f0425c42298bba125a0f6c65f045210ec3ae848b0cba07b44f0818f105e27641638f170bae436c4e689cf02f6053c78684df1e1d07b62ef85d9040607b4500818f141107b61e481ec845326442ef85d9041a080c5228a4b001e27da0f6ca5b001e29ca0eec0a50c320194247848d0caa0bd44b888d303da26e42e889bd03ba14844e541ed80ca02940f6818303be4a044e589b5081208a44de85d709010bd60f6865f0c320bd438d81df024a1084401879d19360c3c5238a4b144e175c522430f85ea049430c865f03be1084401879d0b66326c0f68205136a289c25483dd13790bd60f6865f06e6081417a91e913721dcc51c85d10ee628cc29089f485eb298c4fe8a5d0a42174452f41ed8cba197c32a86190916123c24684ff05ea11f438484a703da0c3c46988f90a2e02a49409257243612f425f84c70ba21dcc5198a0f062a110467e430f83da195432f865d094e186423e870905ea13fc0e284a5077a132c0e284a52436197c259804b017612d435883f7061e27fa1fbc6190cbe0fdc401879d0ba21dcc24e812309610ef650c8a2113e617442908a1a83db195432f865d094e1864245848f091a0ef4054851711f223dc46981ed10061e7480881c50936132e5368a090ba21dcc539832b1471126e2458e33097e048c68f8595093512fe24d8773097d0ef632a865f0cba129c92b83bd098f4a044dc44a78c3211f438482f509fe122c247848d12e225e446988f70a2e02a49409257097a12cc719849b091638cc30c84bf094e04140ed882b0882287a25fc82b146d12ce940921b096512f65368a39097e2882259d257038a186425984bd13e627d425fc4412496129a25ec5d108da4a645198a71105606543d086bb1d1d12ce9408a1913fe110416f915703b60a6c090801089630fac1bd44a78916123c3d08773213a167a24eca33146e1f1c41587ea893720ac535437386e6126c290849d0c6e063c4fb449d8a42192430c848b091e12340c78a49148e27dc3188fb123d207145088a2d11a61f1c21987a1120a25c42cf8803020a20848de8fac89370dcc5318a5114da18c449e90090bb63f3405e8a5b022a00c41f8927b004d0dce1b9855d14e6174453643dd8bae296c4fd819514b1029603280a5137a126c24e88230cba26d417a83dd094b40844ce449d8bb2264224dc9bd0bae1764240c3dd132226bc24f871b03be24f494087711356100405e86010b0608140138da5133111f6245848f091a145447b897903da20121eec9bd0ba226e21b9ca4b0ba22922052c0a5104618d430c81c7091e12341ee871b03be40849408c9b0802108420480a90f3a4a64401897111a6071409a837287bb01944dc85db09350ef63b989a2877702740db8ce9007e009a0eec1c5133102960328991014a17744dc40a59046006a007c64b0eba15fc31781c7014a3ee47d685af03ba1ea42008409094e003c24480a1049d0296325857f023a04bc1c780a5097e009a1c7c64b0afe18bc0e381f31f7600a4127841122f90bd638983bc8267039417a4065826626541ee8419137a0e3c4c8882300ca266494c840103be26e41dd832b1345019630c88230c6a123c24681c5040a234c4d583f1125e25c424081bf037219847e68305007e01940af8631004e26d405d86990ab212dc50a438f937a11f441182030c6a2664325845f05f6061424489b902de0eec4d1838f025a09aa1c7c64b08be36940c289b90776268c14589b50c320e3c2ac849b896e26ba24bc20d1491125622d848588760682017c02f0911101e6cf826a87eb029419043dd8266272c1fa840707ba292a203c18f24fe293a1fac393080e0fd45374407840a12143e3840709c220ac4e3448594022d5c5384407a4fe281a1fad27f14ed0f2e41c833513d90cae0b28123009d0666920831b1fa9046e2c3816f02363eba0a3c741001104ce4ca81330656051c20c89ab040a20a44cc89c71bc2269c0cc8b5713950e3e245848d0cc241b4498899d11de110493a8516833318e424787b71caa181a0a3c38f03320e4c245848d060a02a40a38a61080e14643898a77143a20cc06080bb066a29e41fa86790c72281452081c5029e0f2a203c3930e3629a4245848f11f223f44bf89090b321e743d0855d146a29e440e849d1042181c5204147871e0c1405481990916123431989b5028e145c477855d12620d6433041478ab2271c4d7883313960d640a387b107e219ea1c7c4810726270c0928123020a066431984071372122c247859b120a24342de87b1090a0e3c4d14485904220a441189f709c22942240c123024a0e4c4e189b913460eec2ae835883330e4c30c819888ff166484e876086e7122c24689f713e627f4414837287eb00441fa4407838a0814203432b82661064195871b08fe08144d5447f88fe0caa1fdc12507f511fe092899907f7077c49e83fa8657106419589b9133247a44d183bb104220a41ac82c7135511d622f827c865710640e2863323d226e419589a2880f29241958a2c87f74a0420180bd0de20044013840119d207c21e9c46904d207c21ddc61f071d) (q (ReplayFast.packedGroup 6 0x10dc93244a788be0a0e41c924883fb1ea41418037806e07f2252c6870d1d0e8e31486630ade0e8a251c62b074e110410c8fad003a0e3224fc1df0e8e20ac2008c9e874f11041d3408f84fa158c251808f09dd123e04681be89170cc42d244819fda1dca239c0bb0bf20abc0088102865f0cbc801438b89e60e2a210c3332189106e327893d0c6204cc777848100510c7621e81c90682058c232929d19860b3418e42cb87e2117c63b882f1246126c8cb827c858b0b14165841e881f17dc5ae43f782420304182439f8c8a11b4863851e83eb1fe482d406580ca07d21c5c0650d010dbe14d82b086bb1e7420743558f4e1eac142431fa43e211c4b34047887e011a0e0c97322b6070484741f78882017a0e0c5eb03ed0626194818881130ca414c844108d2072438f8b511ac2097c189808901d2038c0e08c8a85eb09a440042e989fa37020fec7d7144907062fe81aa82a7115c8d941379b520a2a089c36f100503ee2ab80dd90560fda01ac461105e4942012cb41004a0ccc06e4025806a037424787691636044c59f8837006a037418c80fb02a63ce40128b43161a2cdc412844d026e49dc17a8afc826f11cc33640fb95ae10cc01a80dd06322a3c1038aa906aa15cc3b78b2f094a034c57e8b43078e209422680fa82272c6c56b8433006a037418c820d0c3220a418f820b151e2d0c554844d02262bf41ae813715d61df46f083f3161a0f0419e847b099223943ce891f03d1044e219803501ba0c640898293084104de58d831f168611341058aa9041a2a3c4148ad7086600d406e831906ba2bac1498de107e6044c5868afd07820cf423d8e0f038100e6417841a806b0ba456080dd063200d45a1803907160e7c58d820503fa112c59f8aa924ee408457e8b37026e12e21cfc38b006a2d0c1748ac108720e7c59f81ff09150e7e2309264871700d45a18ac107162c6c10281fd167e01e4554438b95ae00d45a1846105d22b042ae882f155249840ff838b15f900e601a8b4305d2208401c8b1b08c2452c1cf4039904200d45a18ac1040a07f459f803915510e7e56b803516860ba41cf848b8aba2aa21cfc82105d200d45a1846124c22bf456081ff07172cfc321888f24862cdc3148889165d00d61748ac101ba0c6422c839f0916123c58d8205167e49dc57e80352042086459b84b9077e0f047e08b0c806b0ba41cf8ac1091e2c6c1028b3f24ee2bf4214848b08b2037418c8ad7006a2c341e0847b11ce25cc920838a806b2b5c5a08ac1091e2c6c1028b3f09160ba406e883707c219b43bf85730fe62cbc3d880352481123e5a0833701b9122e1cf8823104a2cfc24f8b1a873f2b0455481fd163607fc1cf8b3e88e72b5c55480dd0ef215cc59780cf0e263b421cfc83d16810ba65608a8f04022c6c0fd8aa90406127c59f41378782122a06ecb4105d248fc06e839f16360ba455481fd158219140a98f3916862c34412813715fa0f0419e900d091d0bf6234807b0912056c134413795520e7c58d80dd05d207f45608153168620943228b4107d60ba41cf8b1b0aea20dc09b8b27010612b45978b3709263dbc2398f56808f18ac2958fad008e0bf206ec0dd151d123e59b848f0e5903761cf8b1b040e2aa41008ac105d203745a044a5887e14ac31588d5025a0bf45ae81d11e490bf623282fd013a25a224fcf4d16810e7e7c082e9967e0ba424f8b1b063f0814560820d151e19447e48b0d219e2bac1058aa9105210a418f8ad705260c6c0898afd22e20f0459b909125020e7c47380a9165e22ac3899278863f19447e48b0d22ae05044b0846d20422cdc2528afd0ee625c44628b4112061ec418f44a59b3e495c04e801085d32cfc1748aeb094a2c6c1aec20506b9089e1318226894b0ba45758b3f08ba12942d283f1151e080c1ae44a5955207fc1aed0cf15810ba659f8b4308ae127c58d8827040a082c1068ac115522a3c30c842905d22b5c149831b02262bf46f08b0d22e20cf41e08b3721221324940812511ce02a44558d1506ba0af2089d25723d202a40898b2e85d30834547820b15520814560882708ae18d48108b3701e62bf43b987a112e225dc4bf88c5118220446f08b0d22e20cf41e0817905d20e5c082814107e606e2079cd9f1fa6495c09185f901760044079840b02060aba24fcb41167e127c55488391fb627b454782031581127e5a0883904123f6c547449d8f7e06a224dc64d0b461efc141449787d632da247c56d1681123641b8692891700845864481817a004223ec25f062510868678aea85ff0bfc3c144198df241521fbc81b0e8e1efc1f6826303521bd43c143b5866e20e4292411d823a3cc21c9c83b1e2d0e2e1c08b2e86b30ed40bb406580ca1064104820b03fe26ac4c889990dae26f43198359105e455c270814107250d6603281c30832186c10589ab03fe266410489910dae26f41ac89cb071637844d343938f620e4a1acc41906b2019420c81ff1332455c0a0882109c21ec420c8065041607fc1fb865716ae0e4c53843f7831e15044fb43dd87d61eb41e4c6fb0fe90ef63e587c102ed07e614281f8876b1614628439380ca18940e1848f091a170a1b9c62d07690c5608a82a4861f057405d80308617208487a402f88be192c01782fa82cf059c052412f83ae04bc1c7806f04c901961c98065138508de2b18c688453) (ReplayFast.packedGroup 6 0x3e69208ada801f003c07c820d151512868618522843b110410e43a390420e8a122c24522590e36090838c801f13fc007442d838e44aa1b8c42d0a2d0d9e1b8836687bb10f4911433f87ce0cfa1dcc3f31f5508be199822e86870ccc25a428d90560f72115c7f9045505462ea85e2816b114c05a41479056051a01ac4370069047e2318150816b052405a400f81f2003c2ac820d096e2a2207ccb170686003a031c29301f1003e8e0800f041a2a048eb929f001e083407b8a8514fe2a2c41481990782018c54182691c4612dc08f4077884a01da0ccc4290331003e8e08063150e03dc8eb84c704d2177c686800f1629018e94f80630a8101962be806481f310c40e1833d01f10a2621f812d03b509a6134820d162e2c842a58ace84d32a5453f854b151505fe04a87c280533eec2068269005102566dc87ab02ed018e25b91c100c602540ab84c302fe1bec1f4828c82ff194c1dc883e81bf10bc0bf409581ee018c25b80950a8a0a2493f88210a9e186408f84e701be3d62144cd1b0a59025604a8653096e15dc93f85430aae055c031882101ee153c30c811f01be14e476d84a115c5037e53d86350cc224c44b984f3041a00cc5404095898612dc0ab80630a7e0254329883f0df60a3204ac64701be155427d879b2292194c031853f107e130c25b815701ee1fa429b87870e561ae414480951fae00fc01491d681bf194c031853f107e1d9425b81571042153c06f84e78a02139a2a7c01b23ad037e8e081e5023e3d647728f8d1e8a1b2406f453f896e0ee48e0428d850e0a3402180948a5b1a147e784cf81163d6a031c52d01ee0ce43b68777099e01b4139806307d236e425b84c1012a01041d586d117b605da267d1d70632208400d8539160a2bd42678a868a7308345408a85150645c4546452d8a5a03dc19c84010c8e1db43c0855509fa1e6c5b891d68a6f1f7c2e7452da3e24702029c29900a50f4611688bb1aaa0a1c0339217017614b21a4c34b07a1089e3fd8ec280a7095c1138053083d089e1a48259044d14d63248d308a632dec1018ba2808b011402085ae8a5b08b46308fdc86d726041b545298a7e184a293c4c321cd149625b80008a47009c13280a685d30a6c17445199fe6201a28bc33d02164412210c6fb07e61082288c829163d143e5ff8bfd09262fea13bc4d704ed143685a80e08a17059494d82cd009d141e583855916110ef68a387cb077914062ac85008a07092c2d840bf84d602fa26bc1cb1ca102fe26b80bf004d140659684d3151513e611683331f6513de1e08b0a89e72c643b98af489db13b442144ef8bf23fa2276d1891935135e26b802689cf2bdc5448b25021a2c1a271c4f904350df61be87db06e9137e3eb87df06f10d9e00383668977113422b84ba85bf001c16f43bd8afe0adc1de84a91a21135e8618efc86131dcc61142698bf6029a0afc16902bd099605d83088317192c2348fbb091205bc13440f784ca07fc0c580f70ca6013413d90131559099607b8653031609ec0269013158904fe2ac813e82bf057c013418b81ee062c13284d709b609d426ec823246d135e132818b2026063c245426581ee099426b84db958a080c54944d99566080c54044d78d42062a268ca8b04062af21fbca8304062ad2132c18b07ee09940c5871b20262cec0c5818f2026134226ac15f022a06e2268c0f7053a3ec4580877312f623fc25b90db1a3604fa1e8d0c3083d0e3e013803124f5062e0c58829031620841c78b2100121d1c58f418b81ee47041d38265031603dc1e88407840a2b121e8cb1f031703dc8e0844103be3ec493f818b16420814563418b87a2081455f8abd156a062c2ac84b715750f4658b8b1915ea062c1a1c559096e2c52163c3a704cb0d0c92b80bb0377130c013418b8c6a02bc2ed818a81ef03dc132845f080e20840dd83d1058e122e4118b48880f122c32582fb030a4a7c1e5840709a22cea269cb09021a2be2268cb01021a2c42245c2fb0c96061430c845f0dae2a342038a8309a20efc24543d1880e0bea132c3d104ca2084269820d104e150454a44d390420e3c2a08b20871f2024263426587a203dc7d88265041a2a2c30b84d3253e2a14220864b1f7607cc1c7840d02de05cc54682e9004e03046cf81db15061e84082833d0782468a269c407150604bc5468fb11516185c94f8a8507821342097c4410c5e0bac0978fac89a34a7c542833d0882192c3d091a3020a3eb40ed85f901760304135824f0206102c2444265950e099494f8b050c963eec0f9838f081a2c64174824f1b3e043457a4265a53e2c14543844101d6101c1328af5099f2c64086c3c302190e3e339838e899b046c6cf82a504d605cc12784cba1860ba2203c11b080d131e414882316410f461e880f6897f0e9c94d8059222201bc2fc8027013a0baa1e8c3a7062b05941f983151a410cfe2208cce81ef428c8eb80f7163e0abe1058aac82b34a6420581650de20a9207bc16507e606f404686fb06664a6c07282af10b6151415485530f0d032663280f702b2032419f43098182009a08ec583023908761e8822d068208743688d731b060c2225ec6ad0e9211ac37d882b13ca20643df8262845f1bec1f9822e896b1bec41583ed10361d1c3df82630f0912ce234829908820e9c11883d304d200446e48fba8463056c08a82308963))))) (q (q (q (ReplayFast.packedGroup 6 0x1984498897302121e743278fe500ae09ac7dd4089a53e00941ea820d150211c48eb826912e602241e8810884d31d7454684651306243c1d787b104d24782044d29f004a083423891d70eba2a342bd85d106820f5421f8a8108ca10a44148619039222ac12d8973082604243ce808924220ddc53f810506ce088414987130b360af45458491015218c4151853287a31e74044803282e705cc1068a9282e705cc1068a8482e72d5c2b28471041a475c5408a9507a220a42be879d021225c44bf8175004a003c08d8c8302e515f61df875d151a015c71c8173004a181c3db898510a2152e2a584e882e7003c0b9828a87a311c48eb8429105215f407b80250c0e15544c1831912e604241f4879d0df60f422bec47123ae0834214882914fe00cc0cc8555151600941458c83023605ce0b982a48adf18c40ee837e8acb0834541453b9de20d5c1ad8f1d25123d9a07fc1c90fee11b406984e112c203fc8ab43038c7a053c3db830286a7189421580b30aca49044b8897b11ae214c1a9435f867a113c88e853a855b0cf421588e7055a22fc1af43b38c5a0eca2b2c71301663a1492042ad91ca239c46b897305590afe71582be89a710bc3d0861f09a615ec2e9923089a71e8462a42f988ca0be21a8c8a906a23af415f41c18382239a081c40302050c1e06987dd144903fe18380fe899718e42694347868e04648b640b58c7202d43db81490995158e0a989828ac30f848c0455b9e36261a2aac44d11d1119e233881e8aa7045c09380268a9f18ac93442438c56090a2a6ca9324562a4203dc57f0c4e191439a807b01c6062c10d8ced0641152e0a082a4879f1c4c1e792408a7f365c92043cf93aa25e214bc3ab052d008601083ce8a73124c783453190de238228bc82b1c811346322888e892b118c12683df04aa227214fc405053e2dc202ec44100b90f3e41680d3019618ac328846d0fee25842a681ea8617194423691571b4a352a00ac0150616083458b430b86160f2c01c83ce882718648ad43ff90560ffa1e5c01507962cca1fbc60702920fda1e5c3cb002a2cd21e5c823041a00542688c1f07962fd41fe85168797003c00a8c3d02a230ec185800f0a2e0f2c24a84128a2f005429844d18616005428b84d1162d148e4c288511ab913461fe84d08a2f0054007802515f208545848495162d0f3e00a84d0861714fc00ac015105200541e785110662005418583cf0a450cc61e783310a2e152c2308015104210ec61f4517879e145a27dc4371e2d0f3e00a8821079e11e48e08833079d13762498f0a87ff1f241ea9286879f00541e7833107fe131a269c1490f6e3572265d00b1ab9104e21d845f0c5e350c5ae81d103e10f5e4b8920712ed074e3a581d2879f005410484fa86df1e8488f4089887a072423283d5068248447f28377198632fc1b3825501110cc626e8015841a005210ec7f7043909b6220826c802b0dbc1e7833100290f3e00a8039002a08244198aac86df003c101836f002a2e7c3a38b9b0bb220ac65a817b17260524788436f802a20cc26d433582a22c62198c46d1aa22c7a136c46d0ca2017200ac20d002905f614f84d282db104c202837881130dbc4714015802a2c840448015163d02260be8089001e00540128203157205b457a875d163208ec4b8897f121a193c3038b0508ca1224134c141001505b600a800f004a02240be82031572176410a8b0508ca09a40a885570ab22c6458a864f0df236947dd848901ca0ac413683208113003c00a8c2502fa2c7c007802504062ae419a8af501122b8c22b864f02da203c4c2875d10a22c641988d5c82db1ec43db8b0507aa0d0423291e11b0605c40b682b104d6132a19ac203157208540a88b05163207de23281f6866305040a4848908ca2c120bed1d7002b00540be8b03169220e410b923682fb003c0be8025087648dc22f815100be2cf2160c45f066214e20bec209155d00562a7800f004a176419a845f07ae155404583cf0eba154c07c8adb0c9e433c00c8015051225e4219848915de05f405488ad0526165c18c82c08aab003c012833507fa003c012855b066a117c21d88391e2e15522adc607042a260c8e38aca8aab2bcc0a8805f1615139e497893112fe25cc30384e687af003c01283350bb20f2c1eb875d1b3e154e22f86351676193c2bd8dfb091203940a082b11622181c1fbc7b724490f5e0078025066a0f2c1e7c45f0876154a19ac20308760cd42a8897112fe181c5628ab708b60f5c1fb83cf1bb90f5e19b83d6866b080c562833507ae3dd41fb43d7887608541eb8ab68aa72c040a8805f1675153e2a9854f0bb202dc31a8209153241b4920855912e2433c5518aad12fe14043038457153e203c3d883db0cf5154e2918335087202dc22f8f868a9f003c012454b84062e7a29fc209154908e621284231595003e00790cf047114e61f785a48a6f208c5634251865a1d14128423989b6003c05b82392381139e9208acc89a7118c85c4053800e014a007c00f031e134c2738b3489a7139c00784d115164a7c3258209154a0614596882309a60ff459944e789ce2a4c00784e70a6e14e45a488230c96061407b863516762b6c2ee906d096e346a29cc4e709b514de273852d9526148e1048aac8a2f080c1048b7c8a032a041048a9a89f7208c55744e7a08a003a25ac29310e9) (ReplayFast.packedGroup 6 0x11f2114c1410d65088e27a8236843b191c27a8276836739d40d9404d833e004c02691c083f30ae40ed404d806a10dc02685b9016e48dc3ae8a8d1046136c41c8f17210a0424542404d8ca601348e08035086e176410186330eba2b1c5628abf0a6e20e42bd8f1707ee2ada0d5c7f70c9a46da0cfc0250013002402b8013033e06ac56281ff08aa071427f800f07c610dc07b818f155a048c92b848b01522b6c0a6c293248210cc389814c835713fc938800e833f00240cf81ab24e22ccc8f481f383fe2ab20d5c00f0012004c329804d201218c405e84c3035506b627a85670c8e0c8c26081a184920dfa0cfc00900264114562419d866e3dd2004c009004905364b8897911ae22b419d8c7f058504de1988b6e801304dc0a68057002600244148009033a081400791cf01ee495c55880a9079d002600484c700122e840ce91cf1c4603dc11d8b1912f623fc25b813f1629067658b8177840a2af20abc2490f05051e09a841d06e500266dc882b0f8e051c004873b012a05dc37a87ea81e320ac078414d802604ee2038b1e826f004c093c2232381015e02b8013024e49c45774127956608145714089886e02240d1410182460d9a078c3eb028e0e94004873b012903367e985fd0246071c1f1843708b60d0433c82c522a902fe7fd809f0199022620581a080af004c26c4043875a181a009c04300262bba021c01300860ff456f40438026015c57140138026010c580406d8c9e10ec39b81331bf5010e02b801315ea0fbc02b801312ca2bd201bc287047a3742009c06d002600dc021406d8026010c0a68043002601b419c855f124611b48cc827c80db2d5c0094043802600d4009865108da1fdc0e491d712c2455c6d2843f21e6039400782b903b6010c10e8d9f033a2f2c164830b059e0df43f284e08087074439483168027004c0938057163e015c590882300ae004c078864f07d6010c07b843d063a00940368b19160a1edc3038983130a25cc428849909d21e740a08c8703e60674166837880db10f41f5812b19ba1eb405f81a3196e321c041840b068a15ac0fc404388ae0fac0e18057159e10c4149808900da142c012864f1f922c14303898312e621cc080833b0f3a04ec021827d08020de408b81ad0549022628580250c9e022458b823b12e23f244bf8607160902262858025011217442eb8b1904522c52044c50b004a193c7e48b050f6e181c4c1898512e62144459870901122c642bd85bc81e303c4093c3e308ea049c24740f1898e2a84590832b184a47a4079865309360fac091925701e2067401f81be81e3048c46a85f71f9210fc0ef91e901e20cac01283eb01e6495c420819f0772438c0f9814106aa055c09b892f0cc217442eb8c14826f25fc486860700162ffa009c39500ae004c410821700ae0e542638013826e2a1c09b801507fe475c6418413002618d400a80250bb21d741458b190af60fdc582846507aa0bfa20ac3891bd1104e09b8b1e82e71cbc0b943ff826e2c82009cdb90236192c0094137886e0f9409b841507fe104c22f85a5086e193c6fd84891b4a039415c83050c1a45546a5441587fa2d2a09bc45f002a04dc1fe8aac8827117c09b43ff805e003a17fd1d1252900be3188fcd005e0782044c56709ea193c0e4828501120bfc6f44395872a0f461048a92872b073c1fe91d6826b149409a42858e8613d41158285049212a46fa4307884a0c6c70a42bd9622181c5c442b38e12181c7f6841285030d1c14041098f6e181c2f384e880af082c02b810915be2a6c41491e906563f4c0798ae7004a17dc56492411f9225c4570897f15de181c5ab8af08213082c02b82bd01ee00940848a9d074e0acc1ca8b028567408457d857b0ba2378457981750f6e261442885bc8213082c0798109155e00de4b0846d07d60acc13e82cd190e125c3d380368213082c18e8a9f07d603dc0128175130625cc084879d190e0f4215ec4490416015c23882bd15962a74414831b05260ffc5818c7712c2035420d8af90332490406883bf12e2088445791030e5e14bc5128307067235da1ffc8290c6a106c57c8713248225c44bc897b12fe22b447f9279015237849408af315f605d409f8025096e2bda15ec05708e20fac15e83ff23d2048c92b8fd30c3217dc20a82691f75105692b80a923d2102c236884115ba29ec59a879d198d0ffe1058aaf0abe248c23684711aa209f419c9198857b015c1f584710ca6202431a8827082a142c01283ff0246495c7e980a90bee3f2415e84e70832126e19c8fcf107e1a140458f6a88333f4c2fb8fc924ae02a421f81df004a18641f5849b0f3a0d540ab86610ba22b543898293063638ba0abcfd907d6155c3cd912d21c610640ab8fb68937210471c819c857b10a48e68ad316120a4c0ba8983115625cc15e8cbb021110568f483ff8a1600941f5820b0c9e3f2454f81750f6e260c4c2897310a204243ce86fd033a09f420081a306f22a9c08b854a87a306743fe43678f3a1052159c46d0936125c0938394817f193c1f581c9025633743d6890b045632dc05f84c503510a8e59e8607161509a689681be82e703546f440898df21eb43168c690fd61c5c38e82b2802709ac2b791830e3a004a02bc4710c3220a40b98465041a475c2b2875d253e2a4c21f83d506822a3401283ff0ba218cc54a80890aae)) (q (ReplayFast.packedGroup 6 0x5c0e48651045611b40fe846d020609f200bc059002e00940b284c32536039412581b7011a0562044c33d07820362021c1250c5e443c2d787a90261005e021805901124a047ec81df08061bc42008279002e00fc07f40898836010e094927100862a6409492710112010e021812704162c5c11d897112fe181c6f08b048113010c5528aaf0d3225c44bf80c8808704a40218a99041649c45674043825249c402b8129024e010c5508af50386193c66c8fc915c602240a140438086155c02b80df0c3201640e4820b0192260c4b983f902261e7400081030c9e0a1420a40c98c0e25b2021c61900b2032455081531166010c24c41538c6601644b8897b12fe23fc303866102a6050a064c61900b2067c8ad83f900871c243ce80c9020647ec2eb804302c61194140419f84161864319805912e225ec4bf88ff0c0e198454f81538bae3f2494e83e123f6180c168857121f641ba094c12900b24a04054871b02a62ccc56d8b1f079e433c5774153883604a20a1c20b160904a6556805902860fc423a8129091d050e1058b1e821318047dd4103825212ac2d940ff87e60aea047c29303860d4a031c423011d016602c806318ee106c07f80b7219e00e45ab8ae918722c2c56a8b190782066207fc05900c6148401285d10072433c20d8b571f9e0ce4342808b1ebd018e03190cf002603fc02c8ad5165a2ba459d84a7163206646f084f681ff03fc03190cf0206009402c8019a536059418a801902420eec0a141039bc215ec2e8801302061dcc0018971020a25fc30383b90a0d040e2e882a2802324f4081815b05ea0042081c46907a6122408a82310c02040a07fc0ff00b22c8422f8283169103fe8678471002637845788a7b22e22c4a031c41b00b301640318c7702122b54867801301fe070c5968b0b04be2ba2084c0630a42433c00980ff0222001401240ffa19e018c16580ff1559018e02b806315aa2a9c0e1820b15f62c6436b8025219e0a5a031c0590212433c0a9801300c61b5c012857b033d018e1058057024e2b3c57a8b170c9e433c7e48ae3160a12ec031410984c2042455086d700490a8e31a80ae821309845508de108be193c2448141155e042454f426180ae2a7454c90cf15360c6c6f09171153d097e149844f06a505561ad839a81a70c6c047c3c10aa9016630c805700b2070c105808f18ee097c56a8afb16322c2c218833d18ee2c2c4b080d5105e3f6c069831906021cbc0aa8ae884bf0164047820b0a4200942e88057026e00942bd819f15e9023e02c820b04be054c58c845f0dae00942eb8b2516761be404741538ba2176c01286d702a5097e02c820b0386015c130825f15aa2bec58c86d7004a0cbc14bcae91bc22cf458585630545097e02c825f0416070c02b812709e62b3c57a843512e20444001857b004a4a7c2d48b05097612d45714295a53e0092130cb3b00b2082c58f825f8dae00942bd90cf0026067e088800280b30164556883301ff015c221882b01fd04de86782ca80b32a9c02c9271026d06762e88024826f378402c86d7219e004c5a4825f0ee501660938137004a01642ed8153896e47ea02cd299088a059494d8057153a18d43b987a1015e25c44bb855712fe242440787b12222016427792910af216642ce8491020a0eec2994137824e378409b8607130625cc8678773002500162e88004823f1744057408982a6362a02bc619069a047c02b804d219e470202bc089069a06743ae8fd324ae47a42fd8261157a015c114819f0c660a5c49882bd052a198215ec55719e22b1214bc9730aa108a68f492571fb21ca409183eb050e08a413f4261869a02da02bc19d0eba02241a68261033e015c14ac5d1157d015e044811f033a47a455e834d04c2067c02b8ac70c6a495c7ec87290152048c3ae843f07d60a5403f915507721e7411090db03fe198449888ab04b644a45c6830717310a562dc827e84c306748f49257024610fc1f58287037e44b40dc823d1b72065c0ce828707d6048c0dc823d24ae47a40df912d1fa617ec3298db902460a5c7f740438c66010c09b41ff8ab22af20cec11f069a02dc8e74137960a082c54f4127955e082c590411f869a02dc0ce8089158902de867801281130d3410182050112047c05b804d08d635445b940b7823e081405b875d163202dc0f2811f040a18dc09b8123024e2c5c920897b11fe04fc0a6c3b921b504de08f8205159d02de05b811f806a0226102820303ca0d3404481ff024e1d740a6804d16d62dd45b6800f16a604dc4b88251121a2d941ea811e829b07fc044826108b2495c05483eb02461d740f28127087e081431b81c516322c5c5678699029a25ec57188ff050e04fc58290db04a209c625b802484c3081459041ff811202de0f291ce811307941a68089009a09c426d4089811247a49388685024607941a68653011602dc0cf83b921b6346c2bb85d71f1d02de02d808983ca02dc21b81ff069a07cc13880891072067c5538aaf07b2094454f425f92e225fc15e41cb8396160c0d54251829e042211bc82b2451065e19683ab04a2065c12f82370622102c1308374850f048c21f81c70682118c0d9807e84ef1bec3f8422987d636e43e38c2f0eaa1d3c14a80951f8a1fc208fc341023e08a430e41cd80d63c820bec1cd02f908f692b91e90e523f640c04237865a) (q (ReplayFast.packedGroup 6 0x3640c18009002a1fdc417818f007235bc0a580250a021ec431985d90412054454f8aa7089e052404881391195055e06c883304062b1206ccf6901b103c658880cd819a2c0206cc009001620cc5494009831a14440f08829104240540ab80f1031a03645c8804d07d6002441081ed087e048c7e985f71c8233e440d83ed08161efc71e81a903b907b60ab818d239d03c6078818d0a2103c607881e1831a131a0e5c74710360fb465787bf049103c60c680f1039612f402681e51042473c091849710360fb424e40f1839607940c68821239e47040918fd301e20fac2fb8e4103bb08f40dc41cb831a03644148af4831b40bc2458035205e0364580415781b22084668801281b3055c06c848a82af40bc06c84c682a7055c08a838d02a600741324157874e09f4205844103b611cc7d641538c9e048408a838d04d600a2084c3f303be04941fd9281080206fc7d5912d0212010a09bc32d0df6338208ec57103da047403480a520de138c80c403d839218b411384c10afe0ef415b803c81b304dc06c8510826f054c01c80d9026e14b209cc9130c2204e209bc13702a7118406c88210ca6054c92484da81b320cc5ab80d92381040e1948ff081b30d3441083f30df6072c01290150cbe19645ab874719f2206c1f6834301b2473c41484010f7e040c86d81df163215ec0ab818d162d055e2b3815683971f1c3f940d986861d1c32686fb012615ac80286ef01b1067e0af926d004d067621587a10e2614620c6c4930f4211fa021c0432501058e02680131699008e01183e70aa60f720acc61f2471005e327801682a704445a2414d8846058a09fc0070589044e343849480bb191402e40758c3e0dba004c5b9001100be21d802e809b0d34026405983060f2a00ac1830029005e0e483888017002c938800b002e1c6c089403180623efc0134017827e2b6c00b800b24e22cea00bc01700b2002c60d883900ae0fc437c836b0d7a1e7430a8471030610cc4018977121209c430a85d10af63dcc7cc8f37056a167202cc1590226005c02c877312e225fc4458433001615741f8865302a6009426a814d0126016c1dc81bd0ac204840a0838f00ea4974107872f01aa13f47f74075838a2bc403a8b1282a7054c002414d927a402405e838e802f005c0c6800b24e206740a68057002e002c2ae8b0107e2135414e80af1a360774804419d802e002c0a6855d05b6009402b90db160200140ce810522422cca0acc01715890536089813fa4e2002a089c017022307cc562407588a212d2039c1110009002e0398acf002e044c005807302b21c4c920897911ee25ec47f8075096e436c0bb813f163101d60ac801700e6044c02b8025033e01d458c8125029a06762ac819c80eb067c012924112ee24244b886170ba215ec8368ab915ea07143d08074833f18cc31b8b9a833b175c836415980e6002c58b4147863213947e74073828e005c0394147840a051c0ac819d0226005c02b85510e2625c44bc897b12fa231447b88ff10aa067c1f981b9037a04940498abf027e436a0cfc425028205ac55b8447067a0f040b18903072e0c643d88ac5047e0fcc37d90250fe1067600b8057156905de092857f008621f209fc5590c2e124c09f85ed0a290566005801702ed051e1028113028e077c20081591aa2067c0898147024a21f4054819d002e0f3c5c7419f8226051c092887d02b2002c00b87291fb20b8480a87c90fbe09fa0cec00b002e2af20a3c205004a002c00b80570c66051a0b1c44712ad05660128159022604940058017040a2b1c0ef887d157a15442018401015225c41e7897f156605d41d78ab70f620f8448341598016009400b82db00ae08140a3cab5157e174400280af026304140ff814c82530f34611400b802e002c081cacf00e70814558400b8226005c02b81310206056457a861900162c640a39281017a0094092842b127a18c41f981bf0372021c013815d0b06072c582910f1642181c3ce8eb480172bd427a893d0c620fcc09480bd00e6000486d800b004a191c0af84d7037a021c052400b8bb61dcc4b8890d0af600140828fad001616f420184010282053c3d883b7160904a63b98977118225c43d086311e660784082840308020014094802482b3040c00b8ab880e7024c1f983b9037a045403980a4825310ac0e283f30df62f8c5828451067a235c1b18293055608841538ae3065a0a3c76480930319040e0988113127a18c400b8057040a109455a84f50ace18640ac91c315660fcc09480a9017a33c45638163157e051c0928025037e034c0438103156d058e1498449084a1e843b984b91c5e25c44bb89790e122424456923d060e069c248835711ae17cc2cf41298c32159c49e863125023ccc1bf9081157e04142489201025212dc0ce41598ace081449e86310e960cb41238159014a045439e8fad13de2adc200840508122b1c189821d0df6009415988de82b324f4799868d022a009a098c131163d054e08283b88263005c20341298f421dcc84e85a08227005c8e741038192009a06cc46707e62a5a064c15d068d016602b8b00802f016486782cb002d016600b8b570192016406c8d1b002e258407580e504960ee207fc53b1ea1037e02585b30fca0aea06cc059002e032486783391f9e1a1432984cf08da09f44b085770a8e36c416840c980b2) (ReplayFast.packedGroup 6 0x4a0456c80a901a60f3c5878b3107c200e200ac01500c20072019c57b01b60e045728ae70063174c892401d802a18ac00e917f16750076315917f001e11c400e8fcf0672036c1c090db0d0a022c2e98f5e803b1dcc4bb88c10f4215ec315844b088208641d38fad003a007c082800302f2174c5958033077e00c458840338ee625dc46087a102f210bc25c8365063208844228b10802b001402c800f089618ec0e2842f16722bb44df8b470af6187c412877312e225e44be897f11a622b442a925d0cb6181c5a287310e661ecc587801515b20a4c18d807711ae0d3c0d380d106a2026c388838a802b0f8431d861f038a15ec3b9897111a613c44bf865b111611041d38333002a00cc250826501aa076c10781050b76000a019c441022a057401981da80b30014007807916722bb402c8b45000a20842bd863b038a2efc40d8b0f0f62053c1e0890306be232c56c891301ba17042b585d316510166002807900b20c6c5a2834315b1016600280790c9a45c458785171689003e02c923f001d01660079045009b001458e40398192059c0dc4015810e0052019c4411f5a06d42fc80871e6a099200ac2532179004e8108c20801f00247d08b1e801700146134009968a001600a820d0016002423891d7000a0094007820514fa03f45494005802a002c106820514fa433c00a800b041a00e454a82050012058c5408423002629fc0698a85000a2a3400a820d040a002c53e8465150211c48eb80090c9e3eec6d2848901ca0c840c380a901860f3c5454005801600541068a8108e2004c53f8293006618641028163084600e454a844d23ae00242bd85d10ee61e8400280fb097225dc2ab83571212034415f859915161c2424880c480270054238800b23ae1104106820502c600e454a8a7d0012193c0098a8d0ce6434c0fb82a501122a12009c01508e2002c8eb8441041a08140b18039152a29f40048773000a25c4082897f03b605d406080bb05f22a12005c01500b6002c238895a8017016c00480150416016400580f7004a0134009805f0c9e3f2454f8175067a0f0480e8983028225cc1178489054a1dcc20586f1154d017e00a820b155a016e06c804c80b30134004800b002a082c01c8153155d013600a800900160814238865304f60e9c562804d156a495c05d83eb045a0cfc19986fb1f4e3352026c01508e20024102800b0ca609ec8108abf01ee00947d88005026203ea00ac04d002a073c8eb9045002a0f44026c009001601348098058809b013402c80090016404c00a81cf0ca609ec57180130012005400580f7004a01cc58c81cf0072049c22b865304f6016421a861b0386193c7e4814302ea1edc19e8983130a21cc442897311920a4445984990e120ccc117827d0816100437882dd054a02a40a0815503a9016602c800900161a9c58f4059802a073c088404d802a073c4ad4015802a01348228aac809b005402691d6802b005402d8015219e02da00ac015009a411401c84db00b22a4a00ac0b7002601340e38009163e0054543805f004a4a7c09a814a80bf013400a80cd001216e410a8133160a047423283df00be193c20185490911033601c8b20816f4704026c13b009a02dc004800b20260442026c0d90012002c09d804d202600240058fb11666002400580391692197481080f7004a18cc30c8b3b158a15ec0e2825102ae03c2026c009001604ec80980090016408459d8009001640840b7813b01ee009431986190ba21984497897f009a033409c416f8012002c07b802501f62cea074c46903e2122407180e90c0217dc281413b954200240058fb1204203dc01286330c3200e45908b19162e17442bd80d9157207141288b050276156458a83e102ae2bd4091925703720c3c0df41578ee61e841eb413b8012002c07b802520422c642bd85d11f622c5c22086330c3203ec3308af5125e24c4091925711a625cc03f80a90f3a17c428287fe82730024081c6071621014e22081c700a21d2c194829908c607d4081825900a6098c16c411f8782056207ec64f0392130c07e4017a47a088c255801681fb18c427a852509ae130430980a50b0a068200bc001002d01660368058816f0024353800a815f13d4323852522a606b202bc42d004901365a48039801200e40578057097a00e400480af1056013402b80999aa2102c40d83eb07da1efc65f81a88073026401c813a815f02bc04cc099016d02be04c803915ea081455a4099815e2d5c07e8099055d03f601c8b1e81f718cc004811e815f026401c91ce8133026405780d9041a2d5c54940af8072002405791c12042002a057c039001202bc07b800b238102be04c80390012009431980fd238208140058abf0ba203ec05740fd880e026601c800901fa192407b800f001618c48e0846d22ae25846d2809902de029479981390afe0fd209cc00900160d34828813882972a1c58c810d160904e62a3908082670cd454340fd80720094326813908da03644b08da501ca03f41908015018604ca00ac015150d03f6012813916ae25848ab80d908da19340e387f7029618c47d884f5035604cc07e81eb0b16494c06182ef094a435a0a5c015152504e6319803900124704005902116321744057855701ba2c7a06cc00902a6002a048c5671056072a007c009001e03dc0054039a49a055c00986510392)))) (q (q (ReplayFast.packedGroup 6 0x216c0dd400b82a6000c012800b0f9e1f1c237803105521f043e583a71f6211040ef81c70352007c8d0834b006e459c25b84af006500de8d09073006d007e1f983a700060094174815f00161f3c0dc81bd010e007a018c003004a002426182188017000c0128441038e12fc00591a10a4e01bc17581db20e617f4277816b035e014c93f846f0061014e0018025097e002c29387b90011002e0018025074e1104174815f252213bc7d684c3001500e60028aff163a2d1c5878b39104a056201bd0e705be0d22019c6f70fbe1f6c3c5813f0d8100c620f879504ed007e22081c702420454005860f06910046002803915fd002e09081150941000e001800b002210fc7fa401d800a2b645878b310a7e2d1a008c003219e004200ac3eb068a3392008c0050022002c001828724ee2c7456c8b0f002a2d1c412853f23d22cc200ac00b000608a4008c0050016048c0638003050e49dc58e8b31161e10a43118011168e20940808058802300140059277000612cc5618b1d08960a1c587814f0c76048c00881ef01aa0fac65b81c708d606448114011800a22344c48b45097a2d1c41286068017002c315917f1602002c0019267001618ac8bf800b1f26002c1c083f30016208400880030b72007c00a90cf0066007401b8031020a022c02940318062259a029c0530782056459d40539616134c5834037861225c44bf81028067049494080319fb200da00ec00b002a007c410801100f230ac018862b000616e4043808d0066190400e803792ce06e43948180803b00040e38105022a009c34680a10c2615e4620801d186d00c60df8105006100ce32282fc803f002c10c8087001608640de807100d60504810862b08823eb40828003053220840088079064a0c340e684450e5e007c0188639102226144649069162100c6588811f1881007e0059021104201e46158639102204a44c1401581b6002a008c00b1f260f840018463001616e4008812503be06e420180db0a910046005882101b60004001800b07c200441c0862b20fe19042dc80150d0a0a8400f401192ce14ac3468121022a004200fc00b0c56000c14f83e108c616e40e38729003e06fc09081d70a3a07d47d2401f807e14740898d86802b1904231862b038e110414c821903ea107c00f825701da162c29482e68023009c2018dd48017003c00185c5000a002c00888251042000c80a8b468023001400a800b00062c3c19e83c1001200c456c8037166200445619169006500de002853f006727bc5a34031800a000c25984bd158645a45a34015800600540044013885e11ec26485eb0559002e00280310006004c5dc800b006630740088b9d000a300419e874b13de159c6148037104204da01bd16906060efc11f832d0df600dc3c34033800a3004019879d0f4230848878601046e30a429f882107e60f22019c0050c4630043b0897112fe0cb437d90cf0e9627bc5ce8c2918221edc3038821006500c600180150015004e002800309662e7400584bd031230a460e8623006230043a580530f42004a029c7b708b20ca4217805910421bec019c14f067a1e14384880712e2222c46287511a520e82018c00300a6002a00ac3e1065a1cf4126824103a5000e00a862b24ee000c8bf8b00802b0014576801524e2002200ac015006247a492b80f3015200cc02140599b2e200a021c005163a2d1c5988ad9104a0f3a019c3eb01e6495c8f4812304d22582018c00500062bfa00ac0150006003c21f8123006200146f28ac3163a2c3c5a3863b029e1edc412880f130a21440ef83b9167232cc86d4031800a000c00a800f07d6048c2dc8ac3163a2c3c0a7803115b200241468b3924ae47a411e80a9166206d41e7809308ee069429c90da806300145a2882b0131005600183e1002a10ec78b845b0cf220e401881230682455426f825d219900c60028bf8802b3784001800f087e048c332807f0f3a00540028ac3163a2d1c59c81c50c7610a4412857b0c3e200c4b8897712fe234c484925d09e2495c8f48fd3168a1cbc59885f7064615ac01890da802b10fc09183e1068245540e3911524ae47a405f400f800a2bfa001c00f00860154251862b091a3f3c349882100f200540018f3908362f6401981df024a4a0420090f91fb2027489680df04f900ce5f3806317a50056021862b001e1a4c410877312ee242430f87a10066000e021862b001e015403c8015000601642468fcf0c561a4c410848d1e72042459e8063181901660018015001e010c31580551e721a4c24688211f9e45c45884003802a003c02180030c56123402a81091845000e021862b001e1a4c410877312ee24244b8897f0c3e1e842bd858d00f2015479c841b01b6016408280030b3e174c28786071831016631580db0836259c7d690f9048a3ffa021c00515da00140218009085e003c5ab8b47104a3784587833d07821edc06981e915b225c4810803880870014004800f094e2c7201cc773167100560a9800f802a48fc007401d8ba6000a007c005001e2b0a00acac5001f005400e8043000a003c576401d95de003e00a800f003a00e4021c8370aea0b4c33686010ae6010a01cc015001e0074810847106723f3c09289670b720e041a6868501161ca463d8fd91dba079c781818107c206fc01f80fe803b00240028125085e127c5a388252042) (q (ReplayFast.packedGroup 6 0x854588846500ba25a46d2848915b600cc5778199001a2cca019c0e300c20c8410d803f009603bc3f285b28043004c01280031526009c58f800b158a002402380210eba2c445a48b3b00331edc0a4809a8027004c00c8aac8027004c580800b158a009c58f82070a162a4a00cc013160200240058ac5004e2c7c21f80530a5604b4054818b15de00cc59984cd079e2b6a009c00b158a4a7c5888027163e0f0419e8013167604348068a9300322ab2009c009004e2c7c0058ac50c8a1cb4009812f155a081c1c88a928027009c58f803b1f9e004a01dc00b158a002403d85a9155a081c549401395b615fc004800b158a19143968677004e2c7c94f8b110782032c5a4844d0392053400988e70f3a25cc10980f91666146c1d140338012002c0068ac4804f00cc58080271526002c56280091076134459d803b16223c5c94f8439004a2b6c05c84eb075100ee0198b010012002c56284d116761e8441d8005155a009c549810b086a189409e81410786026419e8371117a230c46288fb10a601d431080250a8221245a4862908a62ccc045839b072e1c2c3878513016202b419387b50b3e0194577403380162b140368008804f002c562800908be009c2588b00804f002c5628005155a117c004883b24ca13443498439167618a456d88891665002e004803b1526002c0138aad0006153c012402780762a4c004800b004e00cc02886290c4e2ccc59d8889015500ce019800a80a300247cd800b83ca426458f803b1526009c1a6800b00a22b6a01dc03b04022c7a01dc00900d22d24931803a80d300ec0348025004e002421d808510423c5c58880b501ae2cea042c009042a2c4421d839280d300241008b1f1076002431f82d3007707ec556402780122c0401d81e5004e49dc84c403b804e2c7c1008a92804f002441d803509f62d245888027152607ec556862b12ea1d7442481051676009430f84cb0af6175448784eb221615a412d8b331afe2caa013c009107610dc1f2803b09061034205848709f649dc87781a3037a06e40208117010a21242fd84ef0f961514139854300d205fc0138bdb020e029a042cb3b001200947d484eb0ad22ccc59584ad0ba6137201dc3e5001220ec21b81e5028200ec93083d9106a43bc205845d16222d240d18aef0c7a2cec0578025010a1edc275856916662cac2568cb30ba6124c73e8851238a261473c80a4815f002441d803b24c2102c4b583e5086e02bc0df827306e902be004883b00762124314926102d249dc5568625086a20d45a4863d088a10340a081050aa602bc0ea8883111607bc06a92591f7a033a057c009107621243148b3324ee2ab405980ab9f7a2b6a01dc0091076079454981fb09f62ab401d817a814b3d047bf82f31dc102764168676804349dc010409b8c72148c916406d9076085a024c6250c0e01644c1879d110a087c1bd402f800a01e40498451038a003c21d842f005e01ac00581df00e601fc024877300ab2084337800880930cf44b888d705263fd4046402f801200bc2308484805f001403c80090876024c007802f00fe40bc0c180a100360092017c3c3085e0cf408781590f4220841b088bd0012051422888c5072e071446b888b248e023414982ed00e6083c13a8062800b01b401782fb0582026c002830521c644b4024867c800b0154036802f010e0b0403987130866188c325818500fe4a7c049809b0dae0014082809907fa003a04cc3c3067a1e84789406d804a000c04e9165169e0b04052843b00da193c0e8809903b5029604e80250006117c21d82250e6e3f2c2078488814301ac049800f042a018a04ec45f08760f6c241883901370154004409988be37ec16a8488812f08d41ac4005800a1532049c005161d02360028aec810f0014598407f800a2ce203cc005158501ce0028ad880df0014555406b800a2a42031c005168d018607182b080bf001458e8b0f07822bfa02dc0051042209423c8b4680a718ac46a40518006009401c863f0c5619a4410824300f2002c1c080db00320ea4342817700a22c0411c8b49089a2ccc5888ac51676188c07c83c1067a07144b884b920560672028c003004a0e0406d8177063e0064121862b20fe0f842b0816b012e1514133826f028e3d7c7aa88651ec900e6002800b000600940e38ad900322b0c2258b4524fe2d1c41280530c6224f401c805b0022014401b8aed015e25c404b82930e5e22bc17b4053800a000c01280191586002c57f8ad9168a49fc5a3863d104a191c5988623248225c44bb897f121212dc9168b2902ee1ec459c80510f42124c1f0816b01ea173c08280aa80a3001457f8b390f422c3c1e08050807304942bf81df25023e8c0298403017a00e40d8926b00d20eca02dc631032603b4073821d082e067a029c93d036e3ccc05e815e80a3001457f8b1d04722b64561801116722c3c5c281c512ee25f425c833d118214c2022c00515fe2ce40ac8b0e807318bc092857f2502011427684d5037205a40524037800a2c7456c831b15d9002e00590131f7a00ce41d8008803f1104861826505ad002e0018025074e002c019863f0c5608643348169003e1f7c8b540338016000c01280330f8e11040ef84b30f62001457f8b1d168e2b0c59c88250902196a019c003004a002c1d3801e8063001457f8b1d161e0f0401c401f80a2) (ReplayFast.packedGroup 5 0x18c0268427012618944128013077e017c37d822f066608b47d38023218613e43848805009625c2009c06f0092007401580410012018c02688250c4a024c22384270386014c007833d201a01fc027808d0026260c4c2898b12e621cc46488551a6a05343ce82e507e61bec1cc404f904a1894213846900a21e7402c804e80a320942d4805101d1014e0378049003a00ac020800900c6024c02688250c4a004c4c189731a6a0d74459404b92fe004a004c04b011a12f4004404b85c6248c005842103290106020800a805701246f0802b215a0076005801d00834114015401d80922d5c024804118da0124020832f009a11a4031882500960074027405181120092027d2990049012e0208cd9009101060378073086201240e1804b010e4114031808d08ae01cc1498041009a00dc6f08093104a004c4c18985130e262c43988c91162215423d8387070a0e0c027817303c5004e3038012809f115c2ad8812809701cc03784ff01664114021808c809309ec023d045001500ce0198f16807700b4049803b16ae018a01dc04d00d60f1421488250aaa00ea009c0130049010631c803a807b132c80582f08077001401240339072002a013c43f038e0d0488a87d30a6a038436d8705012a025c1bb401b824605ac0274005a53e024c0048005009a004c0358027001e016c086820700fe006c037400580aa0014037801300d6009c007810b253e024c1e18045007a063c043806308a6433c046808f214601ca013c00b16ae009c1fe800a804f433c009802b004e023421f88d5099a076c31880a9008500c602d8008804f004c32581c90056046c09682a504d6093c7dd84fd005210440ec85c70c2500863ae802a80274a6c2a280130cda20dc0054013a5360fcc0b281b901ca0b34075824b020a4a7c29086d7006100362248293038201da005c009001a2084336800900162b140138b1f001a20945a48821073d0036004800b158a19140068b49105a11b44b0836d0a3d00360138b1f001a2ab41038a9307e6004c0128021167615ec004800b158a3ce45888625038610a431c80590c0e1e844c18b0112e601f445980331666022c284822d009100ce1c080088043009c58f800d155a081c549800b158a0fcc010816122d500860138b1f001a2ab41038a9307e6002c5628021037a06e40208119054900860138b1f001a2ab41038a9307e600240058ac51e722c4400980250c8a02745a48607130a2324312842900b21e74396814102b641a458083690a7a04ac9068235208e05b404185a701ca3bf2006c013004a009c58f800900162b143228003152600845808151078e2cec33b809d1692))) (q (ReplayFast.packedGroup 4 0xf5465f80091b3e071c21f8cc304aa414c8f0807106660044003841f05360b240fc4011887e351c00f400f800200341da800a801b0004006800f006a0132007c011000601ac0068201001d0046006927f0015003e03c8b5700150036031800d104a0154026400d808e0034031800b0012000421f800f02460fac00a91e924ae06fc054912d0086065c046400f801200043ae807f00160134049806b0076080418c803700f21bec1f4800f03160064012400f851208cc01f828e801b0004004800d058e000a006c063001601340498001001201ac01d83c504020c6403c822d0042367c03f83e90df61dec45d823f00ce00f400f811b00490006009804d001200e40168001002600c40264001801a003c0098009009a00e4035800100fe043c1e3804502a20a52006c0130012013401c802c8003004c0268009007200b40068001002601340048039002202840978024802300040fb8008801b00241368001802601340048039005a433c0398013006e002c009804d001e002401c806b078e023403b88e712e600440cc800d0c5e021c384811d012213d42b3837f0002015c05e80c30402028403c84650562005c0f840138012004c21d8032800700240018024803b1c142864013805e0026024801d00821a9c005806f0092007401580410012) (q (ReplayFast.packedGroup 3 0x27c014400780020024006800307aa003c00287c9038e10fc88a8341242238f43d3801d144a00b2002c06300020024006866500fe003c0268341087e071c001801100e6187c41280070f3a34d44bb897d12122154002808d08c606ca002c06b001e013403b802d033600148868024800f018c007804d104a00440398003000200341ea8341001210fc71c83770442001c04680370526004c06880a9073a021a009c00f000600340008009008600b4713828a800f000400683d5001210fc1a08377000e003c0be9217010205c40164011801a000c007800b002211940164003801a0004004801b00050046000800d0682) (ReplayFast.packedGroup 1 0x16000c0028837000100163368000800715b4000c00d0012000421f81c707aa000c002911504220ec40138071000e43c415c86510146)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38587 : (runProg 6 (evenMask 217) (s38587,get4 s38587 0) p38587).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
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
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6505 := (m.poolC false [27, 43] [12] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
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
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h56 h62 h72 h80 h84 h99 h103 h108 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s38587 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u62 (R Z3180 u61 61) 62),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u16 Z783 16),Z4231,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1484 93),Z5658,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2318 109),Z6512,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R Z165 u20 20),Z3430,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1034 84),(R (R Z4737 u8 8) u72 72),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1654,Z6012,Z1654,Z1654⟩,⟨(R u49 Z2505 49),Z6684,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3677,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1184,(R (R (R Z4834 u8 8) u56 56) u72 72),Z1184,Z1184⟩,⟨Z1925,Z6162,Z1925,Z1925⟩,⟨(R u49 Z2682 49),Z7331,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z564,Z3881,Z564,Z564⟩,⟨Z1360,Z5093,Z1360,Z1360⟩,⟨(R u109 Z2115 109),Z6372,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2886,(R Z7752 u108 108),Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3264,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z883,Z4367,Z883,Z883⟩,⟨Z1500,Z5733,Z1500,Z1500⟩,⟨(R u45 Z2336 45),Z6548,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3501,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1083 93),(R (R Z4757 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1750,Z6052,Z1750,Z1750⟩,⟨(R u49 Z2527 49),Z6778,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z496,Z3733,Z496,Z496⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R Z4858 u8 8) u72 72),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨Z1957,Z6194,Z1957,Z1957⟩,⟨Z2776,Z7514,Z2776,Z2776⟩⟩,⟨⟨Z580,(R (R Z3998 u8 8) u72 72),Z580,Z580⟩,⟨Z1386,Z5267,Z1386,Z1386⟩,⟨Z2162,Z6404,Z2162,Z2162⟩,⟨(R u62 Z2965 62),Z7835,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3317,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z953,Z4495,Z953,Z953⟩,⟨(R u93 Z1534 93),(R Z5849 u56 56),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6610,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z290,Z3566,Z290,Z290⟩,⟨Z1119,(R (R Z4778 u8 8) u72 72),Z1119,Z1119⟩,⟨(R u103 (R u99 Z1808 99) 103),Z6088,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨Z2574,Z6931,Z2574,Z2574⟩⟩,⟨⟨Z512,Z3794,Z512,Z512⟩,⟨(R u93 Z1281 93),(R (R (R Z4890 u8 8) u56 56) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 (R u99 Z2008 99) 103),Z6232,(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,⟨Z2818,(R Z7590 u108 108),Z2818,Z2818⟩⟩,⟨⟨Z618,(R (R Z4030 u8 8) u72 72),Z618,Z618⟩,⟨Z1414,(R Z5469 u56 56),Z1414,Z1414⟩,⟨Z2212,Z6442,Z2212,Z2212⟩,(R u124 Z3028 124)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3359,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1018 84),Z4603,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u93 Z1583 93),Z5978,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2456,(R Z6650 u108 108),Z2456,Z2456⟩⟩,⟨⟨(R Z326 u39 39),Z3596,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1147,(R (R Z4814 u8 8) u72 72),Z1147,Z1147⟩,⟨(R u99 Z1847 99),Z6126,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u113 (R u99 Z2617 99) 113),(R Z7130 u108 108),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨Z543,Z3850,Z543,Z543⟩,⟨Z1330,Z4986,Z1330,Z1330⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),Z6274,(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,⟨Z2869,(R Z7669 u108 108),Z2869,Z2869⟩⟩,⟨⟨(R Z721 u80 80),Z4119,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u124 Z1449 124),(R Z5547 u56 56),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2264,Z6478,Z2264,Z2264⟩,(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3211,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u16 Z790 16),Z4251,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1488 93),(R Z5668 u56 56),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2322 109),Z6520,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z176,Z3458,Z176,Z176⟩,⟨(R u84 Z1038 84),(R (R Z4741 u8 8) u72 72),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1658 u80 80),Z6020,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2510 113),Z6696,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z466,Z3710,Z466,Z466⟩,⟨Z1192,(R (R Z4840 u8 8) u72 72),Z1192,Z1192⟩,⟨Z1934,Z6170,Z1934,Z1934⟩,⟨Z2734,Z7352,Z2734,Z2734⟩⟩,⟨⟨Z568,Z3885,Z568,Z568⟩,⟨Z1365,(R Z5179 u56 56),Z1365,Z1365⟩,⟨(R u109 Z2128 109),Z6380,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2891,Z7765,Z2891,Z2891⟩⟩⟩,⟨⟨⟨Z35,(R u62 Z3280 62),Z35,Z35⟩,⟨(R Z906 u20 20),Z4422,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5746,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2357 109),Z6556,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z247,Z3527,Z247,Z247⟩,⟨Z1098,(R (R Z4762 u8 8) u72 72),Z1098,Z1098⟩,⟨Z1755,Z6060,Z1755,Z1755⟩,⟨(R u49 Z2531 49),Z6828,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z500,Z3739,Z500,Z500⟩,⟨Z1231,(R (R Z4863 u8 8) u72 72),Z1231,Z1231⟩,⟨Z1966,(R Z6206 u108 108),Z1966,Z1966⟩,⟨(R Z2784 u126 126),(R Z7539 u108 108),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u16 Z584 16),(R (R Z4006 u8 8) u72 72),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1400,Z5421,Z1400,Z1400⟩,⟨Z2180,Z6418,Z2180,Z2180⟩,(R u124 Z2986 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3321,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z959 u20 20),Z4527,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u29 Z1555 29),Z5942,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2420 109),Z6620,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R Z294 u72 72),Z3575,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1127,(R (R Z4799 u8 8) u72 72),Z1127,Z1127⟩,⟨Z1818,Z6096,Z1818,Z1818⟩,⟨(R u49 Z2579 49),(R Z6975 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z522,Z3800,Z522,Z522⟩,⟨(R u93 Z1293 93),(R (R (R Z4900 u8 8) u56 56) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 (R u99 Z2015 99) 103),Z6244,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨Z2822,(R Z7614 u108 108),Z2822,Z2822⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4046 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z5499 u56 56),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u99 Z2232 99),Z6450,(R u99 Z2232 99),(R u99 Z2232 99)⟩,(R u124 Z3032 124)⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3376,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u84 Z1022 84),Z4655,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u93 Z1593 93),Z5986,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6658,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z343,Z3619,Z343,Z343⟩,⟨Z1155,(R (R Z4819 u8 8) u72 72),Z1155,Z1155⟩,⟨(R u99 Z1854 99),Z6138,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z7157 u108 108),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z547,Z3857,Z547,Z547⟩,⟨Z1342,Z4997,Z1342,Z1342⟩,⟨(R u103 Z2061 103),Z6288,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2873,Z7680,Z2873,Z2873⟩⟩,⟨⟨(R u16 Z733 16),Z4143,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u124 (R u84 Z1454 84) 124),(R Z5583 u56 56),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R Z2268 u60 60),Z6486,(R Z2268 u60 60),(R Z2268 u60 60)⟩,(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3235 u61 61),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u16 (R Z799 u8 8) 16),Z4327,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u93 Z1492 93),Z5701,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2326 109),Z6530,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u84 Z183 84),Z3488,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1042,(R (R Z4746 u8 8) u72 72),Z1042,Z1042⟩,⟨Z1712,Z6028,Z1712,Z1712⟩,⟨(R u113 Z2517 113),Z6706,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z478,Z3719,Z478,Z478⟩,⟨Z1197,(R (R (R Z4845 u8 8) u56 56) u72 72),Z1197,Z1197⟩,⟨Z1940,Z6182,Z1940,Z1940⟩,⟨(R u62 Z2752 62),(R Z7382 u108 108),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R u16 Z572 16),(R (R Z3975 u8 8) u72 72),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨Z1375,Z5236,Z1375,Z1375⟩,⟨Z2150,Z6388,Z2150,Z2150⟩,⟨(R u113 Z2921 113),(R Z7802 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3298,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z922 84),Z4442,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 Z1508 29),Z5769,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2364 109),Z6564,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z265,Z3540,Z265,Z265⟩,⟨Z1107,(R (R Z4769 u8 8) u72 72),Z1107,Z1107⟩,⟨(R Z1761 u97 97),Z6072,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2551 113),Z6862,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z504,Z3759,Z504,Z504⟩,⟨(R u84 Z1238 84),(R (R Z4871 u8 8) u72 72),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1971,Z6214,Z1971,Z1971⟩,⟨Z2802,Z7543,Z2802,Z2802⟩⟩,⟨⟨Z599,(R (R Z4013 u8 8) u72 72),Z599,Z599⟩,⟨Z1406,(R Z5439 u56 56),Z1406,Z1406⟩,⟨(R Z2185 u108 108),Z6426,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z2999⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3333,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z969 84),Z4551,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u29 Z1565 29),Z5958,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2424 109),(R Z6630 u108 108),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z298,Z3582,Z298,Z298⟩,⟨Z1135,(R (R Z4803 u8 8) u72 72),Z1135,Z1135⟩,⟨Z1832,Z6106,Z1832,Z1832⟩,⟨(R u113 Z2602 113),Z7030,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z532,Z3818,Z532,Z532⟩,⟨Z1311,Z4930,Z1311,Z1311⟩,⟨(R u103 (R u99 Z2021 99) 103),Z6254,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨(R u103 Z2829 103),Z7638,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u16 Z682 16),Z4079,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u84 Z1441 84),Z5522,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2243,Z6462,Z2243,Z2243⟩,Z3038⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3388,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1026 84),(R Z4679 u56 56),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1606,Z5998,Z1606,Z1606⟩,⟨(R u49 Z2490 49),Z6668,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3635,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1165,(R (R Z4825 u8 8) u72 72),Z1165,Z1165⟩,⟨Z1871,Z6146,Z1871,Z1871⟩,⟨(R u124 Z2659 124),Z7233,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z555,Z3873,Z555,Z555⟩,⟨Z1350,Z5007,Z1350,Z1350⟩,⟨Z2068,Z6352,Z2068,Z2068⟩,⟨Z2877,Z7711,Z2877,Z2877⟩⟩,⟨⟨(R Z771 u80 80),Z4187,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u124 Z1458 124),(R Z5594 u56 56),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2306 45),Z6494,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3259,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4343,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1496 93),Z5716,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6541 u108 108),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R u1 Z195 1),Z3495,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1070 93),(R (R Z4753 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1735,Z6038,Z1735,Z1735⟩,⟨(R u49 Z2523 49),Z6747,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z489,Z3726,Z489,Z489⟩,⟨Z1201,(R (R Z4852 u8 8) u72 72),Z1201,Z1201⟩,⟨Z1949,Z6188,Z1949,Z1949⟩,⟨Z2764,Z7500,Z2764,Z2764⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z3983 u8 8) u72 72),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1382,Z5261,Z1382,Z1382⟩,⟨Z2157,Z6396,Z2157,Z2157⟩,⟨(R u113 Z2934 113),(R Z7822 u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u124 Z3308 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z926,Z4467,Z926,Z926⟩,⟨(R u93 Z1528 93),(R Z5798 u56 56),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2394 45),(R Z6602 u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R Z270 u8 8),Z3548,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1112,(R (R Z4773 u8 8) u72 72),Z1112,Z1112⟩,⟨(R u103 (R u99 Z1797 99) 103),Z6080,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u113 Z2555 113),Z6882,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z508,Z3767,Z508,Z508⟩,⟨(R Z1251 u72 72),(R (R Z4884 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1975,Z6222,Z1975,Z1975⟩,⟨(R (R Z2810 u39 39) u56 56),Z7559,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4023 u8 8) u72 72),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1410,Z5459,Z1410,Z1410⟩,⟨Z2189,Z6434,Z2189,Z2189⟩,(R Z3020 u60 60)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3352,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z980,(R Z4575 u56 56),Z980,Z980⟩,⟨(R u29 Z1569 29),Z5966,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u16 Z2451 16),(R Z6638 u108 108),(R u16 Z2451 16),(R u16 Z2451 16)⟩⟩,⟨⟨(R Z321 u8 8),Z3591,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1143,(R (R Z4808 u8 8) u72 72),Z1143,Z1143⟩,⟨Z1836,Z6118,Z1836,Z1836⟩,⟨(R u113 (R u99 Z2613 99) 113),Z7094,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨Z537,Z3825,Z537,Z537⟩,⟨Z1322,Z4967,Z1322,Z1322⟩,⟨Z2041,(R Z6266 u108 108),Z2041,Z2041⟩,⟨(R u103 Z2833 103),(R Z7660 u108 108),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z715,Z4099,Z715,Z715⟩,⟨Z1445,(R Z5538 u56 56),Z1445,Z1445⟩,⟨Z2249,Z6470,Z2249,Z2249⟩,(R u124 Z3080 124)⟩⟩,⟨⟨⟨Z150,Z3417,Z150,Z150⟩,⟨(R u84 Z1030 84),Z4707,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u16 Z1626 16),(R Z6004 u108 108),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u49 Z2494 49),Z6678,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z429,Z3671,Z429,Z429⟩,⟨Z1172,(R (R Z4829 u8 8) u72 72),Z1172,Z1172⟩,⟨(R u109 Z1906 109),Z6154,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u124 Z2671 124),(R Z7277 u108 108),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z560,Z3877,Z560,Z560⟩,⟨Z1356,(R Z5017 u56 56),Z1356,Z1356⟩,⟨Z2083,Z6360,Z2083,Z2083⟩,⟨Z2882,Z7729,Z2882,Z2882⟩⟩,⟨⟨Z776,Z4214,Z776,Z776⟩,⟨(R u29 Z1473 29),(R Z5643 u56 56),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2314 109),(R Z6505 u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u62 (R Z3181 u61 61) 62),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u16 Z784 16),Z4234,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1485 93),Z5665,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2319 109),Z6514,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3451,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R u84 Z1035 84),(R (R Z4738 u8 8) u72 72),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1655 u80 80),Z6014,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2506 113),Z6688,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z455,Z3691,Z455,Z455⟩,⟨Z1186,(R (R Z4837 u8 8) u72 72),Z1186,Z1186⟩,⟨Z1928,Z6164,Z1928,Z1928⟩,⟨(R u113 Z2708 113),Z7338,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z565,Z3882,Z565,Z565⟩,⟨Z1362,Z5148,Z1362,Z1362⟩,⟨(R u109 Z2116 109),(R Z6374 u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2887,(R Z7753 u108 108),Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u62 Z3267 62),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z901,Z4374,Z901,Z901⟩,⟨(R u29 Z1501 29),(R Z5734 u56 56),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6550,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨(R u65 Z232 65),Z3503,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1091,(R (R Z4758 u8 8) u72 72),Z1091,Z1091⟩,⟨Z1751,Z6054,Z1751,Z1751⟩,⟨(R u49 Z2528 49),Z6798,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z497,Z3735,Z497,Z497⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R Z4859 u8 8) u72 72),(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨Z1961,Z6196,Z1961,Z1961⟩,⟨(R Z2781 u126 126),Z7521,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z581,(R (R Z3999 u8 8) u72 72),Z581,Z581⟩,⟨Z1394,Z5284,Z1394,Z1394⟩,⟨Z2170,Z6408,Z2170,Z2170⟩,⟨(R Z2970 u60 60),Z7844,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3318,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z954,(R Z4499 u56 56),Z954,Z954⟩,⟨(R Z1552 u126 126),Z5906,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2411 109),Z6612,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z291,Z3569,Z291,Z291⟩,⟨Z1120,(R (R Z4779 u8 8) u72 72),Z1120,Z1120⟩,⟨(R u103 (R u99 Z1809 99) 103),Z6090,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨Z2575,Z6951,Z2575,Z2575⟩⟩,⟨⟨Z513,Z3795,Z513,Z513⟩,⟨(R u93 Z1286 93),(R (R Z4893 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 (R u99 Z2009 99) 103),Z6238,(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨(R u103 Z2819 103),Z7596,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4031 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1416,Z5472,Z1416,Z1416⟩,⟨(R Z2215 u35 35),Z6444,(R Z2215 u35 35),(R Z2215 u35 35)⟩,(R u124 Z3029 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3372,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1019 84),Z4619,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u93 Z1590 93),Z5980,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2469,(R Z6652 u108 108),Z2469,Z2469⟩⟩,⟨⟨Z340,Z3613,Z340,Z340⟩,⟨Z1148,(R (R Z4815 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u99 Z1848 99),Z6128,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2628,Z7136,Z2628,Z2628⟩⟩,⟨⟨Z544,Z3854,Z544,Z544⟩,⟨Z1332,(R Z4987 u56 56),Z1332,Z1332⟩,⟨(R u103 Z2057 103),Z6276,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2870,(R Z7672 u108 108),Z2870,Z2870⟩⟩,⟨⟨Z722,Z4123,Z722,Z722⟩,⟨Z1451,(R Z5555 u56 56),Z1451,Z1451⟩,⟨(R Z2265 u60 60),Z6480,(R Z2265 u60 60),(R Z2265 u60 60)⟩,(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3216,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u16 Z793 16),Z4314,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1489 93),(R Z5676 u56 56),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2323 109),Z6524,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u84 Z177 84),Z3460,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1039 84),(R (R Z4742 u8 8) u72 72),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6022,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2511 113),Z6700,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z471,Z3713,Z471,Z471⟩,⟨Z1193,(R (R Z4842 u8 8) u72 72),Z1193,Z1193⟩,⟨Z1936,Z6172,Z1936,Z1936⟩,⟨(R u62 Z2742 62),(R Z7355 u108 108),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z569,Z3886,Z569,Z569⟩,⟨Z1368,Z5213,Z1368,Z1368⟩,⟨(R Z2133 u97 97),Z6382,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2892,Z7767,Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u124 Z3295 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z907 u20 20),Z4426,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1505 29),(R Z5749 u56 56),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2359 109),Z6558,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z255,Z3528,Z255,Z255⟩,⟨Z1101,(R (R Z4763 u8 8) u72 72),Z1101,Z1101⟩,⟨Z1756,Z6062,Z1756,Z1756⟩,⟨(R u49 Z2532 49),(R Z6832 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z501,Z3741,Z501,Z501⟩,⟨(R u84 Z1232 84),(R (R (R Z4864 u8 8) u56 56) u72 72),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1967,(R Z6208 u108 108),Z1967,Z1967⟩,⟨(R Z2785 u126 126),Z7540,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z585,(R (R Z4007 u8 8) u72 72),Z585,Z585⟩,⟨Z1402,Z5422,Z1402,Z1402⟩,⟨Z2182,Z6420,Z2182,Z2182⟩,(R u124 Z2987 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3324,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z960 u20 20),Z4531,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u29 Z1556 29),Z5946,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2421 109),Z6624,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z295 u72 72),Z3578,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1132,(R (R Z4800 u8 8) u72 72),Z1132,Z1132⟩,⟨Z1829,Z6098,Z1829,Z1829⟩,⟨(R u49 Z2586 49),Z6991,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z524,Z3811,Z524,Z524⟩,⟨Z1304,(R Z4917 u56 56),Z1304,Z1304⟩,⟨(R u103 (R u99 Z2016 99) 103),Z6246,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨(R u103 Z2823 103),(R Z7617 u108 108),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4047 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1438 u20 20) u60 60),Z5514,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u99 Z2233 99),Z6452,(R u99 Z2233 99),(R u99 Z2233 99)⟩,(R u124 Z3033 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3382,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1023 84),(R Z4659 u56 56),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u93 Z1594 93),Z5988,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2485 u80 80),Z6660,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u103 Z344 103),Z3620,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1158,(R (R Z4820 u8 8) u72 72),Z1158,Z1158⟩,⟨Z1856,Z6140,Z1856,Z1856⟩,⟨(R (R Z2652 u20 20) u60 60),Z7165,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z548,Z3861,Z548,Z548⟩,⟨Z1347,Z5003,Z1347,Z1347⟩,⟨(R u103 Z2062 103),Z6290,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2874,Z7681,Z2874,Z2874⟩⟩,⟨⟨Z741,Z4147,Z741,Z741⟩,⟨(R u124 Z1455 124),Z5588,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2301 45),Z6488,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u124 (R Z3099 u108 108) 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3237 u61 61),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u16 (R Z803 u8 8) 16),Z4330,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u93 Z1493 93),(R Z5704 u56 56),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2328 109),Z6532,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u84 Z187 84),Z3489,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u29 Z1044 29),(R (R (R Z4747 u8 8) u56 56) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1723,Z6030,Z1723,Z1723⟩,⟨(R u113 Z2519 113),Z6708,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z483,Z3722,Z483,Z483⟩,⟨Z1198,(R (R Z4848 u8 8) u72 72),Z1198,Z1198⟩,⟨Z1943,Z6184,Z1943,Z1943⟩,⟨(R u62 Z2754 62),Z7390,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z573,(R (R Z3978 u8 8) u72 72),Z573,Z573⟩,⟨Z1378,Z5247,Z1378,Z1378⟩,⟨Z2151,Z6390,Z2151,Z2151⟩,⟨(R u113 Z2927 113),Z7810,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3299,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z923 84),Z4447,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5770 u56 56),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2383 45),Z6565,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z267,Z3545,Z267,Z267⟩,⟨Z1108,(R (R Z4770 u8 8) u72 72),Z1108,Z1108⟩,⟨(R Z1762 u97 97),(R Z6074 u108 108),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2552 113),(R Z6868 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z505,Z3762,Z505,Z505⟩,⟨(R u84 Z1240 84),(R (R (R Z4872 u8 8) u56 56) u72 72),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1972,Z6216,Z1972,Z1972⟩,⟨Z2805,Z7544,Z2805,Z2805⟩⟩,⟨⟨Z605,(R (R Z4014 u8 8) u72 72),Z605,Z605⟩,⟨Z1407,Z5442,Z1407,Z1407⟩,⟨(R Z2186 u108 108),Z6428,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3011⟩⟩,⟨⟨⟨Z87,Z3337,Z87,Z87⟩,⟨(R u84 Z970 84),Z4554,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u29 Z1566 29),Z5960,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2435,(R Z6632 u108 108),Z2435,Z2435⟩⟩,⟨⟨(R Z299 u72 72),Z3585,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1137,(R (R Z4804 u8 8) u72 72),Z1137,Z1137⟩,⟨Z1833,Z6108,Z1833,Z1833⟩,⟨(R u113 Z2603 113),Z7035,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z533,Z3820,Z533,Z533⟩,⟨Z1315,Z4955,Z1315,Z1315⟩,⟨(R u103 (R u99 Z2022 99) 103),Z6256,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨(R u103 Z2830 103),Z7642,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z688,Z4082,Z688,Z688⟩,⟨Z1442,Z5525,Z1442,Z1442⟩,⟨Z2244,Z6464,Z2244,Z2244⟩,Z3044⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3405,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u84 Z1027 84),Z4691,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u16 Z1623 16),Z6000,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2491 49),Z6672,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z406,Z3639,Z406,Z406⟩,⟨Z1167,(R (R Z4826 u8 8) u72 72),Z1167,Z1167⟩,⟨(R Z1894 u39 39),Z6148,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u124 (R u84 Z2663 84) 124),(R Z7241 u108 108),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z556,Z3874,Z556,Z556⟩,⟨Z1353,(R Z5008 u56 56),Z1353,Z1353⟩,⟨Z2070,Z6354,Z2070,Z2070⟩,⟨Z2878,(R Z7717 u108 108),Z2878,Z2878⟩⟩,⟨⟨(R Z772 u80 80),Z4195,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u124 (R u84 Z1459 84) 124),(R Z5621 u56 56),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u45 Z2308 45),Z6496,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u124 (R Z3103 u108 108) 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3260,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4347,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1497 93),Z5718,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2333 45),(R Z6542 u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u1 Z201 1),Z3496,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u93 Z1076 93),(R (R Z4754 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1736,Z6046,Z1736,Z1736⟩,⟨(R u49 Z2524 49),Z6753,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z491,Z3729,Z491,Z491⟩,⟨Z1203,(R (R Z4853 u8 8) u72 72),Z1203,Z1203⟩,⟨Z1951,Z6190,Z1951,Z1951⟩,⟨Z2770,Z7504,Z2770,Z2770⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z3990 u8 8) u72 72),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1383,Z5262,Z1383,Z1383⟩,⟨Z2158,Z6398,Z2158,Z2158⟩,⟨Z2942,(R Z7825 u108 108),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u124 Z3309 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z927,Z4470,Z927,Z927⟩,⟨(R u93 Z1529 93),Z5801,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2395 45),(R Z6604 u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z281,Z3550,Z281,Z281⟩,⟨Z1114,(R (R Z4774 u8 8) u72 72),Z1114,Z1114⟩,⟨(R u103 (R u99 Z1798 99) 103),Z6082,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u113 Z2556 113),Z6900,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z509,Z3773,Z509,Z509⟩,⟨Z1254,(R (R (R Z4885 u8 8) u56 56) u72 72),Z1254,Z1254⟩,⟨Z1976,Z6224,Z1976,Z1976⟩,⟨Z2815,(R Z7571 u108 108),Z2815,Z2815⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4026 u8 8) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1411,(R Z5460 u56 56),Z1411,Z1411⟩,⟨Z2199,Z6436,Z2199,Z2199⟩,(R Z3021 u60 60)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3353,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z988,Z4587,Z988,Z988⟩,⟨(R u93 Z1580 93),Z5968,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2452,(R Z6640 u108 108),Z2452,Z2452⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3593,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1144,(R (R (R Z4809 u8 8) u56 56) u72 72),Z1144,Z1144⟩,⟨Z1837,Z6120,Z1837,Z1837⟩,⟨(R u113 Z2614 113),(R Z7111 u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z539,Z3830,Z539,Z539⟩,⟨Z1323,Z4979,Z1323,Z1323⟩,⟨(R (R Z2051 u39 39) u56 56),(R Z6268 u108 108),(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨Z2835,Z7662,Z2835,Z2835⟩⟩,⟨⟨(R Z718 u80 80),Z4102,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u124 Z1446 124),Z5542,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2253,Z6472,Z2253,Z2253⟩,(R u124 Z3082 124)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3422,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R u84 Z1031 84),(R (R Z4733 u8 8) u72 72),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1628,Z6006,Z1628,Z1628⟩,⟨(R u49 Z2495 49),Z6680,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3672,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1180,(R (R Z4831 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6156,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u124 (R u84 Z2672 84) 124),Z7285,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨Z561,Z3878,Z561,Z561⟩,⟨Z1357,Z5028,Z1357,Z1357⟩,⟨(R u45 Z2084 45),Z6362,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2883,Z7731,Z2883,Z2883⟩⟩,⟨⟨(R u16 Z778 16),Z4215,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u29 Z1475 29),Z5653,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2315 109),(R Z6506 u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u62 (R Z3182 u61 61) 62),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u16 Z787 16),Z4235,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1486 93),Z5666,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2320 109),Z6516,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3452,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R u84 Z1036 84),(R (R Z4739 u8 8) u72 72),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R Z1656 u80 80),Z6016,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2507 113),Z6690,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z459,Z3707,Z459,Z459⟩,⟨Z1187,(R (R Z4838 u8 8) u72 72),Z1187,Z1187⟩,⟨Z1930,Z6166,Z1930,Z1930⟩,⟨(R u113 Z2720 113),Z7342,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u16 Z566 16),Z3883,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1363,Z5150,Z1363,Z1363⟩,⟨(R u109 Z2121 109),(R Z6376 u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2888,Z7760,Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u62 Z3268 62),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z904 u20 20),Z4382,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1502 29),Z5742,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6552,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨(R u65 Z233 65),Z3505,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1095,(R (R Z4759 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1752,Z6056,Z1752,Z1752⟩,⟨(R u49 Z2529 49),Z6805,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z498,Z3737,Z498,Z498⟩,⟨(R u84 Z1228 84),(R (R Z4861 u8 8) u72 72),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1962,Z6202,Z1962,Z1962⟩,⟨(R Z2782 u126 126),Z7523,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4002 u8 8) u72 72),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1395,Z5302,Z1395,Z1395⟩,⟨Z2171,Z6410,Z2171,Z2171⟩,⟨(R u124 Z2975 124),Z7846,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3319,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z957 u20 20),Z4515,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1553,Z5930,Z1553,Z1553⟩,⟨(R u109 Z2412 109),Z6614,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z292,Z3572,Z292,Z292⟩,⟨Z1122,(R (R (R Z4780 u8 8) u56 56) u72 72),Z1122,Z1122⟩,⟨(R u103 (R u99 Z1810 99) 103),Z6092,(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨(R u49 Z2576 49),Z6958,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z518,Z3797,Z518,Z518⟩,⟨(R u93 Z1287 93),(R (R (R Z4894 u8 8) u56 56) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 (R u99 Z2010 99) 103),Z6240,(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨Z2820,(R Z7605 u108 108),Z2820,Z2820⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4034 u8 8) u56 56) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1419,Z5474,Z1419,Z1419⟩,⟨(R u99 Z2229 99),Z6446,(R u99 Z2229 99),(R u99 Z2229 99)⟩,(R u124 Z3030 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3373,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1020 84),Z4651,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u93 Z1591 93),Z5982,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2482 u108 108),Z6654,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R u103 Z341 103),Z3614,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1149,(R (R Z4816 u8 8) u72 72),Z1149,Z1149⟩,⟨(R u99 Z1850 99),Z6130,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z7145 u108 108),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z545,Z3855,Z545,Z545⟩,⟨Z1333,Z4991,Z1333,Z1333⟩,⟨(R u103 Z2058 103),Z6280,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2871,Z7673,Z2871,Z2871⟩⟩,⟨⟨Z724,Z4134,Z724,Z724⟩,⟨(R u124 Z1452 124),(R Z5568 u56 56),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R Z2266 u60 60),Z6482,(R Z2266 u60 60),(R Z2266 u60 60)⟩,(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3233 u61 61),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u16 Z796 16),Z4315,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1490 93),(R Z5689 u56 56),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2324 109),Z6528,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u84 Z181 84),Z3465,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1040 84),(R (R Z4744 u8 8) u72 72),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6024,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2514 113),Z6704,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z472,Z3716,Z472,Z472⟩,⟨Z1195,(R (R Z4843 u8 8) u72 72),Z1195,Z1195⟩,⟨Z1937,Z6178,Z1937,Z1937⟩,⟨(R u62 Z2743 62),Z7361,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u16 Z570 16),Z3935,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1369,Z5215,Z1369,Z1369⟩,⟨Z2136,Z6384,Z2136,Z2136⟩,⟨Z2893,(R Z7797 u108 108),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u124 Z3296 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z920 84),Z4427,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1506 29),Z5754,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2360 109),Z6560,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z256,Z3531,Z256,Z256⟩,⟨Z1102,(R (R (R Z4764 u8 8) u56 56) u72 72),Z1102,Z1102⟩,⟨(R Z1759 u97 97),Z6064,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2549 113),Z6838,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z502,Z3756,Z502,Z502⟩,⟨(R u84 Z1234 84),(R (R Z4869 u8 8) u72 72),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1968,Z6210,Z1968,Z1968⟩,⟨(R Z2786 u126 126),Z7541,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z593,(R (R Z4010 u8 8) u72 72),Z593,Z593⟩,⟨Z1403,Z5432,Z1403,Z1403⟩,⟨(R Z2183 u108 108),(R Z6422 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u124 Z2988 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3325,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z967 84),Z4534,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u29 Z1557 29),Z5954,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6626,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R Z296 u72 72),Z3579,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1133,(R (R Z4801 u8 8) u72 72),Z1133,Z1133⟩,⟨Z1830,Z6100,Z1830,Z1830⟩,⟨(R u49 Z2588 49),(R Z7021 u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z525,Z3813,Z525,Z525⟩,⟨Z1307,Z4924,Z1307,Z1307⟩,⟨(R u103 Z2019 103),Z6248,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2827 103),Z7625,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4055,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1439 u20 20) u60 60),(R Z5517 u56 56),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u99 Z2235 99),Z6454,(R u99 Z2235 99),(R u99 Z2235 99)⟩,(R u124 Z3034 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3385,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1024 84),Z4671,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u93 Z1595 93),Z5990,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6664,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R u103 Z345 103),Z3632,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1160,(R (R Z4821 u8 8) u72 72),Z1160,Z1160⟩,⟨Z1857,(R Z6142 u108 108),Z1857,Z1857⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z7171,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z550,Z3866,Z550,Z550⟩,⟨Z1348,Z5005,Z1348,Z1348⟩,⟨(R u103 Z2064 103),Z6292,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2875,Z7686,Z2875,Z2875⟩⟩,⟨⟨Z742,Z4150,Z742,Z742⟩,⟨(R u84 Z1456 84),Z5591,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2303 45),Z6490,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3246,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4331,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1494 93),Z5710,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2330 45),Z6538,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z189 u72 72),Z3491,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u29 Z1051 29),(R (R Z4750 u8 8) u72 72),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1733,Z6034,Z1733,Z1733⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6712,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨Z486,Z3724,Z486,Z486⟩,⟨Z1199,(R (R Z4849 u8 8) u72 72),Z1199,Z1199⟩,⟨Z1945,Z6185,Z1945,Z1945⟩,⟨(R Z2757 u56 56),Z7396,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z574,(R (R Z3979 u8 8) u72 72),Z574,Z574⟩,⟨Z1380,Z5253,Z1380,Z1380⟩,⟨Z2152,Z6392,Z2152,Z2152⟩,⟨(R u113 Z2928 113),Z7814,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3300,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z924 84),Z4451,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5773,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2385 45),Z6566,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R Z268 u8 8),Z3546,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1109,(R (R Z4771 u8 8) u72 72),Z1109,Z1109⟩,⟨(R Z1763 u97 97),(R Z6076 u108 108),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2553 113),Z6876,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z506,Z3763,Z506,Z506⟩,⟨Z1242,(R (R Z4875 u8 8) u72 72),Z1242,Z1242⟩,⟨Z1973,Z6218,Z1973,Z1973⟩,⟨(R (R Z2808 u39 39) u56 56),Z7545,(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4015 u8 8) u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1408,(R Z5450 u56 56),Z1408,Z1408⟩,⟨Z2187,Z6430,Z2187,Z2187⟩,Z3012⟩⟩,⟨⟨⟨Z88,Z3339,Z88,Z88⟩,⟨(R u84 Z971 84),Z4570,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u29 Z1567 29),Z5962,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u16 Z2442 16),(R Z6634 u108 108),(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨Z300,Z3586,Z300,Z300⟩,⟨Z1140,(R (R Z4806 u8 8) u72 72),Z1140,Z1140⟩,⟨Z1834,Z6114,Z1834,Z1834⟩,⟨(R u113 (R u99 Z2604 99) 113),Z7067,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨Z534,Z3821,Z534,Z534⟩,⟨Z1316,Z4957,Z1316,Z1316⟩,⟨(R u103 Z2027 103),Z6262,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2831,Z7647,Z2831,Z2831⟩⟩,⟨⟨Z696,Z4094,Z696,Z696⟩,⟨(R u124 Z1443 124),Z5526,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2246,(R Z6466 u108 108),Z2246,Z2246⟩,Z3051⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3410,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u84 Z1028 84),(R Z4694 u56 56),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1624,(R Z6001 u108 108),Z1624,Z1624⟩,⟨(R u49 Z2492 49),Z6674,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3641,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1169,(R (R Z4827 u8 8) u72 72),Z1169,Z1169⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6150,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u124 Z2665 124),Z7247,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z557,Z3875,Z557,Z557⟩,⟨Z1354,Z5011,Z1354,Z1354⟩,⟨Z2073,Z6356,Z2073,Z2073⟩,⟨Z2880,Z7725,Z2880,Z2880⟩⟩,⟨⟨(R Z773 u80 80),Z4203,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1469 29),Z5624,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6502,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,(R u124 (R Z3104 u108 108) 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3261,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4351,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1498 93),Z5720,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2334 45),(R Z6544 u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3498,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1077 93),(R (R Z4755 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1737,Z6048,Z1737,Z1737⟩,⟨(R u49 Z2525 49),(R Z6757 u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z492,Z3730,Z492,Z492⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R Z4854 u8 8) u72 72),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z1954,Z6192,Z1954,Z1954⟩,⟨Z2772,Z7507,Z2772,Z2772⟩⟩,⟨⟨(R u16 Z578 16),(R (R Z3991 u8 8) u72 72),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1384,Z5263,Z1384,Z1384⟩,⟨Z2159,Z6400,Z2159,Z2159⟩,⟨Z2946,(R Z7829 u108 108),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3310,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z934,Z4471,Z934,Z934⟩,⟨(R u93 Z1531 93),Z5806,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2398 45),Z6606,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z282,Z3563,Z282,Z282⟩,⟨Z1116,(R (R Z4775 u8 8) u72 72),Z1116,Z1116⟩,⟨(R u99 Z1799 99),Z6084,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u113 Z2557 113),Z6907,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z510,Z3774,Z510,Z510⟩,⟨(R u29 Z1255 29),(R (R Z4888 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 (R u99 Z2004 99) 103),Z6228,(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,⟨(R u103 Z2816 103),Z7577,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4027 u8 8) u72 72),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1412,Z5464,Z1412,Z1412⟩,⟨(R Z2210 u35 35),Z6438,(R Z2210 u35 35),(R Z2210 u35 35)⟩,(R Z3023 u60 60)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3355,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1016 84),Z4595,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u93 Z1581 93),Z5974,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u16 Z2453 16),(R Z6644 u108 108),(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3594,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1145,(R (R Z4812 u8 8) u72 72),Z1145,Z1145⟩,⟨Z1838,Z6122,Z1838,Z1838⟩,⟨(R u113 (R u99 Z2615 99) 113),Z7113,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨Z541,Z3843,Z541,Z541⟩,⟨Z1327,Z4984,Z1327,Z1327⟩,⟨(R (R Z2052 u8 8) u39 39),Z6270,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2867,Z7666,Z2867,Z2867⟩⟩,⟨⟨(R Z719 u80 80),(R Z4106 u56 56),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u84 Z1447 84),Z5544,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2255,Z6474,Z2255,Z2255⟩,(R u124 Z3083 124)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3427,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u84 Z1032 84),(R (R Z4734 u8 8) u72 72),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1650,Z6008,Z1650,Z1650⟩,⟨(R u49 Z2496 49),Z6681,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3674,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1181,(R (R Z4832 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6158,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u84 Z2673 84),Z7312,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z562,Z3879,Z562,Z562⟩,⟨Z1358,(R Z5069 u56 56),Z1358,Z1358⟩,⟨(R u45 Z2090 45),Z6364,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2884,Z7747,Z2884,Z2884⟩⟩,⟨⟨(R u16 Z780 16),Z4219,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u29 Z1477 29),Z5654,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2316 109),(R Z6508 u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u62 Z3169 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u62 (R Z3183 u61 61) 62),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u16 Z789 16),(R Z4239 u56 56),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1487 93),Z5667,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2321 109),Z6518,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u84 Z175 84),Z3456,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z1037 84),(R (R Z4740 u8 8) u72 72),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1657 u80 80),Z6018,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2508 113),Z6692,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z460,Z3708,Z460,Z460⟩,⟨Z1190,(R (R Z4839 u8 8) u72 72),Z1190,Z1190⟩,⟨Z1931,Z6168,Z1931,Z1931⟩,⟨Z2731,Z7343,Z2731,Z2731⟩⟩,⟨⟨Z567,Z3884,Z567,Z567⟩,⟨Z1364,(R Z5153 u56 56),Z1364,Z1364⟩,⟨(R u109 Z2122 109),Z6378,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2889,Z7761,Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3274,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z905 u20 20),Z4386,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1503 29),(R Z5743 u56 56),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2356 109),Z6554,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z244,Z3506,Z244,Z244⟩,⟨Z1096,(R (R Z4761 u8 8) u72 72),Z1096,Z1096⟩,⟨Z1753,Z6058,Z1753,Z1753⟩,⟨(R u49 Z2530 49),Z6817,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z499,Z3738,Z499,Z499⟩,⟨Z1229,(R (R Z4862 u8 8) u72 72),Z1229,Z1229⟩,⟨Z1963,Z6204,Z1963,Z1963⟩,⟨Z2783,Z7530,Z2783,Z2783⟩⟩,⟨⟨(R u16 Z583 16),(R (R Z4003 u8 8) u72 72),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1396,Z5418,Z1396,Z1396⟩,⟨Z2179,Z6412,Z2179,Z2179⟩,⟨(R u124 Z2976 124),Z7848,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3320,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z958 u20 20),Z4519,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u29 Z1554 29),Z5938,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6616,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z293,Z3574,Z293,Z293⟩,⟨Z1124,(R (R Z4783 u8 8) u72 72),Z1124,Z1124⟩,⟨(R u99 (R Z1815 u97 97) 99),Z6094,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u49 Z2577 49),Z6970,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z519,Z3799,Z519,Z519⟩,⟨(R u93 Z1292 93),(R (R Z4897 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2013 103),Z6242,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u103 Z2821 103),Z7611,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z4035 u8 8) u56 56) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1425,(R Z5477 u56 56),Z1425,Z1425⟩,⟨(R u99 Z2230 99),Z6448,(R u99 Z2230 99),(R u99 Z2230 99)⟩,(R u124 Z3031 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3375,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1021 84),Z4654,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u93 Z1592 93),Z5984,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6656,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u103 Z342 103),Z3615,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1154,(R (R Z4817 u8 8) u72 72),Z1154,Z1154⟩,⟨(R u99 Z1851 99),Z6132,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z7151,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z546,Z3856,Z546,Z546⟩,⟨Z1341,Z4996,Z1341,Z1341⟩,⟨(R u103 Z2059 103),Z6284,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2872,Z7679,Z2872,Z2872⟩⟩,⟨⟨(R u16 Z729 16),Z4139,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u84 Z1453 84),Z5571,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R Z2267 u60 60),Z6484,(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3234 u61 61),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u16 (R Z798 u8 8) 16),Z4319,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u93 Z1491 93),(R Z5694 u56 56),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2325 109),Z6529,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z182,Z3471,Z182,Z182⟩,⟨(R u84 Z1041 84),(R (R Z4745 u8 8) u72 72),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6026,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2515 113),Z6705,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z475,Z3718,Z475,Z475⟩,⟨Z1196,(R (R Z4844 u8 8) u72 72),Z1196,Z1196⟩,⟨Z1939,Z6180,Z1939,Z1939⟩,⟨(R u62 Z2751 62),Z7376,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z3974 u8 8) u72 72),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1370,(R Z5231 u56 56),Z1370,Z1370⟩,⟨Z2138,Z6386,Z2138,Z2138⟩,⟨(R u49 Z2895 49),(R Z7798 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u124 Z3297 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z921 84),Z4430,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5757 u56 56),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2362 109),Z6562,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z257,Z3536,Z257,Z257⟩,⟨Z1106,(R (R Z4767 u8 8) u72 72),Z1106,Z1106⟩,⟨(R Z1760 u97 97),Z6070,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2550 113),Z6847,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z503,Z3758,Z503,Z503⟩,⟨Z1236,(R (R Z4870 u8 8) u72 72),Z1236,Z1236⟩,⟨Z1969,Z6212,Z1969,Z1969⟩,⟨Z2787,Z7542,Z2787,Z2787⟩⟩,⟨⟨Z594,(R (R Z4011 u8 8) u72 72),Z594,Z594⟩,⟨Z1404,Z5434,Z1404,Z1404⟩,⟨(R Z2184 u108 108),(R Z6424 u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R Z2997 u126 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3328,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z968 84),(R Z4539 u56 56),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u29 Z1564 29),Z5956,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6628,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R Z297 u72 72),Z3581,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1134,(R (R Z4802 u8 8) u72 72),Z1134,Z1134⟩,⟨Z1831,Z6102,Z1831,Z1831⟩,⟨(R u49 Z2590 49),Z7029,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z531,Z3816,Z531,Z531⟩,⟨Z1309,Z4925,Z1309,Z1309⟩,⟨(R u103 (R u99 Z2020 99) 103),Z6252,(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨Z2828,Z7631,Z2828,Z2828⟩⟩,⟨⟨Z671,Z4075,Z671,Z671⟩,⟨Z1440,Z5521,Z1440,Z1440⟩,⟨(R Z2238 u108 108),Z6456,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u124 Z3035 124)⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3386,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u84 Z1025 84),Z4675,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1604,Z5992,Z1604,Z1604⟩,⟨(R (R Z2487 u80 80) u108 108),Z6666,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R u103 Z346 103),Z3633,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1161,(R (R (R Z4822 u8 8) u56 56) u72 72),Z1161,Z1161⟩,⟨(R Z1870 u108 108),(R Z6144 u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z7207,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z551,Z3868,Z551,Z551⟩,⟨Z1349,Z5006,Z1349,Z1349⟩,⟨Z2067,Z6350,Z2067,Z2067⟩,⟨Z2876,Z7696,Z2876,Z2876⟩⟩,⟨⟨Z750,Z4170,Z750,Z750⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5593,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u45 Z2305 45),Z6492,(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R u124 (R Z3101 u108 108) 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3258,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4334,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1495 93),Z5712,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2331 45),Z6540,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z194,Z3493,Z194,Z194⟩,⟨(R u29 Z1057 29),(R (R Z4751 u8 8) u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1734,Z6036,Z1734,Z1734⟩,⟨Z2522,Z6730,Z2522,Z2522⟩⟩,⟨⟨Z488,Z3725,Z488,Z488⟩,⟨Z1200,(R (R Z4850 u8 8) u72 72),Z1200,Z1200⟩,⟨Z1946,Z6186,Z1946,Z1946⟩,⟨Z2763,Z7493,Z2763,Z2763⟩⟩,⟨⟨Z575,(R (R Z3982 u8 8) u72 72),Z575,Z575⟩,⟨Z1381,(R Z5254 u56 56),Z1381,Z1381⟩,⟨Z2156,Z6394,Z2156,Z2156⟩,⟨(R u113 Z2933 113),Z7816,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u124 Z3307 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z925 84),(R Z4455 u56 56),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 Z1527 93),(R Z5785 u56 56),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2386 45),Z6568,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z269 u8 8),Z3547,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1111,(R (R Z4772 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u103 (R u99 Z1796 99) 103),Z6078,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u113 Z2554 113),Z6880,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z507,Z3765,Z507,Z507⟩,⟨(R u84 Z1245 84),(R (R Z4883 u8 8) u72 72),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z1974,Z6220,Z1974,Z1974⟩,⟨(R Z2809 u56 56),(R Z7551 u108 108),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4022 u8 8) u72 72),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1409,Z5454,Z1409,Z1409⟩,⟨(R Z2188 u108 108),Z6432,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3018⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3351,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z979,(R Z4574 u56 56),Z979,Z979⟩,⟨(R u29 Z1568 29),Z5964,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u16 Z2445 16),(R Z6636 u108 108),(R u16 Z2445 16),(R u16 Z2445 16)⟩⟩,⟨⟨Z314,Z3589,Z314,Z314⟩,⟨Z1142,(R (R Z4807 u8 8) u72 72),Z1142,Z1142⟩,⟨Z1835,Z6116,Z1835,Z1835⟩,⟨(R u113 Z2605 113),Z7087,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z536,Z3823,Z536,Z536⟩,⟨Z1321,Z4966,Z1321,Z1321⟩,⟨Z2030,Z6264,Z2030,Z2030⟩,⟨(R u103 Z2832 103),Z7651,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z714,Z4095,Z714,Z714⟩,⟨(R u84 Z1444 84),(R Z5528 u56 56),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2247,(R Z6468 u108 108),Z2247,Z2247⟩,(R u124 Z3079 124)⟩⟩,⟨⟨⟨Z141,Z3413,Z141,Z141⟩,⟨(R u84 Z1029 84),(R Z4695 u56 56),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u16 Z1625 16),(R Z6002 u108 108),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2493 49),Z6676,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3668,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1170,(R (R Z4828 u8 8) u72 72),Z1170,Z1170⟩,⟨(R u109 Z1905 109),Z6152,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z7271,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z559,Z3876,Z559,Z559⟩,⟨Z1355,Z5016,Z1355,Z1355⟩,⟨(R Z2082 u72 72),Z6358,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2881,Z7726,Z2881,Z2881⟩⟩,⟨⟨(R Z774 u80 80),Z4211,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1471 29),(R Z5634 u56 56),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2313 109),Z6504,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3263,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4355 u56 56),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1499 93),Z5724,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6546,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨(R u65 Z226 65),Z3500,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1082 93),(R (R Z4756 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1749,Z6050,Z1749,Z1749⟩,⟨(R u49 Z2526 49),Z6763,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z495,Z3732,Z495,Z495⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z4855 u8 8) u56 56) u72 72),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨Z1956,Z6193,Z1956,Z1956⟩,⟨Z2773,Z7511,Z2773,Z2773⟩⟩,⟨⟨Z579,(R (R Z3994 u8 8) u72 72),Z579,Z579⟩,⟨Z1385,(R Z5264 u56 56),Z1385,Z1385⟩,⟨Z2161,Z6402,Z2161,Z2161⟩,⟨(R u62 Z2953 62),(R Z7831 u108 108),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3314 u126 126),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z936,Z4474,Z936,Z936⟩,⟨(R u93 Z1532 93),(R Z5807 u56 56),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2409 109),Z6608,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z283,Z3564,Z283,Z283⟩,⟨Z1117,(R (R Z4777 u8 8) u72 72),Z1117,Z1117⟩,⟨(R u99 Z1800 99),Z6086,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u113 Z2558 113),Z6916,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z511,Z3793,Z511,Z511⟩,⟨(R u29 Z1260 29),(R (R Z4889 u8 8) u72 72),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2006 103),Z6230,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2817,Z7587,Z2817,Z2817⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4029 u8 8) u72 72),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1413,Z5466,Z1413,Z1413⟩,⟨(R Z2211 u35 35),Z6440,(R Z2211 u35 35),(R Z2211 u35 35)⟩,(R u124 Z3026 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3357,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1017 84),Z4599,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u93 Z1582 93),Z5976,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u16 Z2454 16),(R Z6648 u108 108),(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3595,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1146,(R (R Z4813 u8 8) u72 72),Z1146,Z1146⟩,⟨(R u99 Z1845 99),Z6124,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u113 Z2616 113),Z7127,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z542,Z3847,Z542,Z542⟩,⟨Z1329,Z4985,Z1329,Z1329⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),Z6272,(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,⟨Z2868,(R Z7668 u108 108),Z2868,Z2868⟩⟩,⟨⟨(R Z720 u80 80),(R Z4107 u56 56),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5546,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨Z2260,Z6476,Z2260,Z2260⟩,(R u124 Z3085 124)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3428,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u84 Z1033 84),(R (R Z4736 u8 8) u72 72),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R Z1653 u80 80),Z6010,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2497 49),Z6682,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3675,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1183,(R (R Z4833 u8 8) u72 72),Z1183,Z1183⟩,⟨Z1924,Z6160,Z1924,Z1924⟩,⟨(R u124 (R u84 Z2674 84) 124),Z7319,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z563,Z3880,Z563,Z563⟩,⟨Z1359,Z5089,Z1359,Z1359⟩,⟨(R u109 Z2110 109),Z6370,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2885,(R Z7750 u108 108),Z2885,Z2885⟩⟩,⟨⟨(R u16 Z781 16),Z4227,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5656,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2317 109),Z6510,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u62 (R Z3179 u61 61) 62)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38587 ok38587)
