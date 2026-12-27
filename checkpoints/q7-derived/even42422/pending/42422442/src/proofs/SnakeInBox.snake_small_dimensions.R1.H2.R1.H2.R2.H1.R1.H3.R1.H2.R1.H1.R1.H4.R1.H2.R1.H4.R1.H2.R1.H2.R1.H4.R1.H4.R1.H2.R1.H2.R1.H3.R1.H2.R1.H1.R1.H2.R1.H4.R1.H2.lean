import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s29441 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440973) (lf 57349) (lf 57349)) (node (lf 59926403915789) (lf 1144014369366392848) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162629) (lf 1144046255204073536) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091597) (lf 1098956382189322254) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 40133315338247) (lf 100066497314832) (lf 40133315338247) (lf 40133315338247)) (node (lf 31339638464533) (lf 94564442964012) (lf 31339638464533) (lf 31339638464533)) (node (lf 990909030104334484) (lf 1144046255204073568) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9445818464107210014896) (lf 828759099465728036) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1243039680132456466) (lf 12215148598) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 1548467) (lf 11677728814) (lf 1548467) (lf 1548467)) (node (lf 16980353237) (lf 1130531063107223622) (lf 16980353237) (lf 16980353237)) (node (lf 7852466233) (lf 1098986073030033476) (lf 7852466233) (lf 7852466233))) (node (node (lf 10773348927598900822020) (lf 16107724912) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412670172896167502018) (lf 963870381587300406) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449944167) (lf 96766419206156) (lf 7449944167) (lf 7449944167)) (node (lf 3211529) (lf 1153035866970128452) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204363) (lf 3440993) (lf 1204363) (lf 1204363)) (node (lf 8707709976289488486564) (lf 112156629106704) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886822541) (lf 116561923440716) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826572574767) (lf 1107982275289464852) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 11476770955) (lf 131952334995472) (lf 11476770955) (lf 11476770955)) (node (lf 9002857885867424759956) (lf 11543511084) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804653068487) (lf 1130504671069667342) (lf 135804653068487) (lf 135804653068487)) (node (lf 8389566517) (lf 8781587017975575740452) (lf 8389566517) (lf 8389566517))) (node (node (lf 14295670933) (lf 1335360) (lf 14295670933) (lf 14295670933)) (node (lf 8389107757) (lf 9372080992216517935150) (lf 8389107757) (lf 8389107757)) (node (lf 12986944728738600517712) (lf 1130538762775740532) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14020088513050675347516) (lf 129754184122456) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12282290311) (lf 1080981565829988419) (lf 12282290311) (lf 12282290311)) (node (lf 1646665) (lf 116560447045686) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 1153051256375050252) (lf 16040911015) (lf 16040911015)) (node (lf 3359007) (lf 1098992666073038928) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9463472261) (lf 3285391) (lf 9463472261) (lf 9463472261)) (node (lf 105015240155303) (lf 138546787385360) (lf 105015240155303) (lf 105015240155303)) (node (lf 62127843385361) (lf 1135019264605683788) (lf 62127843385361) (lf 62127843385361)) (node (lf 1144046262788374702) (lf 9002758787979561713686) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 13758472325) (lf 107213927219244) (lf 13758472325) (lf 13758472325)) (node (lf 135802102669491) (lf 98967723868206) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510288981) (lf 1130504672680280102) (lf 6510288981) (lf 6510288981)) (node (lf 1135041811574325428) (lf 7674674288259443916838) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 12416376981) (lf 963880277192015939) (lf 12416376981) (lf 12416376981)) (node (lf 1040447) (lf 1144013269854847028) (lf 1040447) (lf 1040447)) (node (lf 1925351) (lf 828737104132898824) (lf 1925351) (lf 1925351)) (node (lf 141304358953183) (lf 140753998577782) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 12416589989) (lf 918828887084204048) (lf 12416589989) (lf 12416589989)) (node (lf 57729259970569) (lf 9372080996614564446262) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175145161) (lf 792724803412082702) (lf 16175145161) (lf 16175145161)) (node (lf 3457325) (lf 140753863868504) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1543626759) (lf 3441021) (lf 1543626759) (lf 1543626759)) (node (lf 11879702701) (lf 98967589650476) (lf 11879702701) (lf 11879702701)) (node (lf 1744981) (lf 17046683744) (lf 1744981) (lf 1744981)) (node (lf 132507192074449) (lf 9076626829067826954262) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 44531361882121) (lf 819754099167117364) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825655861) (lf 95663954591790) (lf 3825655861) (lf 3825655861)) (node (lf 2056413) (lf 1130511270958104632) (lf 2056413) (lf 2056413)) (node (lf 140204310323383) (lf 9076861025044543668262) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 157236471513110) (lf 112163273048140) (lf 157236471513110) (lf 157236471513110)) (node (lf 1630403) (lf 954862083492184116) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 9002947931467330224136) (lf 7315693605) (lf 7315693605)) (node (lf 17249042672) (lf 1107986671322464312) (lf 17249042672) (lf 17249042672))) (node (node (lf 1400875) (lf 819754091852234768) (lf 1400875) (lf 1400875)) (node (lf 936859236700815496) (lf 16107044928) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 62129722662957) (lf 7305739393590442262542) (lf 62129722662957) (lf 62129722662957)) (lf 3506497)))) (node (node (node (node (lf 286727) (lf 3391829) (lf 286727) (lf 286727)) (node (lf 11068532865973856010252) (lf 116553870213136) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 100344237589254090412032012) (lf 8855355999663247949896) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127590573) (lf 1153051256509267982) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1188989884648439812) (lf 109962102112272) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 93091568025198314593337380) (lf 7822320301741961707564) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269653250196) (lf 138000521560072) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1990771) (lf 1098975077108449316) (lf 1990771) (lf 1990771))) (node (node (lf 12147925139) (lf 963877534855512118) (lf 12147925139) (lf 12147925139)) (node (lf 1564843) (lf 954858784957300782) (lf 1564843) (lf 1564843)) (node (lf 2072797) (lf 140754334302278) (lf 2072797) (lf 2072797)) (node (lf 1693418338862694456) (lf 108863463030854) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 15369412773) (lf 17046986878) (lf 15369412773) (lf 15369412773)) (node (lf 8412670172895966150788) (lf 109963377180726) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986864231) (lf 828739303156154380) (lf 7986864231) (lf 7986864231)) (node (lf 3326217) (lf 140750642413636) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3539297) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488437388) (lf 14227767312) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132620) (lf 138552156323916) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13503584177088541540398) (lf 1153029266679037972) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 909820592747806859) (lf 139646432731152) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1499191) (lf 8855392013067104190508) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951430) (lf 1130504671472320532) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104664576213) (lf 140748494929956) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3691175943) (lf 117658683621440) (lf 3691175943) (lf 3691175943)) (node (lf 1548461) (lf 100067638165556) (lf 1548461) (lf 1548461)) (node (lf 1585320401323098192) (lf 7674485120582419595272) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141304224719085) (lf 17181311064) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 127005875364007) (lf 131948912312387) (lf 127005875364007) (lf 127005875364007)) (node (lf 40136939708425) (lf 138550679928886) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 666610816082149390) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490079) (lf 9076843033735778336848) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000375941) (lf 3408241) (lf 10000375941) (lf 10000375941)) (node (lf 131403519221903) (lf 1144052852273938448) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027423944) (lf 9372081008709192351820) (lf 14027423944) (lf 14027423944)) (node (lf 62129856946281) (lf 882802294054748182) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1140973579) (lf 819750800632234030) (lf 1140973579) (lf 1140973579)) (node (lf 135801968418983) (lf 7527091332868290822190) (lf 135801968418983) (lf 135801968418983)) (node (lf 778333) (lf 1130531060959739942) (lf 778333) (lf 778333)) (node (lf 8523800679) (lf 882796792335859750) (lf 8523800679) (lf 8523800679))) (node (node (lf 1220745) (lf 1135017065582231619) (lf 1220745) (lf 1220745)) (node (lf 139650796011694) (lf 7896125296833490157620) (lf 139650796011694) (lf 139650796011694)) (node (lf 1990891) (lf 7674728314962298044424) (lf 1990891) (lf 1990891)) (node (lf 140204310388959) (lf 9002893914660080746552) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 15637880997) (lf 1080958476085461008) (lf 15637880997) (lf 15637880997)) (node (lf 57730333745161) (lf 1080973869248479296) (lf 57730333745161) (lf 57730333745161)) (node (lf 109412288176133265261412394) (lf 747675609374965774) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3506479) (lf 9076870070726705397868) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4765048839) (lf 3359103) (lf 4765048839) (lf 4765048839)) (node (lf 131953275027628) (lf 9297969755648862617644) (lf 131953275027628) (lf 131953275027628)) (node (lf 64327403610133) (lf 8855401042256591503444) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507191877809) (lf 8560181045397803286550) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1225023080250834952) (lf 918833285130903604) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 12416639157) (lf 109962840309806) (lf 12416639157) (lf 12416639157)) (node (lf 1728715) (lf 1130533261190987832) (lf 1728715) (lf 1728715)) (node (lf 1144050111280234678) (lf 936849889374634040) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 303139) (lf 1135019269370642508) (lf 303139) (lf 303139)) (node (lf 46734412161093) (lf 963869282746941492) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906709733) (lf 140746615881736) (lf 15906709733) (lf 15906709733)) (node (lf 3260675) (lf 9076861034940148318264) (lf 3260675) (lf 3260675))) (node (node (lf 7181033515) (lf 954862082686615568) (lf 7181033515) (lf 7181033515)) (node (lf 1044949476249731208) (lf 116554675683392) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 68726792429613) (lf 9076626824669780443150) (lf 68726792429613) (lf 68726792429613)) (lf 3195205)))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 1138821) (lf 1138821)) (node (lf 130303739125925) (lf 139646432968720) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323595) (lf 131954818023496) (lf 130306155323595) (lf 130306155323595)) (node (lf 9298240007368016167084) (lf 792716007721582612) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13490004103) (lf 112163272884240) (lf 13490004103) (lf 13490004103)) (node (lf 134702322573477) (lf 112161729380396) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426915254295) (lf 137997836812296) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443662515) (lf 9002839860469435924516) (lf 16443662515) (lf 16443662515))) (node (node (lf 117110136283283) (lf 1135007172595253302) (lf 117110136283283) (lf 117110136283283)) (node (lf 2056363) (lf 963865984212058158) (lf 2056363) (lf 2056363)) (node (lf 794719) (lf 138005084799064) (lf 794719) (lf 794719)) (node (lf 1040507) (lf 114361021169744) (lf 1040507) (lf 1040507))) (node (node (lf 1368103) (lf 963886881576763476) (lf 1368103) (lf 1368103)) (node (lf 12027736550504384708614) (lf 9298059833138968330294) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986798631) (lf 9002893890470824935436) (lf 7986798631) (lf 7986798631)) (node (lf 3490065) (lf 936857580050448454) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1409359877) (lf 3342691) (lf 1409359877) (lf 1409359877)) (node (lf 61026049777679) (lf 16912449552) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750395977) (lf 8855392030659290234956) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735783) (lf 9076861015148939018260) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 42334217707533) (lf 810742501865848876) (lf 42334217707533) (lf 42334217707533)) (node (lf 30239992635415) (lf 8855401020266358947884) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568553853078) (lf 1130538756333289492) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104664461493) (lf 891809494383247398) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14429642899) (lf 138549404860480) (lf 14429642899) (lf 14429642899)) (node (lf 4362592311) (lf 900818886352961588) (lf 4362592311) (lf 4362592311)) (node (lf 876647) (lf 7305658325498614562824) (lf 876647) (lf 876647)) (node (lf 9445872513900345000124) (lf 140753059053672) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12416508069) (lf 138546787385411) (lf 12416508069) (lf 12416508069)) (node (lf 57730333745223) (lf 963870382258569270) (lf 57730333745223) (lf 57730333745223)) (node (lf 7584161865) (lf 6789077437138304417806) (lf 7584161865) (lf 7584161865)) (node (lf 3309861) (lf 1153052360450097232) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221666949) (lf 3424633) (lf 13221666949) (lf 13221666949)) (node (lf 105015105872015) (lf 7822203208151649861676) (lf 105015105872015) (lf 105015105872015)) (node (lf 5839167571) (lf 138552693194836) (lf 5839167571) (lf 5839167571)) (node (lf 1657386792662171728) (lf 1044931880640380950) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 95667109314694) (lf 11678277678) (lf 95667109314694) (lf 95667109314694)) (node (lf 7010591510958326464662) (lf 819750796135940142) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778323) (lf 101166881923128) (lf 778323) (lf 778323)) (node (lf 7986667575) (lf 8560181054193896308774) (lf 7986667575) (lf 7986667575))) (node (node (lf 101165137297544) (lf 13691543628) (lf 101165137297544) (lf 101165137297544)) (node (lf 175926223028284) (lf 9371864822732938641460) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990819) (lf 7674737322161552801800) (lf 1990819) (lf 1990819)) (node (lf 9445881521099733975230) (lf 936849883469054008) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15637815433) (lf 95661806960656) (lf 15637815433) (lf 15637815433)) (node (lf 128106595147973) (lf 954875276826345536) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943819) (lf 891809492772634638) (lf 16040943819) (lf 16040943819)) (node (lf 3424567) (lf 1153056760912593012) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10134610055) (lf 3506559) (lf 10134610055) (lf 10134610055)) (node (lf 12282405043) (lf 100067101294636) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726248130400632852) (lf 1135023662652194900) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419347153) (lf 1107967979624792086) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12013707411) (lf 963869282075697204) (lf 12013707411) (lf 12013707411)) (node (lf 499763) (lf 7822338317239982850094) (lf 499763) (lf 499763)) (node (lf 1810525) (lf 140749837393976) (lf 1810525) (lf 1810525)) (node (lf 7986913385) (lf 1071957878195994680) (lf 7986913385) (lf 7986913385))) (node (node (lf 1368227) (lf 14362001475) (lf 1368227) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 1144013269855109172) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443613413) (lf 1153051256106614792) (lf 16443613413) (lf 16443613413)) (node (lf 3326211) (lf 1153055657374416952) (lf 3326211) (lf 3326211))) (node (node (lf 11745452171) (lf 1144013269854748688) (lf 11745452171) (lf 11745452171)) (node (lf 12175328511995280900106) (lf 117654187327552) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 132507057873101) (lf 8560172033800502018062) (lf 132507057873101) (lf 132507057873101)) (lf 3342661)))) (node (node (node (node (lf 1138823) (lf 3391835) (lf 1138823) (lf 1138823)) (node (lf 130304007577741) (lf 109957605818384) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323589) (lf 9371900862525073948744) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298240007367613317292) (lf 891809493175287828) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1138699) (lf 117658683621392) (lf 1138699) (lf 1138699)) (node (lf 103915996881045) (lf 9298077842039919706156) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038939215151126) (lf 1130504670935449612) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9224480056519836713138) (lf 891802892078989348) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12147925125) (lf 109955995140131) (lf 12147925125) (lf 12147925125)) (node (lf 4362575917) (lf 1135002771931267118) (lf 4362575917) (lf 4362575917)) (node (lf 17114587351) (lf 1130537662458789992) (lf 17114587351) (lf 17114587351)) (node (lf 2056435) (lf 1098992670099800144) (lf 2056435) (lf 2056435))) (node (node (lf 10847144912192639614982) (lf 1135023665269669972) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1035945575462789314) (lf 918834385984782390) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638257863) (lf 1098955282677694476) (lf 15638257863) (lf 15638257863)) (node (lf 3277077) (lf 9076861042636729712710) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630618117) (lf 3342697) (lf 4630618117) (lf 4630618117)) (node (lf 11142328850567594819598) (lf 1080980466318344208) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 53331750395921) (lf 8855401037858544992332) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203773452463) (lf 7305658333195195957270) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11610988683) (lf 13087637548) (lf 11610988683) (lf 11610988683)) (node (lf 93694038668630720082395158) (lf 1144008871808598060) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5973401685) (lf 1130512368188047382) (lf 5973401685) (lf 5973401685)) (node (lf 1135041812513980596) (lf 1098975077242667046) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 118209782145171) (lf 13423370312) (lf 118209782145171) (lf 118209782145171)) (node (lf 516151) (lf 963869282075672628) (lf 516151) (lf 516151)) (node (lf 1925349) (lf 1044931879700856840) (lf 1925349) (lf 1925349)) (node (lf 14093884496544902398014) (lf 1099009162774216814) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11879637129) (lf 1144046257687216240) (lf 11879637129) (lf 11879637129)) (node (lf 57729796874309) (lf 1135007169977778230) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257865) (lf 7674584203072756809742) (lf 15638257865) (lf 15638257865)) (node (lf 3260711) (lf 1108015258624950360) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1006706695) (lf 3219847) (lf 1006706695) (lf 1006706695)) (node (lf 8781442908838841073806) (lf 9297942734051098345516) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14295916691) (lf 138552827412566) (lf 14295916691) (lf 14295916691)) (node (lf 141303419363565) (lf 7305739397988488773654) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 11678113926) (lf 95668451147822) (lf 11678113926) (lf 11678113926)) (node (lf 9076653869361651826838) (lf 918829986595995694) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765696389844770111562) (lf 16845766744) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 140204310421719) (lf 8560226090190170095654) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1548429) (lf 954875284275494988) (lf 1548429) (lf 1548429)) (node (lf 581699) (lf 131953475846196) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 936823495189987336) (lf 7047258181) (lf 7047258181)) (node (lf 141304291885296) (lf 9076734934150581715000) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 1044931881714614408) (lf 95663954444304) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 128107132035269) (lf 1144026463994478656) (lf 128107132035269) (lf 128107132035269)) (node (lf 1941613) (lf 1071953477867782158) (lf 1941613) (lf 1941613)) (lf 3375425))) (node (node (node (lf 13355901063) (lf 95668450738192) (lf 13355901063) (lf 13355901063)) (node (lf 16308953267) (lf 9297978762848117375020) (lf 16308953267) (lf 16308953267)) (node (lf 134705007206597) (lf 1080981565830070358) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303419314353) (lf 9076861016248450646038) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 46732801122323) (lf 1144013272338382900) (lf 46732801122323) (lf 46732801122323)) (node (lf 1007679) (lf 9298077843139431333934) (lf 1007679) (lf 1007679)) (node (lf 6241820749) (lf 138001863344196) (lf 6241820749) (lf 6241820749)) (node (lf 7986815033) (lf 891820490170613828) (lf 7986815033) (lf 7986815033))) (node (node (lf 29140078338053) (lf 1597536) (lf 29140078338053) (lf 29140078338053)) (node (lf 112713432342661) (lf 900819985864589366) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547813) (lf 7674584201973245181964) (lf 16443547813) (lf 16443547813)) (node (lf 3514795) (lf 8560181070686570725444) (lf 3514795) (lf 3514795))) (node (node (lf 1417261) (lf 12214255632) (lf 1417261) (lf 1417261)) (node (lf 1053954476615417994) (lf 131948912312384) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 130307900154029) (lf 936826793724870670) (lf 130307900154029) (lf 130307900154029)) (lf 3342663))))) (node (node (node (node (node (lf 90117) (lf 3457357) (lf 90117) (lf 90117)) (node (lf 11068316684945203691532) (lf 109955995140112) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 44535388872717) (lf 1144052852273938496) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091565) (lf 140747018534926) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1188959098322862084) (lf 4295254032) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 64325255864357) (lf 1135001672419377196) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098999269653364884) (lf 1144052852273938528) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8892402629997261095088) (lf 891809494249029668) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10182981059645083369476) (lf 13087719478) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1548459) (lf 131953073193006) (lf 1548459) (lf 1548459)) (node (lf 1810645) (lf 1130533262130511942) (lf 1810645) (lf 1810645)) (node (lf 7047159865) (lf 1107993272284790852) (lf 7047159865) (lf 7047159865))) (node (node (lf 12148121765) (lf 16912769148) (lf 12148121765) (lf 12148121765)) (node (lf 7822338331541218279556) (lf 100062001102902) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7986815079) (lf 1098975075497836556) (lf 7986815079) (lf 7986815079)) (node (lf 3227913) (lf 1044942872669519940) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335435) (lf 3473761) (lf 1335435) (lf 1335435)) (node (lf 8707655931444491223180) (lf 1080976068271767568) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898132676) (lf 117661435084876) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826438324271) (lf 140749300727828) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 13624254603) (lf 131954482479120) (lf 13624254603) (lf 13624254603)) (node (lf 9002839869819446395028) (lf 138550008840236) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609976533143) (lf 1130512367651176462) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852433461) (lf 9002947946860493013028) (lf 7852433461) (lf 7852433461))) (node (node (lf 1237015) (lf 548928) (lf 1237015) (lf 1237015)) (node (lf 12685058221) (lf 819754092523339828) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457348696) (lf 140754334695542) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14020088513050675216444) (lf 130853695766616) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 15503646887) (lf 1135024762163740739) (lf 15503646887) (lf 15503646887)) (node (lf 44535120453701) (lf 117659958689846) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781959) (lf 9003083041655174840332) (lf 16577781959) (lf 16577781959)) (node (lf 3408159) (lf 1107999865461997648) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10000343173) (lf 3309935) (lf 10000343173) (lf 10000343173)) (node (lf 97318524477583) (lf 139646433230864) (lf 97318524477583) (lf 97318524477583)) (node (lf 62128917192721) (lf 1144026463994642508) (lf 62128917192721) (lf 62128917192721)) (node (lf 1144046262788341934) (lf 9076545764274534137878) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 13758734477) (lf 1135001675037114412) (lf 13758734477) (lf 13758734477)) (node (lf 135802505339063) (lf 7896017207143898185774) (lf 135802505339063) (lf 135802505339063)) (node (lf 5973385289) (lf 1130511269750145062) (lf 5973385289) (lf 5973385289)) (node (lf 2023543) (lf 828753596807315494) (lf 2023543) (lf 2023543))) (node (node (lf 1237129) (lf 963880284506996808) (lf 1237129) (lf 1237129)) (node (lf 12819292335) (lf 900818887963639860) (lf 12819292335) (lf 12819292335)) (node (lf 1990887) (lf 9002839845076273135624) (lf 1990887) (lf 1990887)) (node (lf 141304358953151) (lf 7305793459875714990136) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 11879620745) (lf 11543085072) (lf 11879620745) (lf 11879620745)) (node (lf 57730333810761) (lf 13422362688) (lf 57730333810761) (lf 57730333810761)) (node (lf 1080992019110461640) (lf 6789149494732342476814) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3522861) (lf 9076861061328427384936) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4764852231) (lf 3473789) (lf 4764852231) (lf 4764852231)) (node (lf 132503030849709) (lf 7896017206044386557996) (lf 132503030849709) (lf 132503030849709)) (node (lf 51133264076821) (lf 138554572243056) (lf 51133264076821) (lf 51133264076821)) (node (lf 132507192074417) (lf 1153022669743390742) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1224988445433233416) (lf 98966985769012) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 4362543159) (lf 1080959575597252654) (lf 4362543159) (lf 4362543159)) (node (lf 1827027) (lf 1130512370469748792) (lf 1827027) (lf 1827027)) (node (lf 140204310192311) (lf 1153055656166457382) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 157236471513102) (lf 1080976068271767587) (lf 157236471513102) (lf 157236471513102)) (node (lf 1663171) (lf 8855392017465150701620) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 1153035862943596552) (lf 7852564549) (lf 7852564549)) (node (lf 3162371) (lf 140749837107256) (lf 3162371) (lf 3162371))) (node (node (lf 3154485291) (lf 98960341893136) (lf 3154485291) (lf 3154485291)) (node (lf 8560226109437932765320) (lf 16912449600) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68727060930637) (lf 7674674275065304383502) (lf 68727060930637) (lf 68727060930637)) (lf 3522881)))) (node (node (node (node (lf 548871) (lf 3424597) (lf 548871) (lf 548871)) (node (lf 97318390292621) (lf 6442975248) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827885064449117683724) (lf 116561655005256) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 130307497500845) (lf 1153052356020912142) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1188989885118226438) (lf 109964249595920) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 93091568025198314593337364) (lf 900814489917128748) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 1130504670667014152) (lf 1761367) (lf 1761367)) (node (lf 7986913395) (lf 1107982276363206692) (lf 7986913395) (lf 7986913395))) (node (node (lf 14295408787) (lf 100066497658934) (lf 14295408787) (lf 14295408787)) (node (lf 2056383) (lf 8855392014166615818286) (lf 2056383) (lf 2056383)) (node (lf 1826911) (lf 114357464399952) (lf 1826911) (lf 1826911)) (node (lf 1693418338057388088) (lf 1044943977013116998) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 99517413499013) (lf 17046683715) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027664485213765386246) (lf 7896107283534492270646) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7449927751) (lf 9002839847275296391180) (lf 7449927751) (lf 7449927751)) (node (lf 3195149) (lf 1153049061109858372) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7158066364012550996100) (lf 3195235) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1433647) (lf 14362001424) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 139651667968076) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13503584176538450182190) (lf 891794095985967124) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1155085) (lf 139648916504592) (lf 1155085) (lf 1155085)) (node (lf 31339772698647) (lf 9298113870836938735660) (lf 31339772698647) (lf 31339772698647)) (node (lf 999917328870719638) (lf 1130512368053829652) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104664576181) (lf 9076861023945032040484) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5838921751) (lf 117653516083264) (lf 5838921751) (lf 5838921751)) (node (lf 16980091053) (lf 819754094670823476) (lf 16980091053) (lf 16980091053)) (node (lf 843877) (lf 6124994647185017716744) (lf 843877) (lf 843877)) (node (lf 141304224719069) (lf 1062977067220303976) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 127005338427527) (lf 131954482479200) (lf 127005338427527) (lf 127005338427527)) (node (lf 48933703852103) (lf 139650191573046) (lf 48933703852103) (lf 48933703852103)) (node (lf 1908841) (lf 8559955861018387841038) (lf 1908841) (lf 1908841)) (node (lf 3178789) (lf 1153049061915164752) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074117765) (lf 3457393) (lf 11074117765) (lf 11074117765)) (node (lf 96218744414351) (lf 6715398563727063498796) (lf 96218744414351) (lf 96218744414351)) (node (lf 16107839692) (lf 117661971955796) (lf 16107839692) (lf 16107839692)) (node (lf 62129856946257) (lf 891809493309505558) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1140973575) (lf 95661806960675) (lf 1140973575) (lf 1140973575)) (node (lf 135801968418967) (lf 100067235512366) (lf 135801968418967) (lf 135801968418967)) (node (lf 761939) (lf 1130534359494672422) (lf 761939) (lf 761939)) (node (lf 8523800663) (lf 1153029267886997542) (lf 8523800663) (lf 8523800663))) (node (node (lf 1515669) (lf 1135017070347386952) (lf 1515669) (lf 1515669)) (node (lf 1441187619047702584) (lf 918833286473154612) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925315) (lf 882780299661443080) (lf 1925315) (lf 1925315)) (node (lf 140204310388927) (lf 1153029269094957112) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 15637717129) (lf 1135001672419213328) (lf 15637717129) (lf 15637717129)) (node (lf 99135754527527676485877828) (lf 1135017065582231616) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040960235) (lf 8560036925811680657422) (lf 16040960235) (lf 16040960235)) (node (lf 3391797) (lf 9076897092324469669996) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9597689991) (lf 3383707) (lf 9597689991) (lf 9597689991)) (node (lf 1466419) (lf 9371756731943835041836) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 9298122900026426048596) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419347177) (lf 936831191771381782) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1204243) (lf 12080144436) (lf 1204243) (lf 1204243)) (node (lf 1515703) (lf 900815589428756526) (lf 1515703) (lf 1515703)) (node (lf 2056403) (lf 1130534360702631992) (lf 2056403) (lf 2056403)) (node (lf 1112522164304265398) (lf 101166881636408) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 319523) (lf 1144026463994478659) (lf 319523) (lf 319523)) (node (lf 55531042086981) (lf 8855401024664405458996) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443580645) (lf 9003056017858387312648) (lf 16443580645) (lf 16443580645)) (node (lf 3285391) (lf 9003083065844430651448) (lf 3285391) (lf 3285391))) (node (node (lf 11745468587) (lf 98962489376784) (lf 11745468587) (lf 11745468587)) (node (lf 1663051) (lf 1080980466318344256) (lf 1663051) (lf 1663051)) (node (lf 68726792233005) (lf 1153022669206519822) (lf 68726792233005) (lf 68726792233005)) (lf 3227973)))) (node (node (node (node (lf 1204357) (lf 3211609) (lf 1204357) (lf 1204357)) (node (lf 97318390243469) (lf 918844280247222288) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082829) (lf 138551887888456) (lf 114912724082829) (lf 114912724082829)) (node (lf 8855504637150434525356) (lf 7674584206371291693076) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1122437) (lf 1335312) (lf 1122437) (lf 1122437)) (node (lf 134702322573461) (lf 7822338316140471222316) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426780905495) (lf 1130531058946473992) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880275) (lf 1153022670682914852) (lf 16577880275) (lf 16577880275))) (node (node (lf 1220741) (lf 1144014371850010678) (lf 1220741) (lf 1220741)) (node (lf 1126004373065187498) (lf 8855401021365870575662) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 8523604055) (lf 138005219033176) (lf 8523604055) (lf 8523604055)) (node (lf 1007723) (lf 1044949474571255888) (lf 1007723) (lf 1007723))) (node (node (lf 10846928735012479320070) (lf 116559172075604) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 127008023060679) (lf 9371846809433940754486) (lf 127008023060679) (lf 127008023060679)) (node (lf 6912794663) (lf 936825694213242892) (lf 6912794663) (lf 6912794663)) (node (lf 3522833) (lf 8560226107782356140102) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483101701) (lf 3178857) (lf 2483101701) (lf 2483101701)) (node (lf 11142112669538808283150) (lf 17046683664) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 62127843418185) (lf 9298113888429124780108) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192058031) (lf 1153055654958497812) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9887652990688889487364) (lf 819749701120606252) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 65424633258007) (lf 9371909854331165917228) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076798001593970114710) (lf 1130494776001740822) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664330421) (lf 936845490657034278) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12282159239) (lf 139648916504640) (lf 12282159239) (lf 12282159239)) (node (lf 4362592303) (lf 918833285130879028) (lf 4362592303) (lf 4362592303)) (node (lf 843843) (lf 828759097586679816) (lf 843843) (lf 843843)) (node (lf 9445872513899808129212) (lf 1099008063262589036) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 11208532105) (lf 138551552344160) (lf 11208532105) (lf 11208532105)) (node (lf 48933166964745) (lf 8855401025763917086774) (lf 48933166964745) (lf 48933166964745)) (node (lf 13282160193960349040712) (lf 7674521152677973508110) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3326245) (lf 1153055658985029712) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221798021) (lf 3449251) (lf 13221798021) (lf 13221798021)) (node (lf 131403384938639) (lf 7895990184446622285868) (lf 131403384938639) (lf 131403384938639)) (node (lf 5704933395) (lf 139652204838996) (lf 5704933395) (lf 5704933395)) (node (lf 1657386792662138960) (lf 1098975076168925206) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 9597698182) (lf 11677491246) (lf 9597698182) (lf 9597698182)) (node (lf 9076653869361651925158) (lf 8855256906177794457646) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778315) (lf 138001058758712) (lf 778315) (lf 778315)) (node (lf 69826975260759) (lf 9076689888258703278118) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1220749) (lf 13690830915) (lf 1220749) (lf 1220749)) (node (lf 175926223028280) (lf 116560312827956) (lf 175926223028280) (lf 175926223028280)) (node (lf 8929278100447367282850) (lf 891787498916200456) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9445881521099197104318) (lf 8560226100085774745656) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 15637880969) (lf 918829986595848208) (lf 15637880969) (lf 15637880969)) (node (lf 110514274869385) (lf 112156629106752) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943787) (lf 936845489046421518) (lf 16040943787) (lf 16040943787)) (lf 3359035))) (node (node (node (lf 11208351879) (lf 3539327) (lf 11208351879) (lf 11208351879)) (node (lf 12148170899) (lf 7822239236948668891180) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400518164) (lf 9298239993616737894484) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 141303419347121) (lf 140747555405846) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12013723795) (lf 98966986031156) (lf 12013723795) (lf 12013723795)) (node (lf 499755) (lf 7896125293534955274286) (lf 499755) (lf 499755)) (node (lf 6510321749) (lf 140754334187576) (lf 6510321749) (lf 6510321749)) (node (lf 7986913369) (lf 1098979475960266808) (lf 7986913369) (lf 7986913369))) (node (node (lf 1400995) (lf 14362894422) (lf 1400995) (lf 1400995)) (node (lf 97926681115943859833552900) (lf 9298239976024551850036) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676933) (lf 1153055654153191432) (lf 15906676933) (lf 15906676933)) (node (lf 3350935) (lf 1153056756886061112) (lf 3350935) (lf 3350935))) (node (node (lf 15772016811) (lf 100059853537296) (lf 15772016811) (lf 15772016811)) (node (lf 15772262603) (lf 1080981565829988416) (lf 15772262603) (lf 15772262603)) (node (lf 132507057873069) (lf 7674737325460087685134) (lf 132507057873069) (lf 132507057873069)) (lf 3162439)))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 1204359) (lf 1204359)) (node (lf 130304812884133) (lf 1080973869248479248) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724033677) (lf 1135017065582428232) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 96766956077076) (lf 1957999) (lf 1957999))) (node (node (lf 1006739467) (lf 117653516083216) (lf 1006739467) (lf 1006739467)) (node (lf 134702322458773) (lf 9371864818334892130348) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116164807) (lf 1130512367516958732) (lf 135804116164807) (lf 135804116164807)) (node (lf 2007157) (lf 936838888352776228) (lf 2007157) (lf 2007157))) (node (node (lf 14295670933) (lf 112161125400640) (lf 14295670933) (lf 14295670933)) (node (lf 8389140541) (lf 1144009971320225838) (lf 8389140541) (lf 8389140541)) (node (lf 17047478486) (lf 1130538761970434152) (lf 17047478486) (lf 17047478486)) (node (lf 2056427) (lf 1107999869354557520) (lf 2056427) (lf 2056427))) (node (node (lf 12282355879) (lf 1135023667417153620) (lf 12282355879) (lf 12282355879)) (node (lf 1035937878814244998) (lf 8855355989767643299894) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638257831) (lf 140746884317196) (lf 15638257831) (lf 15638257831)) (node (lf 3293461) (lf 1044949469739286608) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483200005) (lf 3359083) (lf 2483200005) (lf 2483200005)) (node (lf 97318524510375) (lf 1135023662652096528) (lf 97318524510375) (lf 97318524510375)) (node (lf 62127843418129) (lf 9298122895628379537484) (lf 62127843418129) (lf 62127843418129)) (node (lf 1144046262788374758) (lf 7674593214670058078230) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 13758472331) (lf 954857689941966892) (lf 13758472331) (lf 13758472331)) (node (lf 93696104730989123407855654) (lf 9298239971626505338924) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287348809) (lf 137998776336406) (lf 53332287348809) (lf 53332287348809)) (node (lf 1135041812513849524) (lf 1107982276497424422) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 118209782145159) (lf 954873083104755784) (lf 118209782145159) (lf 118209782145159)) (node (lf 8523341879) (lf 98962489475124) (lf 8523341879) (lf 8523341879)) (node (lf 1990885) (lf 1098975075229401096) (lf 1990885) (lf 1990885)) (node (lf 14093884496544365527102) (lf 1108016362028974190) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 15637815463) (lf 1144052854756982908) (lf 15637815463) (lf 15637815463)) (node (lf 44535120437257) (lf 1144014369366736950) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789388489) (lf 738668410120208398) (lf 132506789388489) (lf 132506789388489)) (node (lf 3309863) (lf 140753326932056) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1543577607) (lf 3375485) (lf 1543577607) (lf 1543577607)) (node (lf 8781505959783715651726) (lf 9371729710346070769708) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16309215443) (lf 139652339056726) (lf 16309215443) (lf 16309215443)) (node (lf 132507192107217) (lf 828744800714293270) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 9346855575561) (lf 1080959579020197934) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653868811560468630) (lf 11677466670) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827037) (lf 138004279984232) (lf 1827037) (lf 1827037)) (node (lf 140204310421687) (lf 9076734924254977064998) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1810573) (lf 963882476215304259) (lf 1810573) (lf 1810573)) (node (lf 614467) (lf 138550545711156) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 8560226073697495678984) (lf 7047258149) (lf 7047258149)) (node (lf 17249059068) (lf 1153035866164822072) (lf 17249059068) (lf 17249059068))) (node (node (lf 1044936279761125512) (lf 1080959575597105168) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 128106595131529) (lf 14227767360) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129722712141) (lf 1098975075632054286) (lf 62129722712141) (lf 62129722712141)) (lf 3408193))) (node (node (node (lf 13356032135) (lf 98966985670672) (lf 13356032135) (lf 13356032135)) (node (lf 8929043885775664726162) (lf 9371765739143089799212) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121510330671253) (lf 1135024762163822678) (lf 121510330671253) (lf 121510330671253)) (node (lf 132506789224625) (lf 1153055655092715542) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 46732801122309) (lf 100066497396790) (lf 46732801122309) (lf 46732801122309)) (node (lf 417835) (lf 9371864819434403758126) (lf 417835) (lf 417835)) (node (lf 8389369941) (lf 1130531062973005892) (lf 8389369941) (lf 8389369941)) (node (lf 7986683961) (lf 936856486444400708) (lf 7986683961) (lf 7986683961))) (node (node (lf 55528894341157) (lf 16107044899) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377215173) (lf 918834384642506806) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369543845) (lf 6789149493632830849036) (lf 15369543845) (lf 15369543845)) (node (lf 3547567) (lf 1153030369411907652) (lf 3547567) (lf 3547567))) (node (node (lf 24741897609229) (lf 954863182198259728) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 138546787385408) (lf 1679437) (lf 1679437)) (node (lf 139104396091621) (lf 8560226076996030562318) (lf 139104396091621) (lf 139104396091621)) (lf 3457353))))) (node (node (node (node (node (lf 155653) (lf 3539277) (lf 155653) (lf 155653)) (node (lf 11068532857727317475340) (lf 112155286831120) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 59928820162573) (lf 112163608428616) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057627309) (lf 1153049057485979662) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9740205138888510980100) (lf 10939269136) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 64324987297813) (lf 1144008871808335916) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098995421161226388) (lf 9372081028500401651824) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9445818464106941382832) (lf 936845490522816548) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1243039680132456452) (lf 954863187500105782) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 2056381) (lf 138550143057966) (lf 2056381) (lf 2056381)) (node (lf 16980353229) (lf 1130534361642156102) (lf 16980353229) (lf 16980353229)) (node (lf 1693418338862825560) (lf 140750643134532) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 15369347237) (lf 16912449603) (lf 15369347237) (lf 15369347237)) (node (lf 8412634141899923931268) (lf 1135007169977516086) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274567) (lf 140749300662284) (lf 7047274567) (lf 7047274567)) (node (lf 3260681) (lf 1062957271447437380) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597579) (lf 3490145) (lf 1597579) (lf 1597579)) (node (lf 8707709976289488486540) (lf 1135019264605519888) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8117504253868195217548) (lf 13690994764) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13503521126143666995246) (lf 9002839851673342902292) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 11476787339) (lf 138546786885648) (lf 11476787339) (lf 11476787339)) (node (lf 9002857884217955877012) (lf 7896161321232462676012) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804653068439) (lf 1130531059349127182) (lf 135804653068439) (lf 135804653068439)) (node (lf 68727329300533) (lf 9076734923155465437220) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 3691175955) (lf 1597504) (lf 3691175955) (lf 3691175955)) (node (lf 1548469) (lf 7379517383576880857140) (lf 1548469) (lf 1548469)) (node (lf 1585320401457348688) (lf 792710509358055432) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14020088513050138345532) (lf 134152230699096) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 15503515783) (lf 1144031961552699459) (lf 15503515783) (lf 15503515783)) (node (lf 48933166964805) (lf 12214599734) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781927) (lf 1153055654421626892) (lf 16577781927) (lf 16577781927)) (node (lf 3440927) (lf 140751447720016) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11074084997) (lf 3342703) (lf 11074084997) (lf 11074084997)) (node (lf 131403519221927) (lf 1135039055815114768) (lf 131403519221927) (lf 131403519221927)) (node (lf 12396716473473078755400) (lf 9298239989218691383372) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1144045712696983726) (lf 1153012774138593302) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 918828891447050372) (lf 1144008874291871788) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135802102669479) (lf 810743596881182766) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288969) (lf 1130512369261789222) (lf 6510288969) (lf 6510288969)) (node (lf 8523800691) (lf 9002839861568947552294) (lf 8523800691) (lf 8523800691))) (node (node (lf 1515671) (lf 1080973874818842696) (lf 1515671) (lf 1515671)) (node (lf 17114325175) (lf 112162266251316) (lf 17114325175) (lf 17114325175)) (node (lf 1892547) (lf 1153022668803866632) (lf 1892547) (lf 1892547)) (node (lf 141304358887647) (lf 7674728341350577111096) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 15637815461) (lf 954857684640038928) (lf 15637815461) (lf 15637815461)) (node (lf 48933703852041) (lf 954873077803057216) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449976939) (lf 7305658328797149446158) (lf 7449976939) (lf 7449976939)) (node (lf 3359023) (lf 1153055660595642472) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2617434119) (lf 3506557) (lf 2617434119) (lf 2617434119)) (node (lf 16174686383) (lf 810742497369554988) (lf 16174686383) (lf 16174686383)) (node (lf 64327403610181) (lf 139654083887216) (lf 64327403610181) (lf 64327403610181)) (node (lf 141303419363537) (lf 1153029266813255702) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1225023080250851340) (lf 900818892459933748) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 4362543157) (lf 1135002771931004974) (lf 4362543157) (lf 4362543157)) (node (lf 1827019) (lf 138001058037816) (lf 1827019) (lf 1827019)) (node (lf 1144050111280365782) (lf 882806693846089784) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1288081174635397134) (lf 1080976071694614604) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 1728707) (lf 9298113875234985246772) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 1044909887320686600) (lf 7852564517) (lf 7852564517)) (node (lf 3195139) (lf 9003056044246666379320) (lf 3195139) (lf 3195139))) (node (node (lf 3020251147) (lf 918833285130780688) (lf 3020251147) (lf 3020251147)) (node (lf 1044945627757707400) (lf 17046683712) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68727060930605) (lf 828740402667782158) (lf 68727060930605) (lf 68727060930605)) (lf 3547567)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359063) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304007577771) (lf 131948912050192) (lf 130304007577771) (lf 130304007577771)) (node (lf 100344827939109294114947084) (lf 117661166649416) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127393965) (lf 1153055654555844622) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1188989885118226436) (lf 112161125400592) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 134702591025331) (lf 9298059827641410191404) (lf 134702591025331) (lf 134702591025331)) (node (lf 65426915254343) (lf 1130511267736879112) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577896691) (lf 140749300858916) (lf 16577896691) (lf 16577896691))) (node (node (lf 12147925139) (lf 100062001127478) (lf 12147925139) (lf 12147925139)) (node (lf 1466539) (lf 9298113871936450363438) (lf 1466539) (lf 1466539)) (node (lf 6510338135) (lf 1130531063778312272) (lf 6510338135) (lf 6510338135)) (node (lf 1693417238545760312) (lf 1098987172541661254) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 125906229502117) (lf 17047249022) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736542807803314182) (lf 900819987475267638) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449927719) (lf 1153022669072302092) (lf 7449927719) (lf 7449927719)) (node (lf 3244301) (lf 9076861041537218084932) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1089541) (lf 3228003) (lf 1089541) (lf 1089541)) (node (lf 25841409253391) (lf 786448) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854109071898083468) (lf 7896161338824648720460) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203907735787) (lf 1153030366190682132) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 24740152582155) (lf 139646432993296) (lf 24740152582155) (lf 24740152582155)) (node (lf 65424767508519) (lf 9371900847131911159852) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108007568553951382) (lf 137998642118676) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 134706483601589) (lf 1153055656032239652) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10256777044238822162438) (lf 10939531328) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 2072765) (lf 9297978767246163886132) (lf 2072765) (lf 2072765)) (node (lf 827459) (lf 7305586267904576503816) (lf 827459) (lf 827459)) (node (lf 9445872513900345131228) (lf 1099005864239333480) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8486322024707295297670) (lf 138546787385379) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874311) (lf 954863183003811894) (lf 57729796874311) (lf 57729796874311)) (node (lf 7584161895) (lf 6124994650483552600078) (lf 7584161895) (lf 7584161895)) (node (lf 3195173) (lf 9076861048134287851600) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221601413) (lf 3482023) (lf 13221601413) (lf 13221601413)) (node (lf 131403384971431) (lf 783720897457799212) (lf 131403384971431) (lf 131403384971431)) (node (lf 16107839688) (lf 14227865684) (lf 16107839688) (lf 16107839688)) (node (lf 62129856913489) (lf 936845489583292438) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3154255887) (lf 95668450885678) (lf 3154255887) (lf 3154255887)) (node (lf 135802505322663) (lf 7822239238048180518958) (lf 135802505322663) (lf 135802505322663)) (node (lf 761931) (lf 1130537658029604902) (lf 761931) (lf 761931)) (node (lf 8523800631) (lf 7674737338654227218470) (lf 8523800631) (lf 8523800631))) (node (node (lf 12416360585) (lf 1144024264971190339) (lf 12416360585) (lf 12416360585)) (node (lf 1441187619047702584) (lf 8855355988668131672116) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925283) (lf 8560172030501967134728) (lf 1925283) (lf 1925283)) (node (lf 9445881521099734106334) (lf 891813887195267128) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12416589961) (lf 1144008871808172048) (lf 12416589961) (lf 12416589961)) (node (lf 99135754527527676485861384) (lf 1144024264971190336) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906726091) (lf 9076545759876487626766) (lf 15906726091) (lf 15906726091)) (node (lf 3424565) (lf 1153056760375722092) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208302727) (lf 3408255) (lf 11208302727) (lf 11208302727)) (node (lf 3691421747) (lf 819749694476828716) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400632900) (lf 9371909876321398472788) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507057856721) (lf 1153035863883120662) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1543675923) (lf 13087703092) (lf 1543675923) (lf 1543675923)) (node (lf 1515701) (lf 9298059828740921819182) (lf 1515701) (lf 1515701)) (node (lf 2056395) (lf 1130537659237564472) (lf 2056395) (lf 2056395)) (node (lf 1144050110474928310) (lf 1044936280431722552) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 352291) (lf 14227767363) (lf 352291) (lf 352291)) (node (lf 46734412128261) (lf 1080962874132398132) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638241477) (lf 1153049057083326472) (lf 15638241477) (lf 15638241477)) (node (lf 3293443) (lf 1153052358839484472) (lf 3293443) (lf 3293443))) (node (node (lf 11611234443) (lf 1080962874132037648) (lf 11611234443) (lf 11611234443)) (node (lf 7181279307) (lf 1135023662652096576) (lf 7181279307) (lf 7181279307)) (node (lf 110016382146554406048989228) (lf 7674728318260832927758) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3260741)))) (node (node (node (node (lf 1335429) (lf 3277145) (lf 1335429) (lf 1335429)) (node (lf 130304007577765) (lf 13422362640) (lf 130304007577765) (lf 130304007577765)) (node (lf 112713566560397) (lf 139651399532616) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298240007368015970476) (lf 7674593213570546450452) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 13490004101) (lf 548880) (lf 13490004101) (lf 13490004101)) (node (lf 134702591025317) (lf 7896125292435443646508) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151174) (lf 1130538755527983112) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577880243) (lf 7674728330355460833316) (lf 16577880243) (lf 16577880243))) (node (node (lf 1482901) (lf 1144014369366499382) (lf 1482901) (lf 1482901)) (node (lf 1548349) (lf 9371909855430677545006) (lf 1548349) (lf 1548349)) (node (lf 778327) (lf 17181925464) (lf 778327) (lf 778327)) (node (lf 2072827) (lf 1062963873080770640) (lf 2072827) (lf 2072827))) (node (node (lf 10847144912193109418018) (lf 116561319559252) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 118210990497927) (lf 112162400469046) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040927463) (lf 1153035863212032012) (lf 16040927463) (lf 16040927463)) (node (lf 3178773) (lf 1044943972181147718) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630585349) (lf 3211625) (lf 4630585349) (lf 4630585349)) (node (lf 11142328850567594852390) (lf 963886874261880848) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 44535388905489) (lf 9371900864724097204300) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203907735727) (lf 7674584207470803320854) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 9887797121270329483274) (lf 94568939257900) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 34638307581975) (lf 1080958476085887020) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348821) (lf 138000521674774) (lf 53332287348821) (lf 53332287348821)) (node (lf 134705544077493) (lf 96768164036646) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14429642887) (lf 918844288233209928) (lf 14429642887) (lf 14429642887)) (node (lf 532543) (lf 12080119860) (lf 532543) (lf 532543)) (node (lf 106994141370981130044981282) (lf 936845488643768328) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9335178535360133824700) (lf 1108015262517346412) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15637733541) (lf 139648916504672) (lf 15637733541) (lf 15637733541)) (node (lf 57729259986953) (lf 9371909859828724056118) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789404873) (lf 675618015336906766) (lf 132506789404873) (lf 132506789404873)) (node (lf 3162407) (lf 1099005860212703320) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7231862348606289805445) (lf 3539321) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7010555477762724118670) (lf 783720899605282860) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14430150867) (lf 14362083414) (lf 14430150867) (lf 14430150867)) (node (lf 1657386792527921232) (lf 1107982275423682582) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 95667109314694) (lf 13087653934) (lf 95667109314694) (lf 95667109314694)) (node (lf 9076653869361651925142) (lf 9371765740242601426990) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1007711) (lf 138001864065092) (lf 1007711) (lf 1007711)) (node (lf 69826975162455) (lf 1153030367398641702) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1548437) (lf 13691805772) (lf 1548437) (lf 1548437)) (node (lf 175926223011896) (lf 117659824472116) (lf 175926223011896) (lf 175926223011896)) (node (lf 1876069) (lf 8560181037701221892104) (lf 1876069) (lf 1876069)) (node (lf 9408965512754617893054) (lf 8707800052675719594040) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 828759099600830600) (lf 11677319184) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 128107132035271) (lf 1080976068271767616) (lf 128107132035271) (lf 128107132035271)) (node (lf 15772246187) (lf 96766553423886) (lf 15772246187) (lf 15772246187)) (lf 3391803))) (node (node (node (lf 13355835527) (lf 131952334995523) (lf 13355835527) (lf 13355835527)) (node (lf 16308936883) (lf 7896026213243641315372) (lf 16308936883) (lf 16308936883)) (node (lf 134704470319301) (lf 9372026969911710318676) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507057660081) (lf 9076843001849941131286) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 945853788350218387) (lf 98962489499700) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1007677) (lf 918829987938271278) (lf 1007677) (lf 1007677)) (node (lf 6510321741) (lf 1130512371275055172) (lf 6510321741) (lf 6510321741)) (node (lf 7986913337) (lf 1107986675215024184) (lf 7986913337) (lf 7986913337))) (node (node (lf 1466531) (lf 1335392) (lf 1466531) (lf 1466531)) (node (lf 117111747322053) (lf 9372026952319524274228) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676901) (lf 792711609138135052) (lf 15906676901) (lf 15906676901)) (node (lf 3449251) (lf 7674737355146901635140) (lf 3449251) (lf 3449251))) (node (node (lf 15771984011) (lf 900819985864507408) (lf 15771984011) (lf 15771984011)) (node (lf 13758980235) (lf 1135024762163740736) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639757) (lf 891790797451083790) (lf 139104127639757) (lf 139104127639757)) (lf 3260743)))) (node (node (node (node (lf 1335431) (lf 3375457) (lf 1335431) (lf 1335431)) (node (lf 130303739076749) (lf 13690830864) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323533) (lf 1144024264971386952) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856929839) (lf 1044931880506163220) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 5033287691) (lf 117660831105040) (lf 5033287691) (lf 5033287691)) (node (lf 6936804533563976614036) (lf 116559775957036) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 118211661586583) (lf 1130531059214909452) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329415221) (lf 8560226089090658467876) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12147925125) (lf 112155286855744) (lf 12147925125) (lf 12147925125)) (node (lf 4094074925) (lf 9298239972726016966702) (lf 4094074925) (lf 4094074925)) (node (lf 53332555800657) (lf 1130538762373087342) (lf 53332555800657) (lf 53332555800657)) (node (lf 2072701) (lf 140751448440912) (lf 2072701) (lf 2072701))) (node (node (lf 11745419399) (lf 1144030864524427348) (lf 11745419399) (lf 11745419399)) (node (lf 8486466154191170060422) (lf 9298077847537477845046) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577847527) (lf 9003056020057410568204) (lf 16577847527) (lf 16577847527)) (node (lf 3162391) (lf 1062963868517204048) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630683653) (lf 3244397) (lf 4630683653) (lf 4630683653)) (node (lf 97318524510351) (lf 1144030862041055248) (lf 97318524510351) (lf 97318524510351)) (node (lf 62128917192777) (lf 9371909871923351961676) (lf 62128917192777) (lf 62128917192777)) (node (lf 9372026984762366017710) (lf 747680007421476886) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 112711552835723) (lf 963864884029186092) (lf 112711552835723) (lf 112711552835723)) (node (lf 93696104730989123407855638) (lf 9372026947921477763116) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288983) (lf 1130538756467507222) (lf 6510288983) (lf 6510288983)) (node (lf 1103514964915290292) (lf 140749300875302) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 963870385950048390) (lf 954873085252239432) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516143) (lf 1080962874132135988) (lf 516143) (lf 516143)) (node (lf 1876163) (lf 140749300629512) (lf 1876163) (lf 1876163)) (node (lf 115457101795695841518534718) (lf 140753461706862) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15637880999) (lf 819749693805658128) (lf 15637880999) (lf 15637880999)) (node (lf 57730333745221) (lf 9298239977124063477814) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175145189) (lf 8560027918612425900046) (lf 16175145189) (lf 16175145189)) (node (lf 3326247) (lf 140753461166168) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617319431) (lf 3391869) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959783715618958) (lf 810742495222071340) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134419) (lf 16107044960) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107185) (lf 8560117995003019984918) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 44531361898509) (lf 1135002774548742190) (lf 44531361898509) (lf 44531361898509)) (node (lf 1515577) (lf 954858784151830574) (lf 1515577) (lf 1515577)) (node (lf 1810643) (lf 138005085290612) (lf 1810643) (lf 1810643)) (node (lf 135805995245751) (lf 1153035864956862502) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 120958896734348) (lf 112161125564492) (lf 120958896734348) (lf 120958896734348)) (node (lf 680003) (lf 139650057355316) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 8707800026287440527368) (lf 7852630117) (lf 7852630117)) (node (lf 141304291885296) (lf 1044936275599753272) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 1044936280432230536) (lf 1135002771930857488) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 128107132035209) (lf 14362001472) (lf 128107132035209) (lf 128107132035209)) (node (lf 68726792478765) (lf 140749300678670) (lf 68726792478765) (lf 68726792478765)) (lf 3440961))) (node (node (node (lf 7305658333200028598407) (lf 98960543219728) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1482805) (lf 11543248940) (lf 1482805) (lf 1482805)) (node (lf 134704470204565) (lf 9372026971011221946454) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419117745) (lf 6789149506826970382372) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1243022085866012676) (lf 900819991971561526) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 11585104751533025017898) (lf 116559910174766) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 8389369933) (lf 1130538759554515012) (lf 8389369933) (lf 8389369933)) (node (lf 7852597337) (lf 107763951403076) (lf 7852597337) (lf 7852597337))) (node (node (lf 10773132750418740527108) (lf 16107462768) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 117111478853765) (lf 12214337590) (lf 117111478853765) (lf 117111478853765)) (node (lf 9003074085041038983332) (lf 828759097855115276) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3383707) (lf 936856480538820676) (lf 3383707) (lf 3383707))) (node (node (lf 59926403964965) (lf 100062001020944) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551710789) (lf 139646433230912) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057823949) (lf 1153035863346249742) (lf 132507057823949) (lf 132507057823949)) (lf 3293515))))) (node (node (node (node (node (lf 155655) (lf 3244369) (lf 155655) (lf 155655)) (node (lf 11068532865973856059404) (lf 524304) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 59928551661581) (lf 7822338331533634011208) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590605) (lf 9076861011850404134926) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9740205138888510980100) (lf 4496818192) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 93089501971846011145191444) (lf 109962706092076) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9003002017000365523092) (lf 1130494775062216712) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445818463007429755056) (lf 96768029818916) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1220755) (lf 963870381587324982) (lf 1220755) (lf 1220755)) (node (lf 1564851) (lf 139649654702126) (lf 1564851) (lf 1564851)) (node (lf 1810637) (lf 1130538759688732742) (lf 1810637) (lf 1810637)) (node (lf 1693418338862825528) (lf 936857585956028486) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 12148056197) (lf 16913031292) (lf 12148056197) (lf 12148056197)) (node (lf 8412670170696942895236) (lf 1144014369366474806) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274535) (lf 7674674273965792755724) (lf 7047274535) (lf 7047274535)) (node (lf 3293449) (lf 1071964470836396100) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (node (lf 8707709974640019669132) (lf 1144026463994478608) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707800064226900869260) (lf 131955086458956) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13503584177088541573166) (lf 1153022669609173012) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 13624270987) (lf 138549404860432) (lf 13624270987) (lf 13624270987)) (node (lf 9002857885867424645268) (lf 954857685445673004) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116066455) (lf 1130494775867523092) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329169461) (lf 1153035864822644772) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5838659603) (lf 116559171977280) (lf 5838659603) (lf 5838659603)) (node (lf 16980091061) (lf 7527091336166825705524) (lf 16980091061) (lf 16980091061)) (node (lf 1585320401457315920) (lf 792711608869699592) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 114852565098911132447113276) (lf 135251742343256) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 100617059360903) (lf 131952334995552) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259987013) (lf 131953610063926) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 7674512145478718750734) (lf 15503777959) (lf 15503777959)) (node (lf 3473695) (lf 9003056057440805912656) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221568645) (lf 3375473) (lf 13221568645) (lf 13221568645)) (node (lf 105015240155279) (lf 1144046255204073488) (lf 105015240155279) (lf 105015240155279)) (node (lf 132505178579145) (lf 9372026965513663807564) (lf 132505178579145) (lf 132505178579145)) (node (lf 1974385) (lf 828759098526203926) (lf 1974385) (lf 1974385))) (node (node (lf 1171471) (lf 810743601377476654) (lf 1171471) (lf 1171471)) (node (lf 135802102669463) (lf 819750793988456494) (lf 135802102669463) (lf 135802102669463)) (node (lf 12691792317210438565960) (lf 137999850078246) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 7986896983) (lf 7674728331454972461094) (lf 7986896983) (lf 7986896983))) (node (node (lf 12416376969) (lf 1135017068199903304) (lf 12416376969) (lf 12416376969)) (node (lf 17114325167) (lf 7822338320538517733428) (lf 17114325167) (lf 17114325167)) (node (lf 1892515) (lf 7305793433487435923464) (lf 1892515) (lf 1892515)) (node (lf 141304358887615) (lf 882806687940509752) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12416491657) (lf 94564442800144) (lf 12416491657) (lf 12416491657)) (node (lf 57729796874249) (lf 109957605818432) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449960523) (lf 7674593210272011567118) (lf 7449960523) (lf 7449960523)) (node (lf 3457327) (lf 1153056760107286632) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4764917767) (lf 3539325) (lf 4764917767) (lf 4764917767)) (node (lf 16174686381) (lf 8855247897879028072492) (lf 16174686381) (lf 16174686381)) (node (lf 48933972254741) (lf 139654889193596) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303419363505) (lf 891795195497594902) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1225023080250851336) (lf 918833290969448500) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 12416639157) (lf 1144009971319963694) (lf 12416639157) (lf 12416639157)) (node (lf 2056415) (lf 1130531062167699512) (lf 2056415) (lf 2056415)) (node (lf 1144050111280365750) (lf 891813893100847160) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1335331) (lf 1080976068271767619) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 9371900851529957670964) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 1098953083654438920) (lf 6778560549) (lf 6778560549)) (node (lf 3219847) (lf 1153049060304551992) (lf 3219847) (lf 3219847))) (node (node (lf 7181017131) (lf 12080021520) (lf 7181017131) (lf 7181017131)) (node (lf 1044949476249747592) (lf 963886874261880896) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 62129722466349) (lf 8560117990604973473806) (lf 62129722466349) (lf 62129722466349)) (lf 3178821)))) (node (node (node (node (lf 1106053) (lf 3424599) (lf 1106053) (lf 1106053)) (node (lf 95119232770189) (lf 138546787123216) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114897932) (lf 13422559304) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9298240007368016167116) (lf 1153056754067488782) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1122439) (lf 112155286855696) (lf 1122439) (lf 1122439)) (node (lf 99517816152213) (lf 9371846803936382615596) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106488855) (lf 1130512367248523272) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443662547) (lf 7674674287159932289060) (lf 16443662547) (lf 16443662547))) (node (node (lf 14295408787) (lf 1080963977066709046) (lf 14295408787) (lf 14295408787)) (node (lf 2056371) (lf 9371900848231422787630) (lf 2056371) (lf 2056371)) (node (lf 8523620447) (lf 138004279394392) (lf 8523620447) (lf 8523620447)) (node (lf 1024123) (lf 140750777352262) (lf 1024123) (lf 1024123))) (node (node (lf 8412526040113556504708) (lf 963886874261880899) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821732469624815622) (lf 8855337975369133785142) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798663) (lf 882782498684698636) (lf 7986798663) (lf 7986798663)) (node (lf 3457297) (lf 1153055658179723332) (lf 3457297) (lf 3457297)))) (node (node (node (lf 872488965) (lf 3309923) (lf 872488965) (lf 872488965)) (node (lf 61027123585063) (lf 16107044880) (lf 61027123585063) (lf 61027123585063)) (node (lf 1712209) (lf 954875277631717452) (lf 1712209) (lf 1712209)) (node (lf 132507192090799) (lf 1153035863748902932) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 42332338626571) (lf 783720904101576748) (lf 42332338626571) (lf 42332338626571)) (node (lf 65424767508503) (lf 963864884700430380) (lf 65424767508503) (lf 65424767508503)) (node (lf 1108003719927611542) (lf 1130531059751780372) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139104664461525) (lf 828759099599945766) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12282159251) (lf 131952334995520) (lf 12282159251) (lf 12282159251)) (node (lf 1564735) (lf 9371765743541136310324) (lf 1564735) (lf 1564735)) (node (lf 827427) (lf 7674584199774221926408) (lf 827427) (lf 827427)) (node (lf 9445872513900345131196) (lf 1108013063494090856) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 11879637157) (lf 138549404860512) (lf 11879637157) (lf 11879637157)) (node (lf 44535120453641) (lf 9298113876334496874550) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584161893) (lf 792716007318929422) (lf 7584161893) (lf 7584161893)) (node (lf 3260709) (lf 1153051260938453072) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11074183301) (lf 3252619) (lf 11074183301) (lf 11074183301)) (node (lf 131403384971407) (lf 95669054717996) (lf 131403384971407) (lf 131403384971407)) (node (lf 131955422757064) (lf 131955623329876) (lf 131955422757064) (lf 131955422757064)) (node (lf 1657386792662171752) (lf 96767090294806) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 3154239499) (lf 918829992434565166) (lf 3154239499) (lf 3154239499)) (node (lf 135801968320663) (lf 7896026214343152943150) (lf 135801968320663) (lf 135801968320663)) (node (lf 1007709) (lf 1130538757541249062) (lf 1007709) (lf 1007709)) (node (lf 7986798679) (lf 891803991590617126) (lf 7986798679) (lf 7986798679))) (node (node (lf 1515657) (lf 1144024269602144328) (lf 1515657) (lf 1515657)) (node (lf 1441187619047702584) (lf 9298077846437966217268) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990851) (lf 1153029265873731592) (lf 1990851) (lf 1990851)) (node (lf 9445881521099734106302) (lf 1153030368606601272) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 15637881009) (lf 819750793317302288) (lf 15637881009) (lf 15637881009)) (node (lf 114912455614661) (lf 13690830912) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726059) (lf 828759097989333006) (lf 15906726059) (lf 15906726059)) (node (lf 3359031) (lf 1153055660998295662) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355786375) (lf 3441023) (lf 13355786375) (lf 13355786375)) (node (lf 7717953587) (lf 7527091331768779194412) (lf 7717953587) (lf 7717953587)) (node (lf 102762089264516544363790356) (lf 1080980466318442580) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507057856689) (lf 1044917583902081046) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10134659219) (lf 954862087988478004) (lf 10134659219) (lf 10134659219)) (node (lf 516157) (lf 112161863598126) (lf 516157) (lf 516157)) (node (lf 1126021967398977738) (lf 1130538758749208632) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 9372058511608756486326) (lf 1062950678941237304) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1351843) (lf 14228676692) (lf 1351843) (lf 1351843)) (node (lf 97926681079912863791333380) (lf 1135006070466150452) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241445) (lf 9076861008551869251592) (lf 15638241445) (lf 15638241445)) (node (lf 3318163) (lf 9076897063737167347768) (lf 3318163) (lf 3318163))) (node (node (lf 15772000427) (lf 1135006070465789968) (lf 15772000427) (lf 15772000427)) (node (lf 5167996939) (lf 1144030862041055296) (lf 5167996939) (lf 5167996939)) (node (lf 139104396091627) (lf 882783598196326414) (lf 139104396091627) (lf 139104396091627)) (lf 3293509)))) (node (node (node (node (lf 1597573) (lf 3359067) (lf 1597573) (lf 1597573)) (node (lf 103915728511117) (lf 954873077803057168) (lf 103915728511117) (lf 103915728511117)) (node (lf 130305886871693) (lf 954873078608461896) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298226494919463764140) (lf 828759098391986196) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1646729) (lf 1597456) (lf 1646729) (lf 1646729)) (node (lf 134702591025301) (lf 918828888426643500) (lf 134702591025301) (lf 134702591025301)) (node (lf 103366625961301253300994070) (lf 1130494775330652172) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16309182643) (lf 7674737337554715590692) (lf 16309182643) (lf 16309182643))) (node (node (lf 1745045) (lf 1144021519950659638) (lf 1745045) (lf 1745045)) (node (lf 4362575925) (lf 1080959575597514798) (lf 4362575925) (lf 4362575925)) (node (lf 1040479) (lf 1130534363923857512) (lf 1040479) (lf 1040479)) (node (lf 2089211) (lf 1071971072335528016) (lf 2089211) (lf 2089211))) (node (node (lf 10847144907794593103878) (lf 1080980466318344227) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127008023044231) (lf 7822338321638029361206) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577798375) (lf 1062926485121859596) (lf 16577798375) (lf 16577798375)) (node (lf 3195157) (lf 140750776631366) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483134469) (lf 3309929) (lf 2483134469) (lf 2483134469)) (node (lf 11142328850567594852366) (lf 116554675683344) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 62128917192781) (lf 963882476886474828) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773485231) (lf 792724803948953622) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9887797121270329483268) (lf 900814494413422636) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 65424633159703) (lf 1135001672419639340) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106603593) (lf 1130504671606538262) (lf 48934106603593) (lf 48934106603593)) (node (lf 1135041812513980628) (lf 1044931881714122790) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14429905047) (lf 13422362691) (lf 14429905047) (lf 14429905047)) (node (lf 8523358271) (lf 954862082686713908) (lf 8523358271) (lf 8523358271)) (node (lf 1892581) (lf 96766150770696) (lf 1892581) (lf 1892581)) (node (lf 2089087) (lf 140753327489132) (lf 2089087) (lf 2089087))) (node (node (lf 12416589991) (lf 1135039058432458864) (lf 12416589991) (lf 12416589991)) (node (lf 48933703852101) (lf 1080963973644025910) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175145191) (lf 8559964868217642598414) (lf 16175145191) (lf 16175145191)) (node (lf 3211559) (lf 140753058463832) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1105927) (lf 3187075) (lf 1105927) (lf 1105927)) (node (lf 8781505959783715651750) (lf 8855220876281263800364) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16309199059) (lf 131955757547606) (lf 16309199059) (lf 16309199059)) (node (lf 132507192107241) (lf 140749300744214) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11678113930) (lf 963865988708352046) (lf 11678113930) (lf 11678113930)) (node (lf 9076626847213796245654) (lf 900815587818078254) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 680011) (lf 138001998282822) (lf 680011) (lf 680011)) (node (lf 69826975031351) (lf 936839987864404006) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1810581) (lf 954875282128011340) (lf 1810581) (lf 1810581)) (node (lf 565315) (lf 12080382004) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 1153030365385375752) (lf 7315726437) (lf 7315726437)) (node (lf 141304359002353) (lf 9002947957855609290808) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1044936280432230564) (lf 954858784151683088) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 128106595147913) (lf 1135019264605519936) (lf 128106595147913) (lf 128106595147913)) (node (lf 9224444023324234301610) (lf 1062946278613024782) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3350935))) (node (node (node (lf 11208417415) (lf 94568939094032) (lf 11208417415) (lf 11208417415)) (node (lf 12282388627) (lf 819749696624312364) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 9372081013107238862932) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303419314385) (lf 1153049058022850582) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1220629) (lf 1135006073083625524) (lf 1220629) (lf 1220629)) (node (lf 516139) (lf 8855355985369596788782) (lf 516139) (lf 516139)) (node (lf 8389402717) (lf 107760394633284) (lf 8389402717) (lf 8389402717)) (node (lf 7986815065) (lf 140749837828152) (lf 7986815065) (lf 7986815065))) (node (node (lf 1351717) (lf 786499) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 9372080995515052818484) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547845) (lf 9002677717688710758412) (lf 16443547845) (lf 16443547845)) (node (lf 3482023) (lf 891820484265033796) (lf 3482023) (lf 3482023))) (node (node (lf 8633859947400709554314) (lf 918834384642424848) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15772246155) (lf 1144031961552699456) (lf 15772246155) (lf 15772246155)) (node (lf 139104127639725) (lf 8560181040999756775438) (lf 139104127639725) (lf 139104127639725)) (lf 3293511)))) (node (node (node (node (lf 1597575) (lf 3408225) (lf 1597575) (lf 1597575)) (node (lf 6936768500368374268044) (lf 954875276826345488) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121509793800333) (lf 9372081006510169096264) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826572574823) (lf 1098975076034707476) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 9597722763) (lf 10939531280) (lf 9597722763) (lf 9597722763)) (node (lf 9002857885867424759972) (lf 117659287601196) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116164759) (lf 1130538755796418572) (lf 135804116164759) (lf 135804116164759)) (node (lf 8389566549) (lf 8707800041680603316260) (lf 8389566549) (lf 8389566549))) (node (node (lf 14295408773) (lf 524323) (lf 14295408773) (lf 14295408773)) (node (lf 8389107765) (lf 9372026949020989390894) (lf 8389107765) (lf 8389107765)) (node (lf 12986944728738600517712) (lf 140754334629998) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14020088513050675347548) (lf 127555160834136) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 15503581351) (lf 117660831187030) (lf 15503581351) (lf 15503581351)) (node (lf 1035945575395639430) (lf 9371864823832450269238) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911047) (lf 9076861010750892507148) (lf 16040911047) (lf 16040911047)) (node (lf 3277079) (lf 1071971067906162768) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630814725) (lf 3211631) (lf 4630814725) (lf 4630814725)) (node (lf 131403519221931) (lf 131948912312336) (lf 131403519221931) (lf 131403519221931)) (node (lf 53331750363153) (lf 1080976068271931468) (lf 53331750363153) (lf 53331750363153)) (node (lf 1080995317913796782) (lf 8560036930209727168534) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 11610988677) (lf 94568939520044) (lf 11610988677) (lf 11610988677)) (node (lf 101717107957927) (lf 9372080991117006307372) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287332425) (lf 1130517866685792292) (lf 53332287332425) (lf 53332287332425)) (node (lf 9298262528114529304756) (lf 7305739406784581795878) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1237141) (lf 963880282359513160) (lf 1237141) (lf 1237141)) (node (lf 8523341871) (lf 1135006070465888308) (lf 8523341871) (lf 8523341871)) (node (lf 1876131) (lf 7674674271766769500168) (lf 1876131) (lf 1876131)) (node (lf 141304358953199) (lf 140753864360052) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 15637733513) (lf 94562295316496) (lf 15637733513) (lf 15637733513)) (node (lf 48933166948361) (lf 9372026953419035902006) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241481) (lf 1153011674090078222) (lf 15638241481) (lf 15638241481)) (node (lf 3391789) (lf 1108019656671527000) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4764803079) (lf 3416479) (lf 4764803079) (lf 4764803079)) (node (lf 8781505959233624260750) (lf 7379508371979579588652) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929188018558074372242) (lf 16912449632) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141303419363561) (lf 9002839852772854530070) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 44531361898505) (lf 1144009973803499566) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737953558581) (lf 963865983540789294) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810635) (lf 138005219508342) (lf 1810635) (lf 1810635)) (node (lf 140204310323415) (lf 140748629147686) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 157234323701774) (lf 112156629106755) (lf 157234323701774) (lf 157234323701774)) (node (lf 1614019) (lf 7896161325630509187124) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 8781587002582412951560) (lf 7315693637) (lf 7315693637)) (node (lf 17249059056) (lf 1098979471933505592) (lf 17249059056) (lf 17249059056))) (node (node (lf 1044936280432214152) (lf 1144009971319816208) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1044949476249747652) (lf 786496) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 62129722662989) (lf 7231952417295469838350) (lf 62129722662989) (lf 62129722662989)) (lf 3473729))) (node (node (node (lf 1122313) (lf 100059182293008) (lf 1122313) (lf 1122313)) (node (lf 29140480991253) (lf 954857684640202796) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098999269653364932) (lf 1135039055815114848) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9445818464107210014928) (lf 7674593222366639472676) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1243039678052057092) (lf 900827140072210486) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1564861) (lf 117659421818926) (lf 1564861) (lf 1564861)) (node (lf 14832804045) (lf 138001997561926) (lf 14832804045) (lf 14832804045)) (node (lf 7852597305) (lf 1044942877501489220) (lf 7852597305) (lf 7852597305))) (node (node (lf 10773348923200854310916) (lf 16107044931) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111747289221) (lf 954863182198341686) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 936845488912203788) (lf 1892455) (lf 1892455)) (node (lf 3178761) (lf 8560226106682844512324) (lf 3178761) (lf 3178761))) (node (node (lf 59926403964941) (lf 1135007169977434128) (lf 59926403964941) (lf 59926403964941)) (node (lf 42336231399437) (lf 1135039055815114816) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057823917) (lf 1044913185855569934) (lf 132507057823917) (lf 132507057823917)) (lf 3391821))))))
set_option maxRecDepth 524288 in
private def p29441 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c5c28c86e30ea136ce1998dde9b631abc35485529b5b0c842f587249b531494266c351081f209441387e08817102c266840e909313f42f188488fdf12643cdc7ef0f491cce28287328ee71c5439887330d1a15c42a947678f021d9600687670ec91dbe2e883f8873f01e41cf476b8a4a1cec252cfd510390e7e1b084a70b460e7a24fc3470ea900262ad817e800f001c02d800900be017471c8e4b037639a40db8e590e06399a06cc3450e9d002600380e100b6017402c8057001239346d98e3b01b1092e3b7879a80130174004800700b6015c02c8dad01b2001c004805b00ba015c6da8e3f049641042d18df51c85092e02d805d000e002471b80591b5a015c6da8e3f01560f3c71e86fd04ca410c7228e410ec2029c394901e810319f422640098b4e001c02d80570012020481581bb036e0d841cf849f1cba39bc37d8e75049639da24fc49f1cb61bdc730824b1cc5127e38186f91ce639c4125c67d0dc61d7a040c009000e016c02c8243037606dc6db87731b610026003805b00ba017c02b903d1b6a0f3c7288e4f1c92001c02d80810e06391c3b5814b1c21001e070805d00be016402b8007001237cc783824b1d9911e612480d68013001c02e805f00b200246e28eb100ae127c06c8343047a3b3c2528cc50df61c0c7698ed11daa0b2c33d8761065a0c4a23ac47508f213ba252c1451d7d127e003805d00be01640048dc51d62015c0a28ebf198a034c0538021027a3b3c37d87031da63b44252849f0cf63acc2774009800e017c02c8dd100ae092c003808100be04fc0a28e191dce3c2438187011e163c3c786859b0cee15ac2e181b507b23a0c77c828120660022125c24301b1091e052824b01a1002e01080d2800f36a41b080e10102017402b800b000e000409f81451bfe091c70a8ec11dae1bec3818edb1db2129c2d1839d07a207147638e7f08ce36ea24ec2790625091e0a28da900ba016402b82471b86372437d87031b9a372c253836107aa16641ce42479bfe05146d4805d00fe015c06b80d3014e091c0088021004636d41b081db04ca0984759849d073e3c9c09e449d8946129c24e84ef198e332437b8cce9e4f14dc2d1818f1d6f09c41694eb38a0e112a6ffc1451b52038402e80571d663abc75a8db50e063ada6efc31b06a136a66d485a71bbd36ae6d58f511ea61bdc7ac4dab9b563e6c37d8fa89b571c0c37c8fa29b5336ac6d480e100b2015c8158243037606dc6f18dfb0e0637e26d5cda901c236aa6f8c1f904d1377e1b08057026e0e7a6d4cf270b4e06dc0dd8da91e76016402b90411bbe37c26d4c5a706c2015c1cf84a71e4e3cec02b8db51b5204dc8154de79bce37fc37c8de49bcf1bec37b8de69b53020402c8da88eab1c5c3aa4da984ca06dc09f8da920670fec2254f3b8486035a793c0570b4e0d841cf84a700ae36d40a28df79e763c9c37b87031de937d637b8e3c8833106433a844a9bc311542774dd19ba2017c02c81451bc237d402f8059037637da6f8c3cf1be1409e42c87969bbf015c82083cf1bde1c0c6ef4f1b90b21eb26fbc7031bed36f634686ea9b6b0f543d9c59920811dae2ac800b000e0004233876b06e11dce3818db484831dcc3d9423b848208ec1894dbb8ace0a0481383709b57016c02e805f00ae3c1c7268eb306c205142d38ee91e220e7c25386fb1e3536a60d78dab208a37946d490331b7536ae6de8de7206636aa822c6f70e0637a2821c265089520564208814814f029c0694f279dd61be4793430589de0c140ae4f3b9dda3c7c37d8f2e8b0716042c18f3a9c7736cc1218e3aa0830d841cd503d9c960d8481e503b86c240ea6dec243035e06ec6de5033850200223d0d0330f4140fe30d825a8efb1df43d0471f8e1e1c7a81ece4b1c6e40ee2d3839aa07305c40d6503783d6098412d50358a06045c0ae503390d62072818c1eb04b540be27f8480a05b2044292502b82e2169c0d6478d909e1e32814c503022e1222813c1030fda1e664208798907b213c41e48139026131a812c7150e65408e42c87e8a0432074406c86b10191efe42f87be8efb1df440e85249023217440f480f904e20423f7c775101d1dae3f6876b0f3203fa004c00b001200042b3836f03021fbc40d87b0a03f141421548138fd22164409474f8e2e1d3a80ec7e910b220d280dc6a1063e1c8a80cc5cb0c21211e42386508f9b1f344298860a02f07ac12b50158a6e1b9a434c5430a9218ea425c59d0dcd211e434886b108d1dde3bb884aa0273f5442d501185b6403e186825ea01b05cc0ba8312a01707ac11250098e2a0cac30687349fe30cc47f850078eee1e3c07247919fe60d323bcc7e101ca1de43c8500583060c8c10f500386360c6454650018fb61f2e42f87ca9fff0d8c1b284ee9ffb12e422884709ff7114424c4ff984e23fde0f5832306253fd638782e50d420d343908ff390ba1f6a7f8c26d05793fbe2bb83869fdb1eac7f5c8570f69190e05580e48c8319042a0864281af035c00c80d89fd31f641a64fe790e61f8e1a6877b8ef61f8a3e3c84d0f8d1f1643587c49fcb115424148498ca21c94424885d90be21727f1c3351fc30d447efc1631fbb1f647edc86b0f413f660b18fd790e21ea641387a89fab21ac4344fd386a20d56434886b0fb10d4e1aa82ef06a514a6288833502c1149e29484c90a4d) (ReplayFast.packedGroup 6 0x4214244c2ab20f1022e74e808b1a5e12240458d2f1d3a053c74b87e71d1e019c825448986c216641eb839a890b121426e84888b1f01a42c7508b89b612a21c3c35f070d421682e838ea0fb13a427284a8a0970d640df8e7f02d6164c155904b03311f9e0a18e348f3b00f423380ed06e204b43f3839d90ae1e72045ce9d073a022a297c52f0a5641d61558198a0d70d7c026907ca0cb08ac06b458f8b1e4174046c16b01194166044803120c917b62e285eca0971ef43eb87f9071e123c74d4fa989161ba2258c0ed02590e761ce8059000e36e47348d78873b1fd473f84b11d2e0e74752904b1d0a3ea42c8816b03320ab40e78e8ea09716641b09058896312c4018904b20cb054c70944b1873a017c2588088a0930d6415b904920f2417683287f689633a943c487d70ff20b3474d439d9d0a06ec73f81cf1d1e12c474b839d20e912c674281cf1d1e06ec73f805d20d64204002905d09623a6a840c05d011141fe3f488590f02022283ec421070932fe02d8088873b0d842cb8cbf005a00d48258e950ada0f441ce83850936128420fc41f082a13ba83ace9b00ba4214044506d8ada422a82cc03520fd398e24d84ee8ddb052c04480311c2512c671a805d0556123c096879f108212c2299c58b1c91022e74e808b0a650b3602f858e811714bc29582cd1d4a1fd473f805d01161e1c40d87bb03320ab4846452d8d220c4a166c52b0a5a3a6c29787f51cfe017404587810f0e216440d87e90f760664154908921023a3c25390731c690b2616482cd062514b63768e970a5a1554836807f20b114b674f855f1d2a0d7c296859920f914b674b852d0ddb165c731452d80be3a7c2ae8ea31d3600043c487d70ff2163c752868d0a5a14ac3c487870fae206c3fc87bb071e41d4245848f0dda39fa847c859105614d214bc47d052e1af2846d0891d1d39760b5805d011b164472e400181160004046508b87a2170a837c357006a0dc232bc6570b2a18fa82cd05920de170a82dd05b0c1d421e34687290d6d41be3358ea68ddb1bac1678e348a673a748378e9b0fea39fc02e90871d1e022c3c088590fd214cc3d983d11d2a0d5c01a837108ce1bb47098ea5056e050471a5089839e3a12376c3570dd914ce02e816b0f021e1c42c881b0fd21eec0cc85330b223a943d983d11d2a1bb601a837108ca119c3768ea3052e384a843ce9b00ba022c842c78110b21fa43c3881b0f76017437d8ea71d4a420c15482ab2102129c71a508382d606640c9858d04563a8432f873f0c8142062cc8361073a1bac1e8868d1d2a41ec751507f9d2a41f61e8839a9c3338643f4507b806a1192376c03506e211942308ea30ad61bb2837d06f1d3941e60b58593033141de42f881f0a4141ce0b582ab033241cc3da507586b205ac2c98199071e0aa424586ea9cc73a5c74d805f1d4a398c2c7507390ae1dfc04550718fee41940cb506f9d2e1fd4836ce7f00be022c835c7890fae1fe4725458f86b2163c246838ea0d30f2474d50678fe6215c830c77f0111085e2c380891d4e1e243c387d7103620e43dd85b30c8e19248308ea08417085c1058312a0cb206c3dd506389ca108a830c16b0332413c0cb82a91d4a08ac2ce873f1ce2152431e505f8842031282ec031027e384a82dc5490d6d11961ab856308ca0dc282cc3e70feb06ec74244b186b21fd41c544af895e138c258503b80f640ea82bc4550959415634685770aa5414e23383709fdf0d7c7f7505180b604b40028088a09f0adc819504d8e061bf474782971d45412e019802f1af141262c78493071d411e41b904581120b6640d878685af0b5c18382d8a08701047414dc982d2372281ec6b704ea1862819c16b1f3d3efe0b581971f5338f40444f9f8b0e01940cc439986c20e627b0c16b01da0aac0cc812d1eb31ee47a9c8410f3d0a9e03a839a85470a9c18082a29e771c4428783410e723c9e7eb81609e2f045c28184829e2b3c4c59f832114b93c4e18d8317063229a2360c4e109b60d143a846bb866a14446db46198d8214ec35d46158c3214e430a4f0f8e1e13f40588dad0bd6081c786c8630f8321343e04edb8d421a8c5f647c38fca1f0a76cc57b031d3b4e23b84ee9da31a3435c42c38d1a15dc35c42c185860b04189410d86be15ec0c7810d024200ac05d83889d9b0d0c1684ec7888610ec6124ec19f3e3e6c3248f9c9d7f1f5c41c417f82d200dc100817e9d6704841504eb1813e0342741c09f018939de38b87150eb51bb634686bc8dd31ba42a186ec9ceb3c5478b86491e2539ce0b881ad8b4a06b2429cf191e261bf478847d190a61f42738c59d0e7e1b9a737c4570d3139a604f80d283db05cc0f6802a9cc738540454e618e8e1d7a72ec2ad03313966115863e9c9b00742a94e4b8b2639261ac838c9c8b391437f86fd1ec139167b787031f7d390e1ac8069071d390613883129c7f05c42d085529c7b3fac3bf4e3b9c7627bc34f89e89c771a843518a3a8f5b1eb470cc8590f0138563f988570efd002e00d800a9017214c4054e118aa61c6434984ee9bff0ccc1a648518e121dd63ba88509beb0c6c3904df389ee1c7a1b7c35706dd377e42b87f29ba305a40bf47218e1e1c826e6c70f063e1c826e5c7190d1e13ba6e4c2810ab600ec0c040a583d602940684dc58d661cc26ddc43901c936de26685229b6b)) (q (ReplayFast.packedGroup 6 0x3ee283bc58d00ba037c83ac231010e38f40cb50739f1a3efc6b783bf1f7141c61ea82a6a0db3efc6b783b31f7141ae1e88384a0d300bc06d80590a66021670a8084a03b0dbc80e85b2a0b300f41408180a0ab01941558198a0a709c41a182d4a09b136c25650498646402a819c11b1fc940ae09880f48fe31fc41208180a037119c1b84fbf9f7e3cd2808c56d10593a562ca8e949f971bf47e5500983023aaa7fcc06f0f653f363338fcc9f7f07347b481d11f7e3f0a7f8c7990f5d3fbe7b48fbf8e063ee27cfc587032d10b602e8e62884f109c26f842c84a7094c2d090389b73019c6dc41f78b9e07da7acc5231e1f1da440f4ed984e20a72753c2790ac13a960f985529d4711f41c445d38ba607de05081f69d4304bc0154e9f8886315a74dc34506253a5e0328ebe8223044407a483588ce20d274ac65f0b8539c62cb90849b8b279c1728a068ffb120427484248fd71ff43f54dad88fa3fba435c3f50151217e1a1901090b30c3416d48578eda1eea41ac84d0ab200f441a902306e1213e2c28e48909b15642d94849a0ba3a3a41dc0fd0f32003241cc05d1f7d04360b7810c8b171c3c42442cf8b160b3a3f3c0690fcd20be1908f0e905b0d7c738452f80ca14ba413c35f20a920960349048891301a4244400982d2002240dc70f1b59206638a8dc48e4f1c3c393417d82d205f20c0c16903010dce1ab8372902f0b7c7f8419382d6064a1c7c359071d065e0b58196832b05ac0ca473d8e221cf239cc7110e71201e387901a8e471c3c391439186b20e42392c70f0e491cee388873a8fcb0ef441c47938fca1e4a3ebc82710491dc63eb87708f131f5c3c443f190360fc23b6c81b0ed91fde40d87f69007213440147fb909a1fea3c7c84d0f1d1da642f876885fb217c17e47ff90be1ffa2e4c86b0b91136643584d88f9f21ac3e747fd909e201a3c5c8590f151d8e42b87628b9320ec2e44535905e14d23eac82d0a69136640b84d88ed3206426c43f18ffa0fc217ec7d505f900363b4800c8ec71d8c006476d8eda00323b8c771001914ce03185329d1f01a483c42cd87660b32153c361054d39be0b78ed88ac31c64737417f8ac205fa725c0691c951dbe1b1876e8e671c54399424780e6091a34cc7190d3107de0b981f68e9b1c5c3a647518e2e1d423a9c7170ea50fe61b183f8831f05bc0c7438386be0e0a1c4c35f0711175e38d85d68e631c54398472f8e2a1cba396c7150e5909ee0ba827a88bf0d9422f47358e2a1cd21c2c35f07090e061af83809b6b0d146da4e8580f640aa73fc505201139c620d83849c6b0c3418482d284531154254422384460c0c1144e1387a64102258c06502d612c47ac8f9e8f0f0ef43c34d2f80de410241cc03d0f0d20262cf90408fe715cc83547e986863fe23cbc4dd21150afe1fa842882830afc189408b9d1e053c697808b20d205021c6c46d052f207c10bc85f1011050669787e91cfe01746978e9b02823a3c1c687e91cfe122c04586f70dfa3a947518ea7094e1a3471a87971c26413414b8e950ab200d410b8e9f0ae21ca435c47e99d1e06dc74247978d1a022c0188e630dda03b43c08789055221643eb8e710fd21e5c41c8ea10b021e1c74a87f31d3e155c32485b28fe715dc843872908c20b0c13e81028f0f0d5c2ac9052871b3a3c0a0848b1d3634bc0458e9706b2161402f838f0fe6215c3bf86fd1d46398c709808b0dee3a9414b8e95058f00d404441419d1e3a6c697808b0dee1bf47528ea31ec239fc2c3805d0f0e38d41638dbd0b463a5c1ac81411c26398c3c487d70ff20e323c3c08b0dee3a9437e8ea31ec239fc02e87871cc602247098035052e3a523c3c08b1ec239fc2c387890f0e1f5c40d87f90f7640cc1548dbd0b463a5c6dcc3591b713d862d282c51b793b4e23d8ed29d1f3a6c747870301150dc61ab8370833305ac0cc4ebf82d6161c83a4e9d864e0c4a167c16b0a6608c483841ad81b6021a03bc07702e20b3c0d646ed80b6398c37684b09cc700c40444db9891e0e3a6bcd07710110a5e3468577052d21062e5873f0c7520c675f8788905738f404147f58942398a3dec7bd0a6a1f5c418408b9d3a422404547d38b8a1ed63128535107e2164415439b80ca3d82045c7b51d3a166404583a106c21f4c037839a8fa734bc0458e9d0fa615b474a83bf1d351f4e7478d2f0f6a1fd403c8e350fa639fc15580751b7201740b58e9d0b32022c1d085c303aa191c331866f1d423a7c2c682310b8a06643de87d7108a18923fac7b501160e843d98e9c8fa73a743da859906c2022c1d0807b07351dae287876a8f6b3a5c0458e9d1d360ecc69781d11d091e7e43587d305f91bb63cf88410f09022e74e808b0dda422403d80751b7201bc697807900ae39fc7478e3505563a143da85910b1a3a9475086630fea3a5401a80890f0e206c3dd90831d4d1fd62cc906c8f6b0aac0b590730332036c3da8d7910ae1dfc82c46ed81163a743fa814f1d3a1bb4045508d864a0c4a842c68d0dc91bb63fa8145210a39fc3fa80571c6a34bc74b859306b23a6c247838f0fe6215c3bf86eca10b06f43fa47e7891e1f9a1c5c35907151fd674b87f500ee04d40998e7f1d1e3a6c2c78ea50b2e1bac34687011d451f9e1ac87e68feb1fd474b504b864e0a723face351d1e0d6402b8e9b091e1fd473f87e78b26) (ReplayFast.packedGroup 6 0x164c0cb42438d7a1adc1388e9c81e303c413d41ad80e6094a059c7b105b2001e0038088810b090c04280b304923cd2059c0d70109026e01a907f08c9021e0188e631c321e1a042c09b02963da40598fbf1ade381c02c80851f1a00d40d680870efe3fac3c08f1b10563b8412184771cf20aac75f852f03263f0c1158f350cc6421a23bc13f01350e662a486bc835b3ee41218fbf1ade381c79a80df1f5a19a404d80b3010a3e3401a882b1dc20164044877f1fd6052c09f8f691cf21f9c75f8f991f860f5422640b3a0e602160428d9f02a6026a042c09b00a202147e180b31b5a3f2a059c82b1dc23efc6b780851f86161c70383a1035a1dfc7f5805903320e640598f68873320ac770809b055604fc73c40b38296026a042cfb91f7e35bc0598f990766381c06d802f10563b8402c80851c9502ce2b6809b0486165402883d1070e11dc05984e50f660e6403c84ac8167026c2b6805107a20e1c23d906b048602ac21486610899026e7188fbf1ade41d47b4882b1dc200c470380590a6614ac6f88fad01be020c3c0877f1e363fac0cb8f35045602cc13481f9013605f475540b39f9a090a04dcfbf1ade38c40188e0700b2037c04187810f1607e41098d9f013602ca6f8c5330a5638c47df8d6f20ea3da44158ee10062381c02c901b1e6a37c404488390f0208ac3c58f1b04d207e40be90791d553fc63ec835082fb0a040be4df19e6a38c480d8fbf1ade41d47b480311c0e41947e18ff10f021dfc0e28f1b1fd63aac8388281045637c2299ce311f7e35bc0188e0700b240447e190090a660222804c82b1dc240447e190091f5a3cd4718901b1f7e35bc83a8f690062381c02c87810efe1e2c78d8feb1b923e7c755822b04d207e483cc2131b3e026c06d80b2a02340247d68f351c62406c7df8d6f20ea3da40188e071fe21e043bf8f1b1fd6421c11590709fe33efc6b780591fe2022406d83a12022367a838c82b1dc23efc6b78e0700b2065c0c9859305563e6473c83d520e1406e12186691e6940267188fbf1ade20ac77080311c0e016412180df01060b6441b90090c8e3cd43318fc30b0e0f1c2d950099e6a3efc6b7907920ea3da44158ee11f7e35bc71880311c0e016406f80830efe3fac3c08f1b210a3f0c843822b0326377c8118e4b1f323ee480d8f8d07a2280c0e282df2011421e13481c503f2374475550859f7e35bc718803110563b8483a8f691c0e016406f80830efe3fac3c08f1b0b0e37247cf81991d563cd4115826905c20b8c0c189e2a0eb3efc6b78e31006220ac7708e0700b241d47e185871e6a3ee41e4842d0f021dfc16c8f1b1fd620dc7cf822b210a16cc3238269038207e40048eaaa10b156c0e08eaaa0eb073c79a50478d2209ea7f7c04d070520ae4158f349f9315ec02983888edf028c3b7482b9fde06ec7e147898a9214e435e424390563f0c1218f350f1241d2121d0850486367c7df8d6f106e0b640038fbf1ade090c6cf9085208d1e267df8d6f1f92017484282431b3e20ac7e190891d56156c01785810b66191c84387810efe3c6c7f5800903f21e220d6c02f00b206b2003c0070001421e8428fbf1ade090c8438d9ea1133ee44158fc31e6a1c0c0e08f68a10f00bc0445047805e411a842c82b1f8641967df85331add090e4158fc31f7e35bc121853387923ee2081c1030301090e79a8fbf1ade14cc02c8e0700ba3b8402b82431d6114ce4158fc30a663aac2ad90651f9216047df8d6f01121e043bf82d91e363fac41b80090b6607e43238f350f1241d67708fef836e3fba3c4c82b1f863e7c11582688a6741947df8d6f0a66381c02c80890a66381c83a8f348a6714cc3c48f98a0eb3efc6b7805910563f0c7e4877f1fd606bc770906d84623e7a832cfbf20da35ba3c4c0751cd119361e7882c8a673efc6b7805f1f9220ac7e185810a6600b4026804b00923e347558e310ab2193482385b28c9b3efc6b7805f0c9a0b64731464d90563f0c79a86470ab21eec3d8905900123da40fc8269036e08ac7cf8ee08a673efc6b7805f1f92419470382cf0a663b843fc878901123f24703882b1f863efc6b7803320ea3aac7d6864d01be28bc0d78682a0eb20ac7e18fbf1ade00cc01a80311d563e34718857b08360e2423e8fcb9f963ee2836c03102a638c2832c09f1f7e35bc02f8fc910563f0c2c081531c62398c3bf90651dc201cc069482b90563cd2830c56d07b220b282ac0511b5920b6026882c8c5315b4835462785064212298c6270a6218a27f8cfbf010635ba415cfc91f7e35bc7f890551b3e00bc0dd8ee10b1a41848368e0701b608c44158196a0e301e43d9506d9f7e35bc8368f9920e241e47d650619f9206ec770858d1f7e35bc82a8d9f005e3fc483a906086df159c1b750718b3241c283ac58d005e036c83a50858aca0602830ce0720c241967f59065032d41de1f985d69fe33efc6b7805d03763b82081cff1020541567e481bb1dc216347df8d6f00ba071475581cf1ed241dc842819720aa08ac1188e791c0e01c475850859f7e35bc01987bb05b202241d090119f720efc7c6804d202141de7df8d6f1f5a41e483b50838f321ee283bcfc903763b842c68fbf1ade01740e28eab0066073c7b48fad20ee381c04f908301121dfc7f590551cf201c40684df19be205f2841cfbf1ade08ac41c5079878a))) (q (q (ReplayFast.packedGroup 6 0x45de0268388a2eb10742255173815603a28b8c44b1d8e3c728b7c375084545b62f28aa0a2d71b0c19185030242057410580b9017e09ac13a8273057a1bac0158123072a37c28b4c59d22cf07bc31f5165824205728b1c6390aa5458636d8552a2bf066c04b81dca2bb025c1f4515b83de41da8acc3752051455e1988790a2ab18d42e082650d05454e28a8162a2a30cd40b1514b8a0e452a8a7c329018608928a6c63720ed452e19480c302960572417c31b103620bc43382f722931dec1a8514783de175a893c5c1224d451616e8352a2870c6c8965141825614540b0513f8646060c133910b054944f608a815ca27713a4211513986460484061815ca0eb178c83a5137824244ca89ac3770af944ce1ba8484a26309c470a512f8312154a896c33506a144ae0bb8204a253054c14e512784ce025c0c181dea24b0c8c131818d224707ac11050fb8c5e18cc2a950bf8a0e42fa23dc33d08f5211e19f88468ed71c443b550f1874e43ea84fc58721e102ce1b1909e806f00dc059506b89e641aa043c3bd010d0436028810c870315dc1c04fad867e3eb27fdc50d1ff5392602f8e48a1170d1484550c588aa426a836c505218934c628b8d309c2b0c9470a442d879210b20bec03b02f91c4e02e906c8b931c4c2e443f186b60fc288bc517222d1b5e19d86d686df00fc1b7425380d2094a7dcc4fb1f7141ee1df907a9feb0c6c7fa51218f223732722ce450de21be437b8f5e9d4715dc75150b18a1242c2737c0531cdd447e38a832d0e6a181c2fa84ef08b6154a88ec3411fb63f5428b911702c21b0c09184aca23713d421b852485f70bec101411f823e057288cc8670ef636ca88bc3410e714456193811b0d660a82889c19b1d991b5e28986d6870f0c641a543818702141c1c351118a2e3f6c7ea8161055e1ce2887c50f0a451fbe3f78160a21b148c25287389ff712d47fd452b868614aa885c30d060244260c18220a20f0c6c695510586120bfc13386050449440e21d80e4a203377c3ca4ed380a23b4c7b450ff8c1a1cca87ec3470c6a1d3a87dc0350ab2161404487810efe408c6ef8371097243aa87cc34701ad3e7e02e8f9e9d4701447514ff987b63fe282dc59f0c7541662b8905a906b0ef441a42cf80d20b3a72cc59300d23fac72c81969c9b007c7265045a08a1ec23d6c56720b119362b9864c80131eb4004502da05a1c9287bc39509551e3633785690c2515962ce863e8207159414281028f071e343c14dd19fda3742724c3a91c9143d62498972a1e7145c0b150f18aae16ca877c7c10fbd43b67ed8fe88fcf0ecc3f3448f891e11921cdc5930735195e2e58656a1a3013c86846178f02020a2a4c5490c2d210632c859d1081001e0178006a1d7017c1c750e98b9638fa0bfc35f06c20f92059c0b302fd439e28890b8a1cb0cd41a748198a020c9c40c50e383360bac0ee50e18236437e17681508bfb17c42fe8552a1bb0d941b084aaa1b70d3c3e8c7d10fb9436638d85d109dd435e0b9817104a94356223837907d1434e22a8480a1a30a6c85350cf86be0d8c21150cd8bf617bc2a950cb8d561ac42a950c98a1e1e2c2528522a18f150c29b86bca18b180421550c384ca066c76681dd061a197c12b478b86761e2a860c52701ca1e4e3c98828a17f057482a8426870f15dc82a8387217b03040ae50bb89d2139425650b982c608263d08522840b08241798204a16b099485a50b79efe356c1d48f929adb0eec1dc8d6c9f033e046a783c71f1542d60cd8258a167068416b50b1865a1cc2857c76f09dd42b62d581d8a037142480d50ab822a0a8a854c31920c9429e2bc818e84bb06740ea425984ba0c2412c50a58c02108a851c19b05ad428631a9098a13f00ac2a683f8a1171b8c8454b2585ca0b8c592509d8c323cfa84dc117090138d60cd8e3504ad36ee1728dbaa1330d1c3a9509784b606dc12f416584da059284ac7c50465424e27b8806a123041c7ecc45d01e921867ec8860a11704dc16a50898682145c39d5087822a0a72842ceef0e523bca83cc0ab04050e662b883990c2541d627e872481e31a54078480f8e12203c39c503f818e40fa3e4c2370f521f2217dc2fb051141ce27984c10a3d41c62bc85750e691e2e287878aa0d71304238506583c6081a80dc32d2049206e27e881aa0131efc3e59008a02703dc23750118c323dc2804c20705f60a2a7ecc80b08e13f360d38ecc9f971db429a4fc38bfe17cc2a94e318a2638c27dfc3370e713ee618f86a70e453eb6310873a9f3313942144f8d9fe61c8a7b4c573070d3cd63c887229e371b0c09182d69dc3145c3d941658672145409586d102ca0af43d2c7d10f493afe2bb83849d573f5439d4e9d88b203d273cc77b10a938e642e87229c631b2c39c4e15822a0a82703c729044137c622a84aa9b771a8c38448478c42211a6d6c08f03bd367e301902490cb21943eb851e908f211c39d4d6f897a149a698c3411fb21ce2696c86d10ba201a695c4fb0d3e1c8a437d0130e4520ae384880f8eea21ba36bc6d70e711ece19d878b8d9a1ce23c3c80f10e1198e2d18d2e8cc30fe4277453390c6200c206452b8336095223dc0b1019a058c6dd878f0f4d05061a1814104bd11de23b847b00d2019c695447b88ee34c40328d2c88ef016c02e805f1c71119602e83b30b26022470a838e84a7) (ReplayFast.packedGroup 6 0x33419e9152873f2f7c11cd18f16ae318411c857d210e0e7a894c2e3019a2b421cfd179073e379e1718ba4873f035c08a85c1012e373c0a88de71bd637a433e839f07cd449e1ba90d2a19f141c281918ca15f0c8c1079128a12b056c06190aea10f2a9c19a834504e20c6c38b8325022a3854189829d0d3607840bb83510fb61efc42e872309e2057483c8aa0954f0c8c1389086934f0ccc6d981e3212a1f623a0c6b7054116ee06391928afb15f411c8c61231e2d5c8938aa1105e2e941718c2504ca111c2e091550bb20c6c1a98eed0fb6217439086fd1dd515f611c8c61231e2d5c2dd857d154220bc4d38741154d40662e0826522bd2a9e36d82710e2e0c9470a8115053a15e48ca86b722ce25824d3c271068e264e0cd82d28fe33f6c7f84749864a3aca2ddc271068e1c5c7fb457d863615f4433877b225915f638b863521321fa487e84db09c609c418d857d105e309488385bb0bb21c8434d8e148b77111c87e86db0dc218d484c84e509b60d1c38b867f0846433c2dd8375226a264c8a691608b171764390457d9182441c553811b09061ad48cc42398636463c5ab8c610afa1d8411c8335226e0d443a987db060e0bfc1a2885d0b161d2484382688e930c6c08a8e15053a1a6c39085d9030646c22c5c31b066a0d443ed885d0fb23f6c58b9107019a31bc0af8121012e0a4e091815084731d8418d871704721d2c3a4859d203246141a887db10ba269c83a829304d21fc48d842938e2e1d2c191858b03060c6c8c283510fb621743ec8fdb012e42ac34d82930e46054426489ab824605824d3c31b230a0d443ed885d0fb21f3c4d389ab176e441c1718c6f1dee45ac134501984721d2c3b0871718ba45a4134901910ce1dec6d98a55105e17943f88f36a0330c6c83a87f11e6e179452a83331b66441c3ec8aa71fb6025c8708123019a057a3f8c3a10c2a40642aa857506ee1fc28b4c2710646162e8b483128473186c3b0831b0b1646141a887d91fb61f1489b8751060e08e48cb8269236240642b88e14a32f0c8c84345a183060a7211cd185162e2edc17180cd02be3dcc15b82388b1709c41a282d30b42162c8bc80d704d237728b6c1832155459e27f8ffea10f060c84351378a1645e47f14fdf83de0c4a2c5c3230e2e09c41a29167062515f68c78b5718c20d1c2c5876121321d3c28c857d0a7614dc3758271226e15ac2b78fdea26f14dc1a3874f2132146429d86eb04e2385429b83470e9e426428c853b0dd615e40cd91b29fbf0c9414f457d8ec2426428c850b12f20d1c3a7857d063644dc8cc833506a21f647ed916d0dd616947ef825f018e058a8b6c2751c2944de84c85190a1625e41a3874f06361a6c89b86e1066a0d443ec87db1fb6217462e87210bca29dc8cb8aaea26f0d1c3a7868d213214648cc86eaa26b0c341818ea4a11b062404b81de9fbf0c3470a458b98c22d5c8c783a10b160fec3b0916d1fbe15541bb908d236a06242df9134a11b0ddc2aa83fb074246da7efc7610b1618dc31c857d068e1c5c3088fdf04ea1b6c3469137236208fc84651b19e6e3bdc2f282e314ed44de5db82e31ee244dc34f8c6ea2db1d842c583fb0c6e18e430d857d068e0c6c1d0875109c6136c27291b123723f7c2aa8377066a0d443ef877718ba45b48dac5750ad246d28b6c423085e45b432851b984ea1a628d8c58b07f618dc31c857d074246c47ef855506ee46de2bc856b236b1fc412291b3812e076a8d8c69b06361ab419a83510fb6217462e87210e46179427d8aa6a3570cc41a847f19d1a3c141b7803f0fe146a64d389ab0aa53f7e4bc89750aa5162e30d857d0c2a1d84225831b1fbe3b1c2c58faf227b179454b4fdf987e20bc55a457d8afa44f43b081eb068e0c6c38b90990e9e142c4bc8335235217e43058fdea27b15f48d58761227946be3929149a292219a8d6c3230242140c0ae821d054544f684c844b09b631741918ec71e3a086489e51ab8afa46ac3b085370a760d1c38b90990e9e14643f486eaa35715f43b083470e2e07ac18d90990e9e139428583350bae25e47efd1a30b4a097c1a880c71fbd469e139802aa343141c7ff457d8afa0d1c38b91a10c16469a8d0c6370c7246828d4c3470e2e469e0f583230a0e030c7fb8227051e05728d0c3470e2e25e48d1457d8c6e46842be860f042a15c4855457d92f215f48d2818d0ad642aa8d2c6370c720d1c38b91a386463fdc80682750aa515f64bc86370c720c8c1a3831b0e2e3fdc806833504ea154c0c6857d21561a6c1a887db10ba1c8c27e84fb185d468631b8639068e1c5c8d0860f0ae2063485551a183d60c8c110816f031a3fdc13a89790aa544ee27f8375227611fa8cfc2330562057a8cecfdb02c5466e283815c854b1a6c15251618dc245828ccc32504e246528cbc12b02c1126e38b849f09de168c349849b0dd546561a387170dc21b6c752d00d1d4a0c4a8c9c26b061a0aec0c8825e8c87190c0ae519181ae45e46ee5185866646128c7c2ed16ad46368c6882f06a630bc3ed885d220d463618d8a77154e0cc43c89106a3170d4c3ec8fdb22a1437686e8552a3130e241f45187814a3ac4802518586622b42726ce4d0aa6009406a5031868e40c28c1c0cd02c54606095815e8afb0dec35a857ca2ff14ec29b86eaa2fb1a6c391917b8992058a8bcc0cd1601)) (q (ReplayFast.packedGroup 6 0x4634580423785d209c45538ab706323202057c0af18c106ae8228180815f13540d590b10d621aac80d8115064a14240ae8101015e08dc81f834704820a4430985410c6e42643a785190dd50a462ec8335015617d47588347201a0cd43ec87db0f9e1efc5d28aa112f20c6417190cb040e18e40f090990e9e0c4c28586c30b763f8a120c3472162406c192850902ba45ec7fb821908960a344d6913f1dd106ae26a8101015e08dc81f875f0522045419a83250a120574055822b04fa3ac43ed87df0f7e1ffc3bb8aa118ba0c640d58ec7184a179c2058205040e19543288567007e079c2d6862b0302090442241ab866a3ac40d587db0f7e2a8417689a683570cd40d58eb186a60d44171831914ed06ae3ed87bf15420c641768979064a142439a811502ba02ec0608347201a02ac7588273035600ac035c07100d605420d5c30d0356453431c90ca9d630a74189817703c2080a0d5c347061a09cc8a6825f005606ac8654291868e3fdc08a83250a1205741488729043a0bb4855429183d61cd41488de784c2088226ac10118bd08de11b8c5f1032318431a90fd21321b0c2858519066a2e946268c550972114409587ee846f460c62f40af815e135411b438b88ce3ca211bc115064a14240ae80ab230a379c134838b219e44a41718ad114ee0c640f183510fb21f6c3ef87c50f7e1e3c11b90650c9603921c5d18506a61f643ef8fdb0f1e0bb408a83250a12057413e8e1707162c024d3c115064a14240ae80ab0bb21ca44d3438b815603342be8dcf02be03940718eb100ea03b402d80311dce03f41d791010715379e6f38115064a14240ae917b22630d4c3ef878f160202ac06680e5135b3b1c62e40af89aa461408a8325020209f45dc89ad13622c6463f876105c60d4c3ec87df1fb61e3c8d880cd02be049409480af188245ec13482ed226102be21d80e501ce00bc057883aa3630bb471344d5822a0c940808c5f0a1205748d884d52162190c6f391b505da46ca8dbc0cd1bb946ce14e804b1d0646ca8dac28d01ae46ce8bc8dea89ab46143ab8bbb16362ae417184d4a363317c301901b23071d5c63044d58632078c1c387d91fb603348c184d502c5467e28a8fe2a3373ffc3b9518f830e0a7289fc32321fe433c1309170a26f463c5685131a31e2ee2885c6b32265433e1718bb6a07f1c5c38a8c829903320c58c908b066631ec1a887d91fb615f2321c6010e6508e67708ba4820b3f54770410185da08e40808115064a0c6c19a83510fb61efc42e8aa110363094283815d18ba02ac2f28c808203190c0808737020a09c41a18e1504ca066c88982d3026e39c40a190e299031c846408204a04f3b8453b41058c86040413287370e3a1d6c0824ef1826a0e5425741018c860404630834304e20c9438b8635062607c488990b50266034a41fc4350a630da420541018c86318408a827d04ca18d41158100820b379c77b4101866a0c6c1a887db10ba191c6f38ef11c2e441c298883f204e00160828005020132060bb869b2155162e793911688571374274842a847308e42c5833706360d44191811522f61f6c42e831b184a41d462e482fa11240fc879458b84720c6c19b910b06a108e619186430e3a09f411c882f0b1630743ae8c81088204548bd844f04c23c722c5c1150c860d1c38b8ff70636433c19a83510fb621742c550cf84c2190a7ccc4071e89162e0c1858a9623136c7cc482f822a0c6c89687db10ba2c42321c31b0e3a190c867875d227e09a477b882f16362c5c52a83370bca0d443ec87db10ba44443908ad10d3644c2417c643227e0ccc6d987d91fb644ac199831b0e1e2ae441781e3226d466608a917aa2d71f647ed916aa3270c6c8bec33720f30d443ec8fdb225520be18d8b1b157236cc41781e30fb6310c3df8325022a41e2867d17d219d3e3627e8f8c9fbf1c6c7ef51839fb61f148cf879ea2d745e4879512b8a2e460a3f1d1110fc5442e3ed885d022a2c4619182670306442a321d13f0c8609c41a2871706360cd41a887d90fb63f6c3df885d064a045470a8313053a1a6c0f081770e4613c4264815d0156080c0b180cd14a9190e8c2913f16220c6c1a887db0f7e21743218325022a317483a80cd14aa2bd42f285070e42057434d80ab134f44ac8554643a30a2c4418d83510fbe1e3c3ed885d227e1c7413e873704720c9408a89a720ea190c2f2872509923f8a321ca8b152e11042838642934f461418d83510fb23f6c3878b17176e2ad40af81e322d6269a8c7c2e31ded44fe89f917da2f209c419a831b06a21f643ed8fdb10ba45f470a517b8186466a89fc11522f2461418d83510fb21f6c7ed885d22f61c8c34d818305453f863ed83509623433c8bc827121160cd418d913f162214547f0513f866a0c6c1a887d91fb64632867d179227e433c5d25079853a141c0bb907902b9401e80387a6a19f433c8c2831b1bce0d2a8c6c57d18a9433e5808115064a0b8c867815d01561f7c3c780e300fe1f6c3df831b01ae2a846f58dcf03c6269c33c8203032205dc0ed516b85621e7a885c29d0b170a8c885869b0b1545a61a58fdd02c1459e22a8f16a27f45e48c2831b06a21f6c42e87d91fb604548bd87250e46176434d913ea2bf099c885513784d61e7a85ec33d02c53b761398ff69cdb3b7473682ab1eb5421e08e90bc8afb) (ReplayFast.packedGroup 6 0x8c00e80d0a3bb0b0c2414c718d4631c28edc6910d71476637190568d2f1a5c22e827a8b771b342dd51d7a3ae2cec1718b2aa3af0b941708b82a3ab09e4169424384c2066c1a18242a3a709b414451d184c2066c1a190169fef0cdc7fb51cf812e170a8e6c44d21ae3c728e5c14f03b100a62a7802904f520be7ed8fd5105d47265cc8bb720ea2ee28e3c3172375457e13682df22bd471604981dea38705bc0b881d6a3832c048dfc62118b946f613b82d4a28345043ec51bb866e0b941a7406986b201a28dac07f012e435c07451b38c921c1a8d8c005231e2dc28ccc77906a546560028b56808b075c02281dca31f0cdc28b8fe306a2031c3ec8fdb1faa058488b908902461b0c30d885ea31b1a3437351878352217a057c345015d05f619e817ca30716642a9516b89923eb26ddc4b91b75215e7ee87a484a7066c42f406980d2215c1295163a2c614aa8b2c1fd0511458e1869112a14f09dc8894045808a429a8a0cfdb21e5436e86d8816905f0d0441747a58672450215ec12b0a2a0af43d28160a2bf0d2c8008288a27f15ac35c5139819a2c62024c04b00920a7289bc63722c520ae366882aa25f0c6410351299bf2364c06d8d58a24b006400780c4a213145c1a08160a2030c9c35985010e6943ce1a090f2a1af31742208c0e987f17ac61f50cf87260f9a857c1f1017621aa856c33106951c860fe8720a10f15bc2b582a2a0cb186c0638258a08b115481fc375205d40563ae8ef69fef3f9c39d4fe19c721e8a039c25b04ae01cc7344fd781a6435a7e5c5750c2137860cf825888ff115427f837508fd0cee19d8517222e0acc0b04d7f829207723f5c04900960a8a222c4ff1bc103863f5844481bb037407080db01be35fa793c17721593c362838325210d3ac634690150d6d1e1e3c38494823b0c9408e918e92c30c641a8495d92ba25840154ea1853a15e41504e7382461cf26f3c7ff042e102426b846c8e4f0c841038f0d0e4d1d2613887489bb304843a482a304ea44ba0bec0cd02fa44aa6ebc0cd1a61375628286010e69370619b83508407078c101436f88020dba6d7c5b10ca936b62d186e689331b4422884b9025612626c6c5a50dcd1d9e3b380888b5b18b42d64d7589b6120269bc4eb09c21202422c595108934d620684d708e1349e36884510fdf14543f74d2583d6379a3e3c0cd0f8e2ff2641c1331f993206191829b043a0572119c323031608ca2c5c6c30246162a620c61b21112ae63658d30955f050c2574aa78a321d8484c4a55864646624d9c3a71aa1090e1a08242935709c416849a78c2634f24c9c14303a903866938d7501c2374a06ecd271a4a037469a48c18d6e0a7a422c5970ea91f266e78daf055637023e3c6cd1a611ebe2819138846f08dc6c6473d80fe054236bc51506821b5c0958f268bff0cf417945f1867e38c2147c28f062500160028bde848707ac12a9017018e186c12190f28b43052414e44d59b0234dc06d8dd4871701b473942f38c4244ac121cfd7211108e62ff9124846702fc10f41f78a064592082c31b0e4502be3718754800b02bc00282dd05d208cc1a94005820a001426a80af066e1cdc11c8351063222fc4608115064e14240ae871503ee3ac435986ab0d6209c41a1829d0486012c0f8911302663a8211cc7d91fb604140578337047209c428b89ab222508e605782338fb23f5411c41f7822a0c9c284815d1c2a42ac8588735060e0c34025875f0c0219cc32c8e8304b504160578337020a0b74174873c82fb18843e44105800a02bc0be833706a23ac4179831914aa04140668d310f4e1b0c36587c7155e08cc09b884482fb02bc19b916a820b44ac52a400589aa0454193850902ba02bc19b873722f602fc00282dd05d20d4c3ec8fd5020a05f43af88192162406c358821907123ca47118f0508ce3b845d6417d83d60c9c30182630e6a0a541104005822a1354193850902ba02fc8bd81f9015e1cdc13e81f70d661ac41c485a10be21d7c80d8219043a388c77b8f051d1a05f43d78799071600122f8c1eb064e180c13191088b43135405785a10be107de08a832703ed17c608a83270a12057439b875f203617dc10c821d1dee0a7413890cf226e44a43108ddd1e7a461c31e85951b59168608a84d5064e17c413885a0908b064416b462b81da3f2a2f8c4d5022a0c9c284815d0e2a02bc39b83490be218aa39ec1050fb20d4a082cfdb020a44ac568462ba15e0c4a309cd8501b637722f8c60322bd174e21d86210ca116ee3ec8fd5222d16b62f890768a83046c15142418d86186c39e423781b635120fbc5092156057410e87348203179c62040af820240fc1928115015e09c4174829d02de07dc1a1831303e208dc284911502ba012c0cd911305a6048c0998137025e1b0c01589951ffe267c25c84510a160cd43f7423784e20c941a1811505d20a7470a8579190626cc8ca899283ef02bc13882e9022a0c9414e8101207e08dc284815d01560cd4120901b0bb208740fb8313068a2c6c55c8291a1520c643df8fe08483045408080af046e0cd4192850902ba02ac13882e9053a05dc81f82411636060c55c831903c60d448778202848309c41748e150e520454192850902ba02ac1a2908b0eae0c4c85785d304d20cd406b91791bae376412087a71fb61e3c3ec80e506a2192c18c8ab48483)))) (q (q (q (ReplayFast.packedGroup 6 0x31c48b38f1709c61a4c84c86390dd50a0e7718d731f8a38cc7e081e79f3e38f4216416596d23682080c0050012098411586c302022f7c5508f1316ae0b941418ba5066a0d343ec87dd0f9e1dd440b812300c205942d581d10e0e31c408b815082cb09b417286c31e260d343ec87cf05760644678879f03ce05b440b816b02ca3d9c34486d90b0e31e40cb8ab70b5e1edc4d8908e850705ac5ef8b5705ca098411586db033605940e2913f1ee23a4c6388285022e389a0b2c28303b639bc1cf8c7b1ee23b8c6b98fc51f1e06542c38484820309840b5810123ae37ac23c8aa721322ee48bf850b02ca3b447b886a116763c547f1410182d61b6c0cd848704c207140e8913f0b1a24346388117107206540809133135a113486b84791f6120e66f584791ed916360b5822b0c364264271858d1e2e31c22c6cf711dc635cc75681950b1a00cc41c83a1088211347d9448784c20a0c0ed8e6f073e121c4868c7ba05231c2486ce0d08f23f3a243c22b02d6186c84c84e309b624346388117090d24367b88ee31ae63f147c781950b1a121601a85b110710e7e2bc86b88507025c22690d71f4a3d6c129c7031f55002614182eb036e07040e781cd05da09a40fc825322722434350814b001235c46d0425384d2052c8a581f905ba05ac39b8d7117723684004917f02ca094c08f839e82cb2dbc0b28c7a873f1a84129839f070a12126d0c68d0d7214dc6de4d7196d200248b38c7184a631c45b742538d42094a004cee31ae63f047198ead1f8a00cc004842c96d318641618b178a064312141c00522f205ac06b8deb23ae36d436d8b17038a44fc6df8e0d05062dbc59d8b690636467a58bc26901ae2c5c6f591d71c0a05ac3708deb0c7e14e476886ff1c192c5e0b58deb23ae1b6c0ca83290e2e382c4d68097162e071489f8dbf1c1a0a0c5ab4b179c0a2c5c32482c9041a3822123c247059130fe8ef8e4c935b113461f4101820226b422586151f5d31fe18b8fe298f304ac63c4c3fa1ae37f258bc1db1c0a084c10a8649162d2ee65c18bb9063647aa0bec3290a1205f480d4bb1935a112c6fe46c98a061202165c2cb0d912c5e6b88da101b6382211bc2371bd52ad6008800f01a526a67ef8564921b033456248f5a2f2112c4d68de29077075c8e781d48f7b146484c46c981e61b120cac19517f11b1634a827a8c8309b415ec339057918ae1408e8c8bd304bc85345d3865245ea08fc503065202fc08f426f867e44aa129c69f16c105f610c815c82d731845ef800502d6475c0be824317be00140b5819505ca17fc562417d800a475c0be819b000a475c1298a65063246c2129c00523ae0c5c8c7417d800a0654172817c832b0b945b6416b97be0cdc0b58509065a406c2ec819521fe094c130826f18ba0d4c77b87d90fb63f543ff814b029e05142f48e2302ba34f47948e57091602ac77085d28c3f0c5c8f48f268ba72e64376843b077e102a137d0ff203617648e8861b18ba0d4c3ef87771d8e1942129c16b032a43fc80d90b10d360cb42848bdf04de00142ec83530fbe1ddc30f87db0f9608640ae80f70bba09b458b825315a2174c5cc461f958a2db42e98b4a8bbb0c5c145425386a61f647ed82eb029208dc879419582d6406c2ec90b10d360cb42848bdf000a0d4c3ec87db1faa1efc0ca82531dee0bac0a5814f028a409c711815d1a7a395c18c80ad01da02ac018805b040e05b430f85dd11ea20ea30fc3530fb23f54813861f02f9094e0ca8bdf06a61f647ea8fdb02d60cdc00282690bba145c8799089222e0584063861b0d861b340918253165517761a987db0f961f647ea901b0bb242c434d832d0a120c5c2ee90270c3e02ac0ae80f7051609b45d2461f86a61f6c3df8317015a1f2c3ec8fd51fb60cdc17d9009040e05a40bc817b03ce3b84486851721e6422488b81610196187c362862a8bd338c47708bb08bbb0c5c3de40ad83ca02b4103419597be0d4c3ec8fd5032a3bdc88b82eb0d9a2eda0cac3530fb23f547ed833704d2145c8799089222e0584063861b0d861b340918253176d05ae5ef816b032a0d4c80a87d90fb63f5442e82eb229647dc18d8ee1239109be32091c11e7906560028b5718ba317c1a987d91faa1f6c42e8261160245ac403416b97be00140ca816b187e2d5a0b5c3530fb621743e587d91faa001478983370e222db44d48c7f156a201c7fa84c90bba17a413787b31f7e1cec5db86c9238246fc0cd816b1d790656002819516ad47de7708bb8832b2f7c0ca8c3f866e317c5508ab78bca3fd20cac26906a61f6c42e87d91faa00145b68c7f100e13243d98bb705d60652327c5870b1a193a080cc3f02022ada8b2cfb9189941e618b831914c91ef60cd918e832b066c0028ef704c23c4c8c7416b82d61ef40ca426f84de1a748b2879e962f0cdc0028b6d162e0c5c83c51f5862e0d428f9c31b0e4947c622e80f5061e13ba708c5a31c2147be228836908d92eee19c8341177547b6302914ea27b023c0ed417d800a29940be8ac48b170d0c0cd83410a2e444c2c582d282fb078c0be4c3f987e178c89e4c3f987e2ad287fc32b21fd47ae8cf8bb0a3d306443e851e78d2244da3e8c26d066242b43e882ba9faf008c00e8fd6a3cb3f7485651e386560c4a86dc2df21b547862bb86bc9e4f0b941a887dd0eea457c7938706a3bf) (ReplayFast.packedGroup 6 0x1bdc3818ceea2931be437b8ce4838f071c0e181cb19b6334c3818cd8a05b1c6c38c816f06be15ec2a9436f9a0233ec1d48c9281c30dbc20080e0948b10dc2f1902c87230e4452285eb14450e462f385e51449019e03384930721059619a831704da0d2c0b287d8a2730cdc27b91389e9f1304279910e8ed718843b54f4b888603342974d57866a14446d447b186421794816452f8a2213dc242424b81da00ec07e879504963fac3d8852f0301353e6a78d571ef60efc7cb4d4f9a9e35a41d48f889a9f0e941d98d4e9c87164c7214ed59e9e0e947a54ecb9daa0e947654c098a22149425291169437302450d84311445302621f84391811284e21e84431425448618b85e5224145068a08352a2730c6c8878549103e20a442e877b1d67041437a834e8e3f09c41748eb287fb130434f84fd0e1e11442869073103a207c10b885d08da1c7c1fe84d8a2571ddc411511f898a149a88cc22d0fc144361a3874ea1e30b948784193862e0b940c9510b8bea41da878cea11add436e30386af0e69435e1a08e3090c3143425e85228d4f3ee43538860a18b0cfc2a444998a2a1262861c11b2215426e281909aa0330bac80c50bd80be43c285cc339230117a617585e8a14f07cc8a6508f8066022a841c509223d0bee18e82fa8f3b0d5c3ce502d89ee40b2815c343218504461be8111005540a688c881a9d57143c7558522a04f352c1dc8d648c9f193c75a501586421c8a4abc4f509e6255a804c4bb097e26427faca85219229b25f8c10917e10c5606683149fcf14441a0910c9f63033485e4faf935a14922d3c5a70aa53e7e24184810d6a3e6602683849f1f0d043b54a178842285a0fac1f50bad3db67028e089e7b1e2c5cb4e099a9638246b24f278ae60fa2791c3270e693aae755881c9e2f143c7df4f158a1e0cdc6d44ee18a4e3a8620783528027008400980c49d3709d42b04e0f82de383a749c5090e6907de19b876a83170c940fb405583160152088c45902212f9e13a8be69c9b0f047be4e3d8c064402448c8910862222a713c3650a9e151437384a89c0b38147c183a91f29383e0b982209c1738146a58e09874e354a702c3b507823dda6f5c4f509e62f426e0c4f509e62bc24cdc4f709e6266a6dfc31b1b811fae3f58e8297e311745f84dbd89ea13cc50f428d864e1c542848313051a1cd24d5c1371355368621f84390982301a6c2c4f709e62fb26c0ce8503b5256627a84f312b131b625e84c118d935c619390cb0e691526287910c88471414211453b8a761522678c507084531ee3ad8e770a1213ba63cc16f02e2076a553c16f154d09ce138834505a10446139811097e309cc815429f8d6a0a7a5f3c6ad0ac12ee627b84f514490046008800f01a12ec610b846c96d33e647aa493b898a130449d4aa782e2075251acf911f360ed46ac4a178ae645da4d8c3450db647524d6c7a102c1243674281d884131444104816091eb1c5c1388e9a918712f42608be691830c6418d88c290731e9456348178f4a27ca090c503064a07dc0908f1709021ad441647cf89ee13d45eb47b7864a40348d383128e833fcc1a946938982131450b4689897a130451a464f84623c8a2c6c16f02ea1632309c31b229204122c6c5510a7e230224acf211b02080474344878a220cd4242c5250f42058a18ac33d21cd0aee75a82ab1c9d0ae626284c117890a0e27b84f509e630ca127c511066a42e211fc2a10d1a3a843a0422d8fae149a106c3190636272a0e6c50d092906b66f28d4101b636220cbca4d06422b920b2c33d02c906562198dae83270cdc7f38e3082fb153c29e86bc82d714046d8873082cb3f6c3e7879f02be08b415c41018de63cfa079c133034e0b5a016ce6902b900a6078831280130014004802d02d603cc19690b1203615c408080291bba473404b8d3d18ba184c06f9171027b107478e40298e2e035c1a38fd700521d3a080c0f321621a6c01691d700121b0c5ef8335174a47348ca80970c3d03ce016800902d61c5c8e69191012e0d1c69e81650ea21d3c7a0850b0a322e9408080c701e60c543688fe317e104060b59191068e05943a884db09c6377430980df0202317478e861922e2106c84d40f3835a093c75e8313056e395c03880f3027905960b281019e7e473462e8c7122b245c2032c00b0d8900b61548009239a0e8404b82eb1a7a3bdc8c8822b0336438c0ea8ebd0b7e01740c987bb05b20224003802d006236147118115032a45c4061818e8053093c189802923cd002600280092162406c2b8832d02d61c5c0328101068e40343a7823f06261a444bc9136820342c480d8571065a05ac38b826921fe05f4106810102961af43488313068a475c06b88f480cb0024858901b0ae2176434d86c30d1a1af4230810104d208ac0e682dd05d62f7c19a8ba506a6465413687db0fbe0c5c3e5877718ba436c3e8915f1542177403280ed0c9e065c0bc908301fd07360b5871700120cb4858901b0ae21a3435e810104d20d1c2ec8509022e05740558bdf15422d5c17283530fb61f7c3df878f225e46d40f08313036f0b2c0a84101822e05f2004c005001209840e64009801245e4134914b01ae2ec2004d1790012035c6f58e0f0df6380a004c005020206dc00441cd97be2a845ab833518ba2adc62f41b782d607340e781b705d60594115814b0506)) (q (ReplayFast.packedGroup 6 0xaa40cc87bb05b201c464e80070766343a038cd171a02071c0388ca5059e0e841d7836f105a3432038c04b02de01c404f800b005503be2458d0f076611941678035005e00c46528cfb193a32bc03880ee838b01e408680530966346a086c29b00a6139c185830f09d605bc0e2856f021a0b342db85970b720b4c23b84a90e2e10b42448b9317161b2c69144898e2e0b8c5e686cd1a4511f65928b7905c22cc223bc16f0ade043466b83b31a2a10b638a87170eb10b360b7856f021a071414d805300ce071c38d8719205a154c1668cf5006a323438c8717085a33146838e5d0f760b6484042cd859a0ea423b8cdf061e0c2c169871708fa1222246c6cd11fd122637d8cc688fb0ab448b86cb071d11de38c8717085b1b9409b86e6871f212472142cd8e321c5c6618593059a33f437286e709160aa46468e8f20ba43aa166ccc31cba1eec3fb82cd19f10a6e03c81c719260714644410d8e361c641b0918280f301e402987190e2a1c0c37f8d110af21adc1cf829b1a6d02361b08e10810b41fc837407980a601e4042808d0e061bfc688408d821a11f4046410d821a1c0c663410d876a017c816857f0e2e1c0c37c8cad1a2600c4044877f1fd6377c747838f05523ea2046c57b0e321c5435b408580a6071c3818c9080f315ec1af81c700a61c6c27684e709c205bc03c8c8f1c221be464a4079838e16ac0ee8079010a340c24486731a11021603c8053038e16ac0ee857b06be1c6c27684e709c205bc7088085091219cc8ac40858df2021203cc05300f2139c2bd816f06be138438d84ed1c221be48a68d1280f3014c0e385ab03ba01e48168067198a1be4683859d1a0a023441988371fd60b643898ca300e233fc1e4842d000e32ac64d80ef84260432046c08d213d01e68168647091201e468186491a0a167437c8d0680f340b42bd835f0e3613b427384e102de38442cf86f91a3a1924042405380ce071c6458cc108ee3384816848d19c616642cf81dd19ce33ac247902d0b3e33ac2cc8ce700f2014c1af816f092620cc41b8feb05b21c4c6508ce5079210b465480ef0056027c2c34493a05a166467385570b1d1236249848d19cd124e23b8ce1205a071c6458cc10b560ed40ee84930b1e20cc6ef8e4a8b1f427c67484890ce633ca2c3c0071931124e323848919d21924675859d229233ba23bc47719c6123467381c7191642f4672448d838a334a23bc71b0e3205bc1b0847719ce15bc8c144779982019c0e38c8b08ee33bc2c883610b560f040ee848d0b3e33ac3dc884d091f191c324848919d1123638d871902de154c0c4858e88ef1c6438b84a70b461b92033c1c706160c3c1688067038a11dc6458cc119ce32dc02e8587091a33bc2d4848f19c21bbc38c8717109a191c244884b092633a23dcc05d0ddf20dc16c82c6891f071c64581c519ce1c6438a86ef19da123c0c1839e8ddf1bf4672448f89ce05bc1af84e10e3613b42bd8e1119c643446548031091e33922d4c3c1076a338467185a3205912360e384771916330402e8cb700ce0714673904f0f760b6424685570de233b48688e631951163e38c87150de20e7c676448d80ce071423b8ce7038e322c133821519d212342abc3c919c912362ab8cc1196e413c7f588330d86161c2c785b3091a124e3248cea88ef019c23b8493038a12ce37d8d0e89271be423b44898e361c54244448d8e361c5c82d4489842a3f2a23bc067038a0c3c18582d1038e1c6438b8477091236b464a448986c21c6c27684e709c205bc2448cc91966333c02d85a31c2240b42bc8cc3199a0b1c663848d0f01122602e84890b46346c65e8e970f760b6424983c91a250b1e1e082c6891301741b0871b0e321c5c0b7902d0aa615e424485a909661bba2d4c6ff1a4112ce38c84e70e2e13ac37384ac8913122467d8d19006a02243c08d0f091b408c83d4489891233ec1df8d0e89130f241e08cf888ef019c0e2830f06160b440e3848d205a323423b87190e2e12243738c94891316a424484b28b531c6438b86e71979122615585a909123a5c68045a98e321c5c3dc87bb1ea60b648288089091600d43778cfc89671c6438b86e7199d12360e3847700ce07142bf848d1992321c6598cc5076a16a4259877e8b530ed40038089192e00c41098ca721a21bfc66644b39bbe36e4663448d838e11dc03381c5091a167468d8c95197a341c1da8e970f760b64249c00701121bfc64f80311a42084c8688cb0891b019c0e2830f06160b442d484e709d612ac38b86e8811b0f2467f4067861e0c2c16881c709ce13ac0b781dd0ade4374246857f0b6e16542cc84b300ce32546778ccf197a341c3f38d1280cf11dc185830f05a2334c66b83110616095c38b80671966332c1578493104a2ed43108bb280cf02343dd87f700ce32d2412cacf0d962b52246c16f061e0c2c16881c703ba15bc86e871b0e3240b424685528b1f330465b8ce3104a33ba246c361061e0c2c168848d1916330465b8ce519c6457c670448d89ce13ac1b084b30b1e32cc6628cc7199e123415789088b1f0d8464684e709d612cc8b58cbd1976163c65c516b86c21c5c155891712121b2c64a8d0719fa344c8afc035091d32366468c9119fe0ea467c4c8da2be32341d98cf4a2bf0e941df8c8ea1bb1c6c38c84e70e2e165c86e86eea2b333cc37c8d22a29b) (ReplayFast.packedGroup 6 0x7c4a5454586c60d7c2178cf100c618142ec842f007e005c4c68987188221b442e84f70e4a0c8445c44b3866a25821eec3dd09663f1c37a8f6689671bc437f8f7287bb3dc47e886f91f8905fe6b68f808113130429340638a96151431d80630e8a070c3b040638a96151431f89790e2e19b41af8365089a112c8d085190966426c1678e0300c6025c0bf40638cda0d847cb806306be3e2400f854b0a8a0f746b4803501121dfc7948e59048a3b7a167c4c1059d19b62d9801f127116ce1b0835f0b65189e80381628bdb163c4bc45b3812e0f822d4c31b20e9169e18d8db68b270b7c18b91e50f49163e00b89810886225a2abc4f70aad161e2258fa48aff15fc451843f128915fe221843d1115124e50d843714250ed61da8d4882fb1484012c8031045005e24987572036180c19686430a12005c01280c502ba04540be4493892613dc4c3449389261c5c8d085190afd15ee25e86ba89272554249857a8aff24944c38973066a15fc430457b924a261c18d857a8aff0c6c40f882910ba1dec8838105100e46ac1a7896f0d3623b448182dd0e9115ee49288970adf10e46ab43ab868e0eaa2abc31b1aad153e207834e8a7b0b8c1a944ed8c02406a25bc99305a1124e27b84f512d112267ed8fb088ef058c06688d48747045c1d1442da16219cc39a43b18d463ff20e4c32b1b3d05f6858817d022e072201fc505007d0eb608b85d2875718d412d43a78c06448a1d2cff321c90e8e1af83650d910e6e196815c86e70c9c15042cd8ebe0022162c26d05c21b4415e42bb86363cd20e9c31f0f223ee20e4c35f06ca140424041c38e2a14247ff41b9866e15220c0c99506c20d941678e27026e12aa0a6c81f10ba3ee20a3c4390a49035609185288103129428f403f86c60d7c852401f803e03541d58081028e00fc1af82cd03a23bea0a3c01f01aa0ec4040818106be051c249867d1dfd051e0c08677092503561af808106c2070c7a1801f059a051c0a681b9098a130c06a41c386be02041b081c31ef21c0c00f41c381020b341b0835f03a23be2040c01f074a0edc1b980810302007c1de83a507420d8478586770899020600f83b7077a0e940c082cd07420d840e880811f250606166814f003e06040e1801f059a0d841af81c91ef6050c0a48e2d08ce131406a41c986c20d7c1d283b11f16050c0a481bf1cca38a41cd8eca83870d841af8ed48373007c245835f06ca1b2423b4181803e122c166835f06ca11dc0a486c881ab0d841af89950392267a01fc36106be00fc7bc83c31ee900fe1d883ab1efd007e166835f0386007c1d681d10745007e166801f03a606fc0e881c31dd63ad401f87ab1fd63a3c0a182ba807f0d7c166801f03a23bf40e58e87007e1224790855f03a63bac06a853d0a9e1eb431381811c363c9413e901b022e1afa06ac01f0742151429e86770b85007e249801f01aa19f478f40d59f6e007e0e183a706be0b34249801f1bde3bf40dc866904ca3b241628f86803f124c00f81c306be009406a8265085a009400f80d504ca3c7a244c489092619d43368f1e8967007c01280d289270e84226448983860e841af83a71dfa19d422641c386c20b340e18ecf03723c220e1c361059a070c0a78f4c83870d840e18e99059a3c240e88f95028605247338e2b1d2e3fb46e441c386c20b340e18f08885b0e9c77e43a39e220e8c77e43ad875a3df41d38f9a875b0eb41d18f82859b0d7c1b0842d08ca0b34244835f06c210b4232853d0a8a0e842e144898cee353a232ce0507660f241df8f78885b0b3423284930cee10b4244449386be0d846a7448f8a3213ba216c36106be10b41d4c3a507623532166c2cd075112261b0835f1c1111961af83610742151429e84651c16170c6b244658a7a15141d0836108ca0e941de85c31aa911de804899f096e2652235c13f095511961d0835f1a961134166442d9a8e0ebe1de8d5487530d841af83a91a96354c1d18d5887530d841af83a9075e0eec7bb43a986c20d7c7be83a91f210e7e28883391f5d0dce166836106be3dd41de8f9303a23c1a166c2cd06c20d7c1b9438f878226ca1b9c3731a8e0eac6a44373876e0e946a842cd877e0b321b8c2e913550dbe19e8f4a8617098c82442cf897a2642166c36106be0f141d98f74858b08c446a429b88d60dca041c0db01050a562ad85b2839311546ba8df0838f3aa433e8e86838b1acc38f410d8642179427b872481df00fc1b8409f89561ba203cc64b0bd9019e2d282c50dcd014e033809f00a606c40d781b502de01e42bc8cdb19a61bfc66e409f80a606bc66b40798e361c641b085a680cf014c0d781c71912014c0d781b519b6014c033902d0b4a01e438186f91a2501e602981b1035e334a033c07900a606bc04f8cdd00be1c6438a8579058e1e0481186b708c2019a04fc053035e335203cc053035e335402981b1217a1bfc67240718e321c5c6d640678ab20f04837405380ce014c0e087190e2a01e40388cdc80f31bf466c4071852a0e7a033c0530392070466d4053821a01e402980670e361c6438b816f00e2027c1b085530af2346407784a70dc903be37a8d1a813f043403c8071205a33240e38d0106de071438c87170dca1b9c24582a9071d01c614d8079021a332402e81c703ba019c38b857f0a8a14dc0e285a30b3a340468b80ef0dd2))) (q (q (ReplayFast.packedGroup 6 0x1b9417f83450d860a74156889d003a008c0688345065e25843ec8fd5222e237c47c80cd05ca373a156c877115621ec18c911706aa46ea034c1430b5605c4034888110ee222419882e30632227c2628ec31cb60adc156406980d222dc45982e3117e131421f8f510cee3d8a034c143029201a20f2c1fb0f3d01a603488fd1216245c19a84c522322582034c3190a8e05c400a81670aa205bc011833105c60aac70b8e47070e33447408eaf19a61bac076803b05621f643cf81e303ca07ec0fe80691afa3bbc773815b018a105c3fa47c9954e050c2a3816f029215440ba885511f61f247eb82ff068e0a7437389331286238a3e4c8fb119a22140b8801d0046034406687c890ab2214553814302e205d40b784b705ae444c1a286c3119a03346988932873714241cd42ad855a0d3a385c70b11fe2152156ce790e150aae4a282ab055a391a155c2b705563aba4a2cef5055639524a1c6cd05c23bd249ec4c5219124e6223916e8b1b0a7408d858c926b1cec32585248403360c1008e88924b249447b86a313312496350869f11dd245e47e843f1215242647986a1135d219e45386a110f5218e306832b1c1d1f0643188670f821dec89782f70699240e45080cd11b523fe3bd90e4874f098c1d348ed8e2a0cb480646e58a8e05c42a8817505a20b5c1a286e491cb2394350894691ab151c00e9041095d22e63af90249147144428b8c60913b1b0c0b88175211604dc4628ecd1bae22ba44bc5ef112e1d4c26d84e5204a0c0c2eb489785fe0c2481284df0bad036632e80d891231b7c0cc4181868607ac12d8329062609dc13c8181017202fc015488b8c6a1d52436c6b32065212e50a843d887e10f4517484983363ada419ca430d9a27f21c8c391138227242f189ca8b2b174c0ae85090c1d0f7e1d48d468107120c041859507bd209625c8d26901709c47e6480384e20ba415048018c1a453a26bc40909ae11ba3f8c3350fe23ec23fbc1f322151f9e284810702b91eee35991ad22011ee625d843f0a4d15be27a856e8f6f1f7c1a9447389860da427c84728f5b13047e047ab8a1a1e423a6c6df0db2120a34ac5111f6111c618d91ae852f12d4228852104370a5c238418183d609548058181043d066628c874c80bb00cc02e8dd103310846108821b062516762cb869509050aae15782ab1d750ab672a82ad1c6d159e004889e812b0254048802a8803167481285cb091903be2b384011c3203ba041c5cb0b3e120a017c059005e020a3c8c4f30a45156628889ad0a41101e2ac85810c92101c80e4781809a285c1c485770e6904462e680a307f1005e00b81108eff005c6b84773802e1eda0b5c01702d51d6600b91368e93005c6ec471b802e4692389c01723451a9e00b8ea48cf7005c89a465d802e45822fec0171f8517b600b90828b1f005c87d457f802e43322bac0170bf9154e00b90ca83db005c0f644e7802e38fa270c0171b61123600b87728907005c2a9402b802e00aa23bc5c30cf60752202c06f1c25100e22884fb0d4d10060198cbe813f0b7c856407189ce1c5c2758071013d0e8e38c84e10e2a13ac35c86190aee12021b2c619058612021b0c15d0902120c0268577082a0e121afc4431b510b3e18683030539070e50b91e10e69060600b857521d100fe5e98c431696064c61b401f803e00fc6c984011b1d00fe20284071ef9007e7ce8d9708063e1200bc897124a0cd44bc8511003e00fc2c78527103a3f6c0b180c7030222e400b8477068e40da0c0c979003e00fc2c7852710521dec259892480c70cd4104403f92f200fc1d182ce807f25e4492836506c2007c28c84ab024614a47ed881d0a220d7c58b81c3133617b4292401f92f20d7c0c08063007e007c2608b17127900fe01f8181131a1b0c2bf801f091915fe0318361026e12ba1f1c2e920a5018e38983e3007e12f44bc403f931a25e449285111f7e21c43eb8181066e152429384f7085e018c2bf803f130d0f8e4c68979124a14447df88710fae06044a184c50a4e10fc44e4181830219741f14713931a1b2c4b9465d830225e4492898d0a220d8421784470eb2149440e8fd50cb625cc4928979131a16ce2888712830325e41af83650cba13dc27a84f30e363f6c40e85b30e9210bc28d85272136060238dc9790cba2494294875909ee1d7c4c6851106c216cc217871b0fb21f847ea865b0fae3c5c293849112e51d664bc835f06ca426c4ac471b930e43fc38d88b88e931d7c492898d12f214441b0865b0fb2255425988b921fe261a32ec979124a263428885b3085e149440e8fdb1faa19744bc835f06ca1d2484d82ce8e9324944c689790a2216cc2178525103a3f6c7ea8f170a521d7c1b090f51f2d1d1618b8db68e37249419b89608e271b2c7df46ff90162002378c4431dc11bbe22191188d931b0c7fd45a789ee169a35fc8191c7a1d7a35bc4430a4d196e7ed8fd50cb519b618d86ba8cbb0d8432dcfbf0d860354257463b8a1e3eb22a5c33f0ed515162878146810302043c543e386c20d7c2e0809707c50d8e06390c0802f25e41af83652136151400b83630c3625647c74545912e0d8c21c895480c7224421c843f1269005e031801713190d8e2a2806306c60d7c2a58cf10cb2197478e454b80c6151422380630cca196c80d80170c36152c31d801f129d18ee27b8f8e8a97) (ReplayFast.packedGroup 6 0x13d406881e512a10806288852510521dec40e8da906a60c5c47c911111c1008e06881e5065e0054195817302de0d241008603044e02ac0a9802305e6236446688cf1142231a179c2f30676246c2cac4391111009e21c80268677144444487f1062e2312179c8f3125a22cc4da4201802a15342a3853f0aa222bc10088d9136a0bcc8d4420181a2079444c82ab0736045c08a89570402033424342ab913202ac0a980231112080646788db118e144427a81fb862e0d7a011c2e910490056068832b0e2a079400a90b12036180c0118566804f0c5c6d4402382e605d41898347068a153429f8551004e1af408b8022804f153429f81150047165400ec0ab11010056068832b03ca05cc38a817506260d1c1a2875703f602ac0a9801505da209200ac54d0a8e14fc00a801d004e1544011888112ba23cc49688d92352475c21d8317019a1de46ff41fb81a207940b9832b23be05bc113839b0bb205240a5811518f216ac22589210f920d4c3ef877703f6378c32a890283f715342a3853f0aa2226476391a883cb0cac0b9816f0c1a030c11340d181a2005401181e5018a0564476820104d2190c33c87570c020cbc0a9815b0a8e05c400e834905d622dc63c81fb0286025c37282d7208237c444e86c30a160aac3ec896112410aae7ea87391311080600a802303ca23b419780c502a605640558343068e0994490820105ba0d4c19d82cc840324840b8816f116e1ccc100807f06a2076c3ef85ab05560b343bb85d912fa223432a4733924208041a887df0f1e03a4446897486771f647ea89890f16240217ec3190fe10aae3af8732850f052c24041fb8a7e154435e832d0e6907963c6853f0aa20cb41cd8117022a079435e8dd483cb25d446a839b022a045c09f814b01ee23b4197817102de239c14381fb116a249c471892f0a2224cc279831d04da110c3888c09073e149415b82af103a35ec0f28e7c850f0d1c3a18269055507ee197820106a21f6c3ec81fb0a220cbc1af897c83f71f2c7ea8fdb040205c426784f31176267447791110a520cec88b828705fa0adc0fd8d7a91cf23b419788df04020d443f087d711ce0d143af48e7974e2414221808891bf0cbc47d8343068a22ba46ac39b022a045c196878d0a0a235439848d78a223f8a46ac53f0aa21af23c6c8bf01a20e6c0a58117022a1e3463c442d865a1424216478d865a14242a6853f0aa21e3435e8734918b23cc21c88e688f7144423d48bf82920e6a45bc17502de412a459c31722f922c619b833311bd188649788cd0c4224ca3b5c4430ed522be4668885125e0bcc49948a1862e15ba446c44312f9220644685111132220444248998872110c4b2488d911a23344448884911b1444440888911b6233c44c88c891032284440888d11330b8c750911a91131a54066900690f303348c5485589ee11c2424c4b5041120960ba816f06460a7206ac0d509591f2617282e311c11eb617388488b1b05d40b7858c8e571f647ed8fd5045d1c2e16f87078636455c39146ed89ee0e9618d82e5074a201a375c4f70c22193e40888608c2313dc08243878a2212da13fc12b104908be8799065211101a603482ed01a208bc034887b0a7e00542a8802305d605140a588810d721af41d1832d0a120b140ae889904fe0312117c22f01a201a416e817102de0bb40a5814f03b20cd41c390b111da0cb428488770e6a05742ec866b01561d7c148834710f112de2608790870f08041a787db10f6227c453885d21250a1627b8522845f03444424201862e0c6445841558a1e1cea068c06905da0342080d0bb085103be27b861281a301a410082dd02e205cc06888b5116622c445f83310a220c5c1a787f10fb222bc7ed8fd502c61e2c06388c5068e0952068c06905ba034410081450296053c0b8816f03b203bc1a987dd0eea1f647ed83190b5625d40808155045e1bcc26083871d160a1471043878a8e154437586e70e86459c4768924850b00ec142810311c20494294422f82e205bc3858e4f1c363a1c75a82b7050a23820aaceb91ca6387c7928d3b0e0e0adc24884c50dd9040673b85ab05ba14fc00a855100461a6c35c86bd0e561c1c38688ed065a1b0c26284bd02ba031413f893f0b8240fc34a8e610ebe138c24f88d681df03bc858810122ce249479f41018a8e15443758f2902023d02077c5470a7e00542a880230d721af4476832d0a12406c230832f02ba17641c380ab018a1f6c32184210f7e170c10283a11a7a395c0778f0481a301a4100814b0a7e00542a8802311c623ec49682c5125203440aa86b90d7a0cb4284901b162e417c0ae4155a2ce42c476d87ad124d034610088fb00d2238c1628929125a05c40b7814f03b2052c0a2853f002a15440118e7702aa0bfc068850902ba031413f86bd124e1a8c117427f8a8e154458b845506ea107c46a85190dcd08be8b3892709823c92068c92d11c614fc0b8801d0aa2008c49886b90eb61d8435091670e8e0d1c2e0893b119a03443278e0082ab238c29f855111da24c435c86a11fae0554466420185d601a20aac70f11da0c742a6853f02e205cc0ba816f03c63ae47448cdd062605640aa8201096e387c6e686110cb209fc42d8f39045e1e7a25bc2011e650ab60668dda80d3151c29f817102ea05bc8e18aa7029220ec0a180970f9201a425b82d72226)) (q (ReplayFast.packedGroup 6 0x5f408b877f06ae0d741ad852119ee3c3a0bec4f506ae0d6c0be839a8ebb26143b589770a1a1d723b5c4f709fa257a3aec70f0ed50d661ac89770a1a2614289c35b06ba1c3c27b8769103e0a121acc97706b2248a24bc38d0a450d66289835913160cb4399897e86b31434196850706ba0d643ae811702ba02ac44a84430de2149c16e881d104620343c784971ce603a23aec96d0a1a0d5c1ae84f3096e1d7437ac2f9103e1bd45d842f986ba0d6c29182f9103a0bd426c464f89ee193c40342f986ba0d6c2a782f91eb11e0631a91d08eff0cb428487810736014475183890ae602123b5c35d06b63d620bec0ab02fa10223aec35d06b2073481087aa8dff102437f846e8eb31acc73f44918922445a3a6d04109550aee35082e509fa0aea3a4c7d9238d1bee1be90d28a270cdc1ae83590a261b2c3c38e308d1709c4174908a8cdf0c6c872465d8da20ce409587ee8c970c6c19a8eb28c7b033458145a38b46101231dc0051415083e10780c48c571e3c3db4621800a2902307c1eb060209dc11088b3009600aa1b9c27106e513fe3d08d6e88af180c3ab901a87670d0c71a401d86ea13fc08b909b003a1ff422c8457076602ec04a85b507d117f6130852a8bdb13dc696878a8bcb0cdc18d913909ee0d3c37d870110de3c5a2e2c5110a49163e27a85448b1b0c6478a457f860e403a2bac7e10fae1f647ea83370a1e13dc49a885482cf178c0b345678b2e170a2aec5710b9a040a00ac0150f91154e00a884681b3005406c4095802a02522a8c0150e99020e00a8082880300542004181802a060200bc015002d153600a877e82d700540b5408d802a02322a3c0150eb114fe00a87488a5b005432e44e1802a2262246c0150bf9120e00a85ec88e300542c74469802a15fa1d9c0150ae90cfe00a855282e700544134171802a13820b7c0150919040e00a84828057005401540698a5a1cc200ec3b309d240fa00ac01d0aa205bc2388173002a05140a582ed11aa44fc79f8e231d1a395c79484690076040a00ac173003a01a40b8816f03aa0524412853f002a0cfc43d453f803a01a40b8816f03aa0524412809702e614fc2a886b91e7e3ca448484c511c911c600e817102de472c8e14173803a01a419481731cee40320b9c01d02de05cc034821f0156383c0b88471029e0bac0ec866b0ebe1d841a3801510c6220444f4471803a151c29f817102de075c335883a867f00740b78ef70c56388a179c4f5062e3c52118c6790cde406a0f2c4f5073d05fe7c0817f1f560f046b1416789fa11c200ec01d04ca059c46a898282cf2484118801d0456059c38b834711a225f417988770bca0792179c4430aad059e18d84f7066a059c45589b90a220d7a0b3c31b06a21f647ea84f708e2184c2ae81670a1e3c5439d8f170b8a192c2c4868b10ea1ed2118c56711aa1d820f2c885066a238200ec01d03ca23f446a823111f6244c48888c9121e36cc3ec890b1faa18ea118c8d511fa00743ae856704620bcc45388dd137617fc4db42f391620c6c1a887d91faa1e2c4c4423191fa00744998231125e2214466833f09ee1daa118c8d51261007647e81e5118223542a6853f0462452c3b0860f003a159a118c8c10e2e234419785510a7e15342a38c3f03ca23f446a817104621d0c31e858d113e2364496890b11e6033416f8dc305e637a22c6c6210b1918f608a88248c4318842ab888d112508c6460871711a20cbc47e81e511aa159c11880c314aa238c2ec858d10aa1886497888506de23322c6c511114e24c446e88f70557033463f42318a9a14fc307801d803a238a0f2c8c103ca23442a6854711fa0ca446f863d11aa1d7468f86210652237c458875d0ace15342a3853f0aa230fc11841e591820ca446f82a911fa235419791df0eba07942b3823185d615342a3832911be18f42c6823110ce24941d68503022e0aac0ae42318a7e154435c81711ee23b8c7068fcf04620b9446348df8e2e0d1480641e583ca237c38b88d091fb099c46048d186524032460c92111aa23044ba88930a221fc446848f98a221fc246dcfd51fb6145c46d816091df110c3d848ed887e447a473c86f21ad1636192858c91c705cc0b78329044d238642a889e91b73c6c88b48d5802a224a467c1851a49231628287348d0b1a142e58686917703b40308762916f09dc7ec410381da040a45ac51908aa107c58b48b384c6402a042c32d1d2500d601a808481370efc04d489785ca153a3e8c519112d0ee618b87d0876713fc49c421180a6084213fc33904fd0a6e01e829a87530ecc1d4438f87720e3a44bc13723b119ee2df867a8b3b1d5c44b417582ea1672445c3471115071619381c4915f141486d44178ad63b42188c3090621044620b8110913b17e48ad461f85c6187a44cc71523351f4616f87d085230ccc148467b85da4232188c3110cf5211e28c849f0fee1d323e4c5190e9a1d423c6c11707351de63af901a894b35bc25290d68e671d5c321472b83d647b22a7c54f0a451b9638a91e28bbb0d1c189458d85da16321d3c72b21c90cee7ee852885e70d4c3ec8fdb2316057c28882b71215080616f826d0bb90796457833d1199034619583a6802b005447640238a1e211a00ac32f00460d0c4ba892101a207940b7832b074e226400a851105e614941008829022a20943bd914485e7) (q (ReplayFast.packedGroup 6 0xcb40468bdd0ebe406c2fb840d09e613d461e8c2d022e20640b5839b1692086418b82e5033e0e9a206ca2b0eda02340118bdd1d3e1d7c80d83350a221c54292840d103a20a408a87e91fb61dec1cd86e902c20d4c10c8f41055e2e8a206ca2b066a14441af831716a9008e046876d1456008c2ef8269100a142422184e3081a1d7c858901b1e3a15c4208841d0736045c08a86bd0a36372a2efcc5714561db474f808d0046138c2068a550bbe2bfa271c511004613d488d88231052121c3af87770ef6033480d8353162a176460486f90ca9103661e85ff15e502365158e9f17ba1db4515840d10ee315c284832d066a144443d8a9f063212cc6ab8fe30fb21f8427980c71fb61f5c62581610d6e045c4578123098a0e6c606810f226640fc07a80c10d52138c27481510a8e127c7b087f7011a01f243dc87b184521f62cb83e490f7144419a856f05ee446c18b881d1052298c7ed877b02c20d4c09182dd05c629d4139c19b04e521de515840d17ba2a7c412831911ad20165588b130f870c6447c4779890e355c066831914a5116654a82fd15e510363b6840d0b122f745158c570e2a308c288856f22360c5c4148b550ef61fa41a982e3174510365ee876d145620942068b130a22121c3f8918b09e60c5c16e8c690f762daa206ca2b0eda20941968511081a121c7f18c2309e60c5c1d68a5516bd103628884f50ade446c2438317105203343bd8ac306a6045416e82e3159e23d40c182ce801b04b47a9800c821f116408742f78632110c27a80b10bce1de488d84d3081a20143bd87c305ed1de618c881f10521efc3bd82f7840e0bdc4b0402397e62fdc2218adf004617643bc42078162179c103487585ba414a437cc3911422daa3c3c6090bee040a2efcc5b16aa143c18b87868b5f16bc2ef865490db2fdc3668b8090cf31f43668bb2907b20f455948558b621d9a0a3c6951fb6207428884f5028d1db662c8c5517ba28ac19a831b10aa03bc2ec869b0eda155c217843f181a44ec34f8c4a90c71bb45a44847891a01cc45940938b7a099404990e28ffb0cdc3fe476d8ade308a29ac76d0a690c2e31a834704c607ac039830a902313dc2928811103520f63668a748efb14443be86948e333f548448c5a893b1c6424e483b83d609848a748278bb20a423eac83d0fa9005e00b88ba8ecf005c3b3400d802e00323b8c0170ee11d8e00b87628fab005c3ea4535802e14d23b6c0170ed91d9600b8764904b033457f48018c0a030c588472b84c61caa3fec33316291fbe21c8c228fa714942878c5a8f93236c3ec47b7863623e2307c48d0c1d1ed6055839a8f0f0cdc7e98fac8e9334ac40884b68e7311c412d469d8fb2207442d834f050a1c04308458b84e20b9c2c5458983d609844004575802e145c1a0831706a21f647ea873b0e72162407788550aea1a7435287d2821f043c81f472d8aea36fa0e4c7570391005628c82ff0ea6436400a47078a0205c439646f384f2151a2b0c5010e621cb418086070bea14b406c85610a8d18b622d91b889c31c5c3a982ff09c213bc2e690248b3b18b42ce447f82e211fa2eac6e3111517463798722802f005c4bb4521814600aa26cc7610011125e05580f7073510062bb83e48127024c2f4808f00550e06800820082fb03041ad401782fa005c260896c86bb154400a8199068e167c31f435b865a0e6c3f38113005501461968051070214841cd4359826a03041abc13f07350aae1cd81150d7a181c2bb842a81eb024445f80c18176030401540b38e7e1002053c56b0ad2021200bc359130a05f41ac80b30eba005c2628117162e0e6c05580a712a60dd449b40a78a1e1c441ae835b09ea029c26c88870e9221f200bc017016712f44b840a786ae0d6c27a8439081200942924017814e2c5c1be8503022e449c00b8123026a04c409b802b016625ac48a84f5092e0e7a059c455022e140c38b851909de028c1cd8984814f131458b91670aee045c4a4894d07361dac7cc401793162c5c1be8503022e449c28891670aee115438b851908ea415c6f885a30aa20e540a885d107ee175400b80b3014e03d41839097124623ac44a82ab11a51bd635087068a270b8c38343598a221c3c27b835b06ba13643ec914312450076223801c82fb0d644bb817d2272248a17cc5031fc9014602890551ed202120bec92312ee0d64388817d066e1bd428982f9022e25b2289c89b131e144c27a895b075a22f418c83510fc21f5c29386b7085e10fc4d0801d12810be64c2896d0a121d743c3850f05f213d4475831721ca1f843eb852712a62254893843f126d1e1e4b6875d05ca23aa37ac50f06ae0d7427987910dea06e2290ca1701090d661ac8976892f10e445643598a4213cc4b684970a4213c427a8359130a1e1c48e896b0f42259c436888f11d20b9437847a18eae406c85885ef02e21e3631888908f0f125c1ac898513161dae38a88b50f19148629089228ebb1424436452186ba0d6c28885211eb1125e0be8359134a268c196892b11361d743b582e5092e23c23b5c51105f1125e196835706ba0b74171890704e2071408a82a1131e1a6c28884968ebb13d4279895b131e1ccc4d086f105c60b9448381c511e10d661ac89768a430bd435d451386ba0d6c2888f5886b31444289417d92ee0d644a98359112a14343ae843909ea) (ReplayFast.packedGroup 6 0x14c3fa826104a221a40c0830704ae06d41ee4251830a098408185f9229d087e10f80d6848f1cac06b42118eb61a4c0eec61902eb38ec7e040298ba604fc52a80c7004e0ca48a583ad029212bc06b81eb10ee014c130914f0bf205d41238251005105d613081850a2207740ba82111d9a0cbc2f6919d103a12da43bc0c30652087e0f58261043d109622684251da610a243ac4430872309a1dac4c116150a3e029828e871f42dc1c783b51ee921ae21f8c1490cf10e4615479388b612b237cc5270f2603a234cc42f07d119866b18dfd01b636522cac1ed10d50e8e21f8439180908ce021839a8303116c34c4021804211743304027804e29541d1818109ee13d43f7875d189106060138a5517e204540c084550a06047c0c58f9f017202543e190e083030e8c5f282330746314c0c08b068b1f130461a43a3804e29541d184f709ea163c3ae8c288b1f009c52a83a30a8b13d4250c4f318410e8e0138bf1022a29541d184550a06047c8b3818b1f3e1ab405c809500561f0c778839502a21b0c1748d8d00fa031c69844118f162df21d1c2330a1e009c52a8875103a3f6c7ea86950f162b2c12ec27105d2465a119c02717e205060f58261200a0504119886683ef04dc1f1414185da09840c1808f04b9009e0a0802709ea07dc1d68c2a83ef13cc27b84c90fde31dc5f78b67062e1fc42c48b0e804f05040fb83ad17ca144419a8c2b004e2d720fbc14103ed0abe5ba887b16ed07de5f28511066a21da0c0c4c108210506194850f030207dc27884f5055e0eb408b916702ba0e8c0a08b45062e1fc45774141962e0eb408f91670aee0e1405c87c3022e0ca40f58b450a1e0c5c17291c71fee1f6430d8fdb1faa196c879878b07a6031c5ca814102a10abe0fb84f309ee0604157850f112a2d4c18b84878fe22bf2157c4f509e6143c5a38283062e471c3f887d915e23f544408f3c83ef060419486f9162e140c1d6811722ce05741d180ab03ee0abc560859516890abe2878317238e1fc43f08aef0fae15120fbc11f0aee0e1422a850f065207ac1578b45087215140fb8487103a20a430d80c71faa447432d877b09420f3c3148899028236aa157c1eb08aa0cdc287831705ca471c376835f1fee1f643f082af0c36447432d87d70d5213941c9858f0206309c2f785d68df3060419b850f1136224c4508ac10df22d4a450c31705ca1fc42a7889f89822bf244dc3370a1e21d440e881f10523f6c7ea885d0ef61a5488b864b1132226c44091c71581226e8fa8b5a91330cdc8fa878b16511f0e09a87c2912b1624628489384561cac2c483370a1e224c5ad81fb18c5224e19b850f06360d7c5ac897b0ae922362218b4c855f0cdc287835f03d630a4631854504c62074414882f1fb63f543bd83430a52445c1a782af175121ee18d835e83030ca44468b170a060eb408b811f22ce0d9c2bb815d0d360e8c1c280ab030213d45e741818ffa143c43d8525179e207440f8fdb1faa1ffc34a90f3222e1e2c2058adb018e1b0c5be85d91de2060480d82630ebd2236446888f89e62f6a446c3410a1e221429190e70a92207c066885d166a2b6c366880716fa22045f1488782ba023605c808c910b13045ed4881865207ac1a1849d11021d7c858901b0c121af2440c60301a202142bc86bc90fb180c459487b8a1e149459a887b17c50d6e054835a90f7207c18f8e388fdf13cc3f7487798a62d74260874490eb163c291886f89823082433c0b90055211e5eb8bd11f722cca41ed0b1010a180c3af4825a1922e12402c1eb04c6087a3fec439179d1fbe27a8c348fa7098c0f58519068e18d444586d90dbe211a3e1c13100551de62178493012a0e541f046e790fa1b9a2f6ca3d147627a42f689fa8e6f13045f647198d36375237cc0cd0bc3130487342cf859e381c15144e381ae037222cc52d21f910360cd82eb23a9086626186a30e19008e0118c54804b00942054023881a08645ee80230eda11642718337065a1ccc3008085153e25843ec87e11fb63f5438c87d71e2e1e2c30d8f4f0d861fdc87985291746312c0638123230e05c2271c32d0e66316a22cc76d0432008c1968733081a18045ee8a2b0ffa116428784e3104a44048c582e516a9177e2608aa489c7138c2798c4a89c7143c54f8c4b063213046db4459865a1ccc3fe8b15156625843ec8fdb0d291036011821917ba10345154411819a093a206c72b075a209462584f30982093a10ccbdd081a104451584590bbe1fbc28787370a4a163440e882904323f6c7ea877b0a523c5c1a981230d8621d441e44598a1e116427a84390ef110465ee840d00461db4301832b1456104413188b314561fbc2ef81eb0e6e1f4c0fb881d0c363f5403983430f162e8a208c50f0fde209424384f505e62bcc71e87f1062e2d22206cbdd004610343b68a2b0822316c3f787572142142c27185df89ea308a271c3351b520c6454f4411882210e427144118822138e54a87c315e5104627a8778881b1db422b8c5a85e713cc27a8c2c84332a541798a62811b02fc015402398aa315c51580230eda02342218bdd0ebe406c2ec833518b62a7c4b087d90fbe1f847ea87770fae3c5c32a86f70d6d05ee2f0817b0409008e011808d0eda1c545158589043231f461c858f103a3f5488b840d0fd2219a206c86f17e508663b680230b12)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13bc22d86e30e8609ec1058f1083df115c28c839b029207bc14684ad08b60aac225887522510aae1558e7e851b0e6c0a5814903de06b411b85090a320ca437186d90dbe1544078878702de029c04287430af205cc37282cb03d63a1425583e505560e8c2248a3508f907be1cd84570a3243e406b81eb0b121b9422588751e2211e405780f10ea9025600d850902ea04d408a80270a32006425690bb095e116c1cb806f0f0e15340a8901b03de0a343a385d6803314240ba813500322fc408a851906521b6436f80b30f0e153480d81ef0e86175c14684e902a212ac04a86628427084c04542cb8aa2029c0ed42378bee1e24042406d898230c200dc0270a320ca400d8503023e0eb458b811722ce01c41bd815d01721f0c82b8df11da20e540ba401b804e0ca4036801b046e1f4c141888509ca094e288852504a310e44374237803601b401385070186174c302813f022a044c0838149048e069411b8251098a146412980dd0852199c27480af09560e5423e42538a32111c33280af08f90946395888506a61f6426a87da846f006c01382470ba6044c0618107034a052408a813f2296181428385191b6a08dc128842f087e10a423e84e921ed094606182510cc219a44d342518186146488287528303130456e401b804e1d846da806d0a321c5c1948181089609440f58347213218dc31c83130ea2154412982cb0d8a006c22e84ab2082233c2df80971e4d094e01385190ec201b46da818104a20d1c3a890990c6e15442258283110a045420082dd08d6421c129440186a61f843eb88750b89094622588850ec2094478e82490c323ecc38086191f663d6c0e786fd1f550926176916d232e40f418385390ea215943a941818a320ca428380c30ba629540898107027e06041a390990c6e20ec3a8860b0aa106066da85190e2e035c0d28249061206043a58ef1217610920c0c89d033222442a886d90302061411342498ea21d4c07889a8846f08dc87c80d71dee09243a9406d804e0ca420087d3084e10ac141806d09cb207440f84d59fb6217434a8b05220e2bf2235c43905c62e52215c28300da20747ed869515b5109e20080c30ba6091c0a4826709a9100601387610802109a128c44308720942213c8750b0d100628c80c30ba605246cd8d6901b6380c79484792132035a151d16d232e025c81e856b080104ee09d81390055094662287b715ed01b62888522805b3b6c59f869f166d00a6221843917a9009e0148027146500a60138029005a0944036883d0d521d7408f83370a1e045c038839b01721f0c1518f170e761b0c30d90bb095e0e4c0b88787228d0a8e151887287e713d450e406d804e0d240364379898227ea1a4c4c114510be62608a1e80db009c014825100da36f4887882905471dec8e389e680db094401380291b7a06e4016850902ea04d408a86c30d9a0a8c17482d700da0542151c02713f109460138a0683bb0cdc40e87e3105101d6046822480cf28245078fb913c500b6014802d0546019a038c251162d019e016875b004e00a45dc86930a22148c40f882910ba1dec03a807104ba0772016c02d06520be4281811f162e045c8b3857702ba02e43e180670586476c7788fd90119019e08f83290a06045c0ae80b90f86459c5f881750d5a02541ca8ef100fa019c0a842f9804e0d241bc82f907bb13045048a3b0dda27a21bcc4c114790be6013834906f20e540ba84dd09b644743ec881d05f10de61a4802706f21b0c778879702e90de688b887110e61f5c3bd82f985f213042f28a088693009c01485110eb62ee4291881d103e3f6c7ea885d00ea445c88486c302463bc405f81dd02eb0ca408a8bf1110d02fe26e904c80eb28445249107147901c686489f30bca27fa016c32900e201d405f8503022e00b205fc0c7004e00a45dc8349017e05d451990f30f463f6c42e87d9103a0be4260864b14110d265f8814101ad0be67a78a3a843f434c16182f880e3031c0138029177201c410f82a3962e047c128cebf22cd087e34980bf8a22148c40e8fdb049e43cc5084071818e0ca403880bf162e140c08b811f22ce057416180b90f8612ba05fc027017e05d436184af026e13042f641759a62284452486ed13e102fe30c875b02e901c6014832900e202e405f815317e208463e181b5812a437a038c18b022a057426e84db095612a409b8143028a3ac411f82a304ea3f243734029805201c473f860d21fe174c06183290ebe06d481d90bf0cfa19dc8a58d7e836b01c487f875f1cfe18340618507072a0e4c2238429084e0fd41f9837902e600ac09890ba80e343fc3af8e7f0c1a174c061807120aa41b421584e508d501c630685d30186141c2238801085213a423540298052174c061802714aa0eb40898107034a01c41ca82108303182c2fc810280e3009c1d68a550eb61864038869302e901c62e9813f005205240618113020e06940c08070834b16540154181834201f2038c5d3027e041c0a48113005201c4857802b033a01f2038c02714aa0eb42f685d3027e12bc03880f100520e843ad81070292044c061832906920c4c7ef81ed00fa069432284c11ad23ef47cb8d9b20d2380a052c4f709e628ea014c0290b12035a014c02900ea174c52a80c30a0e009c194875b048e02948a583ad0226041c30c821100560e4c1fa80d7043e) (ReplayFast.packedGroup 6 0x1bc22e1c3190add168e21c88108b3f09943198de08b2b066c0ed4591868639022c3d013073515b60cd88590a5509e602982788ad30c6455f45658eae094a254c82b0f150c861908748885713d4215407780ee12a2280c5010df5158e18c831b153115763fe8a0686c31c5c45a42978a1a0a5a14cc4e906c102f605e884a80bb21d402e428f85320a3a206c3430819155617691968a8b0bb48b64539896a1eaa1acc13106b1092e140824a8a6b0cac43e4533801e008a275c1eb0bf913961a187ac8537158c14d44e18662187a0b2c2df02c9137e18c87c089bb0cb43f3429789e60a5a041c5cb0105135619a916886c3137c1b044078a1e196a01cc039080d12ae19586030e690d561aa878a891f1d5c2ce832709020cfc26e872f0bf611a42a891b8890b219c5194481864e0cfc398447d97c210dc5e7447989ea13cc618446b8bc647ca1b5c36d06d614d2224c16b02e21964042443d8ef60fda215c811103617ac2698532884f0da46f643f786662582119c3270d621cba0fac5b106d20f32040c50f0101063e1fb81f4809f063c027804b073501060208232884b2114200427983d609e21c7c38f07e50b2e27a82ca8803029c2e14313948e10dc51340698e2a406c28480690f0d09e60d3831304f206a430743f38e2e123a1f0c3930b2e12ba057c4db20c5011e28c80ae8087011c021848080ef01dc25542cf83060b3a03ec39500f90f7681d866305ad0f4e1f083e7009a16fc1c443a3811a054c09cc139116d0e5e189838f0d8a12b21c7c4eb0d2e0c4a1abc3c9077a35221a4c4c117d50b2e21b854a855713045f742a3887e2f0a146c44317c1094e28c90a08493046c822422798a61e2c5d042258b3212ba111c5050a99082e34f861283db151c2a941c18982153a0d2c173217506362628a1482eb14642ea40eb819a2b6a069c4ad095204d440440bf89d2108a05ec43d08863042054cf1d1bba037c69e4095898a280a03ac4390ef9015619991f4804f10fc2218b8e8037069405e802a801f0ca401387170a32006c00784550a06047c1d68b17022e13bc038836702ba0fac05580b90f86415c25585a3072a0f3c088815102ea0b7404a83f300ba144402a8a0680bb28bc21b8a1c80ab149440f88290ffe1dec20490e5062e2792007c02700361464194800f015e1b8c6da81370d16144402a84570cce196405280eb0a461a4c05f84ad1de21174054807480ab009c007868b068a36d43718519015e0ca43b0823700aa18fc0f5849d02061e1c4674055826e00662cf84ae801f009c00d81c114aa36f40078457069214444fc852310521dec50382e30cde28c2007c1c1004e003c02a80190449015601381c114aa2fc4007850902ea04541cd80b90efe1de4225801b0d261dfc0f780191efa082c069400f804e070452a844b0ec2017402a818d02ea003c1ca809107ce0f842b68388831b2fc428c832909ba12ac1ca808d049207ac84c871b031a089c82c85730ad242ac0a783e880ab2fc408a813502ea023426e84df028a050c02a84a70545015628c875109520c241a3805480bb01740e0c027003607b422b81c083db009c28c81ed044607bc11b82250db21b7c2a88787014e02140b9857922ba112c06185d32296162415581491b0212aa112c1ef0a1214641948ef1095a42ec22d845d011a02a4146835a8447006c0e0c3dd038107b6013801b0d26212c0e08527104220a43ba877b03da088c36186d90dbe1e1c042869b0e0a1c2423e82e30b622832111c01b0d260704226884b0a4e20a43bd81ed03de082a109c71703d61772105ce6b095e3e8c15b903b1dad07b64f989e103cf0cd48fa41c1814a144429180eb814a207c414885d0ef6019c19a80eb23ea27ba075ce3b020902a6194808d03da044c0ae405d94aa006c349805c80ab035c07580a900aa1f0a075cfc907a23602069c9f713f60da44fa40958b82099c343873f0d0501be1128223009e07b202ec761089e124c7d240218a22121200dc0270a321c5c194801b0a12115c0f7802120ae115408f83ad162e045c8b387d10db21b7c05984ef095601c41e98629079e0e6c2ae84e1072a054405580b90e8621d401580d301d640dc742805d00de0704109406f87420f3c1e9806f0c7a0254064807a812b356c6af86491ab901ee045816900b2423c3b3406f9b4e371c6948dfb1112079a02ecec10c7a37e2010c01b012a08dc0f780270a12146438b805d00f6030c010808d041612bc778806f0572094c0a9815084a70b741a987e10fae1514129420b8e2e146428482370172030c1fc84ef08b6008422b887508960ca437186df01661544362878702de029c3a1820b0dca07ac06b82139cea18f46e9407b846e07bc28c832907361f9c089814b0292084c25690bb095e116c146807b03da0d6a03dc39700f61e1c0818085014e15e40ed428da1f2035c3aa863908f21e1c8054213873605240a5811306521f9c11b81ef0a12146437186d90dbe1544362878702de029c04287430af205cc37282cb03da01ec25583e505560e8c15c8449071e2c940458d3f1b0e00dc7aa41ef826a04c4046835680bb006c04a8237004e115c28485190e2e07e40f780b90186112c43a802107f20234277845b1cd63e9414684af1f4601bc1cb807b1ab2040c76b8f110aaa164415b805d04250a3638b85190a12)) (q (ReplayFast.packedGroup 6 0x2ac19e8511001e222409e868b140e0a7426784f3138a27ec0f183f706320a4417187d90fba1e7c2ec84d50f8a1dd415882b3010a08d434d91b314710a762928da910520c643bd853d137904f63af813d0c6500c61b6803108dd08760928ac0832f1a6c1b5846c83030cd42664125824a06040cb84bd066a227c01191670d3603ba0cbc66d024906060928197097a13140c0829d15ae092456c818b13a214cc05584390bc9065e09285110e3a13dc291881f10ba20747ed8197076a1a6c39182ef04390ed619291670e3e20e43b64197822a1c740cb8add0ba614cc4e883fd15b1060e22184a4824b04940c18b0486fb146438b845504922fc4281818b2136003c89284ef06fa14820c1c71b05ed049609283b5160a1b940c186c109e613d426580230cba1b7c86b88730ef61c046e08a550dcd1c0633781c515911b9e2598a508dbf2b540e28b0e8d830c9c36087331b81060e37286e7066a082419381150046198c0958ad505d2071476c81830dbd1b9e372833504121b041198457004604ac37346e595be1b9440e88610a7213d456e8ad90ddf1b0433746e59fb63f543d290d7158e08cc57343b5824a2c141da8335091e1d741938bf1022a14241cd800f0dbe1b94373827105d2200c02486ab034613cc6e08a51018225840d087c8834714442918eab103a186c46d81a1034600ac234818f0a991b9e52586e715991b9686484a90e32370236fca5b0dce2c3a1dac48f0eba2b7457384f30682087636f90e6824b049410e82f7897a008a14ec4bd15bd08760928b050a22008c10e8ae3066a0a742918209105204ac3bd8ba7096609c42aa8a56853b132c279865d161607145d3421d876a0a7401182f70e0e04541cd8509064e0ba476c820f043a18ca17bc2f7038a1b944e989cf09ea10dc37d46e58de21adc17188290ef61b9217bc3351b820bdc35d866304fe0c64525820f14b50a7614e81c50e0d0a7652a829d09e6275c52885318d6e103e20784b2853b1aec18c8a4e841f0ba41388327022a0e6c47a829d0092028410743b5804627442218d6f10461e3c4e88115073602ac36f80e4824b122c2888125163a0ed426284c115da2c341248af9223620a43bd85330e010ed658e800f13ba1bbc38041258e3604943af800f04d23ca2092c75d0e1e04941da800f09820bde56e89d715e20bdc52841258eba1a2c38785111b82148c414877b001e1b9419c90e704120184092853115c6258452b453190521dec29e88230f1e207c3ff87bf11962b744e88a4d15b200a405880c90bce14c410280e900661d9a387c70f0e371d7444f470f8d161d74288870f15c62c2c569833509e60b8c2a7831914aa295a387c68b0e0f2b6c56585cb13a91c0657284b314b11b963728ac68df704ac1cf41978a22065a373c31909e61aea372c4b3149519b627b866c832f2b7457281970e911b7e07589d08db714dc81c46c588722232167c44316b1085640c811b06460bb410a82ce8d831d5c40c429f83120a7a34eca0717c22f8c4778a7c8d2f1b2c4364663897a198a10ac6b3220208542a043fd88720ff2337c3270cdd12a617184a88cff1414306863284070c64101466f8d6620646ea875e8cd312f426080230eba28a2331c6cb0a91198626284c1183115a618d856888d72194235465b84da0c743ed865b0f96474a32dc70f0fb21f6c3cf885d0e41192e09791bc81ff005c076879501fd0ede3258357876e0d5c1df43b7876e0f0c1e28d4c8c97409c6ac43a589fa0e92143c14b23ba0a1a324cc711ee1191630486af01090b46184830d05d60b42318c7c321751816023868b0fa2431c3c4863e8bfb136c2d2825884ef18043ab859d0e661c1c17f86310e9e165c33f410b84ee042c74e45db8eae18122b6c7570b3a17f42ed424186823f6c7ea90f32212031c09190b5048215b22b0c8411d36151a06cc6450ac217d430386a90a8e0362319c327117118b628282e90c663c8c31684e48c670c9c1a386b10c6507de36181f68c8b429c2b087070d5e18e406c447f8fee217c0d4847f207518ce355852d0a8e3adc3fb81a9067d14b628280b30fee14b2316c5f50c0e14b2178c3470a320bc43aa86390c6e088c19f86070c5a07b2178c32d0a121b6436f80b303da1fdc3038222857b0bc415e456d868615b2027c32d0a1241c4027461d86d23d1a24cc4990f3642e230bc469031d181685890c709b7167487e90a109b605ba2edc59d0eae1c1c0b885fb0c6611a2247c7570f1a123a119c59d0eae181436086e10465172661783ed16950f2e638909c82330f2c02f81188a6310cc29841198eca185a084c109023200aa1f6c6a3040107a61f6861d0bb607a42e4463d90ae12ca319c52d1d4d166e2cd84008b7716ec8e34629868612721dfcf7f1f360efc6ad461f8656182446743df9eda11941ef46139a723bfc1df8f1e8c1f0ca4109460b93ee110c5cd46058eae167424085fd8a6e17f2119c6db0a5a11a411945fd8c6203622fcc63d13b511662ce875708b217ec81245f789b6222a2f6c1f10b2114ae18c831714d511260cd832d0a5609642cf81f30891161e34d861085430c3418182a087ff02ac1ff85868bcb10ac52645d186360cdc28791390bca1a743ed8fd510ba174478b41759b6a05d43b0435586aa46aa2f1c5e717fd17760f983f88bab0c6c52245cb85c6) (ReplayFast.packedGroup 6 0xe6c17880ab05da2df46f58a070672082409180290e7a1be2019c03305ee00cc0868063022a0c945f882ed0b16048418c81b90a0e05740608135027506e60dc84f309ea0d545cb41b9868214441aa8ba706be0de20d5c39b06b2030409dc08f02a10486019810d0b160482096c3490e6e23bc0d1412185da045415c848f012e054409186cd1e75043603181150cc20bb404b815105560256091833b0965018e08a853f012a0bb404b815107be048c09b85290a261ea4438878b025900ce09d806300660434273829b09ee13cc090858b056500ce031813b022a14241cd86330156008c2ec803303ee0a6c2c586d709e62e9c0c189fa8067008c13e80330b161b5c26640638276158c011833500c6162c36b8a7309e60cfa09dc115064a2fc40dc81ab021a0a6c278828302ba3c3406080bb095204ec174880a89cf0a6c1f1c4f709e631da086c5111b0a148c40e881f1fb63f5442e84e70682152488486c302460f8c412810d0f662e9a273cc01021a300a0d5c1b9035607dc2c5829b095313cc102c4e7096507de14d84f3147a14c463a41ab84fa1d7c284863305da176408a839b01562fc4019858b035613cc6f58beb14122dfc1ac80c1083a110c0ce8e6c835743245be40338a222fbc5088c010f22110c40f882321821be43df87770196081432a855b006616c40d541b98a2212a42d085690bbe06e40fb85be8bbf13dc2798aaa8b7f14442b4866d036915a65568abf0ad21d222d0ca851b0a0d047fa81f70a9112a63af90b10d36158c031858b0b4213cc2548a728b434324538406385da2ab455e89cd09e61bc403182e3024629ec13891128ac72a1453f858b09e63fd22a5c05d0a4914fe25e85de867f198c53d41f38682198a0cfc6350eae17f488641099faa3f6c417822f03e207cc0cf819d067e0424150437186860dc2297c39116fd139617482710412439c09180c720a60eac181823e86e3066c1b843a984e213941d491128a4310bc1cf451d8a2204f204ac4c10129144e2608a728a0b14440d144ef8a2213dc291881f10ba405453e44e78fb23f5411344cd96fe2e1c27986971fcd0e4619c812b0cba132c1044249898a0e4429284f50f16307c1248c4887232ea41c8878b190a307c00e8484891f13045bf447b82561352237c4bd0ed9017e02f90671c9111b62fb815c8347068c507446b84ca0eaa232c2650e710e36279853908a20e321fec7310ce21cd21efc4c114fd0ebe27986628753048c3644391888628c2126c24d033a1dca12dcf6d07be11941d483ae84ab167c192829f04aa096c31784e70d6a14fa14fc30d053e0c421bec3270c02375428286b10d5611c43fb86830b6e15321b9c5a103bd0b9e1739162864316e42df810285df10dc23542b398ee1b5c5d7429d977a110c4ff421189ea198a0dac391219229e2076c4c1147502562628a888023008c008821d012a03b40da420d89822a72076c4f500ea045429980ed041a1154281818b1f3e0df451885d11465083627a8075041a1aec10884c1205228ea076c75d01d906d6008821d012a06d20f1c4c1098a301a0dac511022a14cc0da84550eba140c0c585631f3e1fc41be8bb9144a174451341b58a2203b42b187f1009328943a48a1e80230254008821d0eba1f3c8b3853303161a6c055804900ea283c4df81e30bd61c9a024ca050aba1df2008c095043a00446f58049036a01d42998511034726fc1908a08809337ac0da804917da130418a8a0e80932fc4247800f00921304504847b14fd012608a839b0a120c9419e8315142243244f9827105d20dcc02486ab034506d66f58bd109820c54502412189ee13cc635409580460254008821d056606d43ad853301ae0bbc22a824902420a7427b83fd1c0614746fe43fd819a28c214ec29d031a1edc1ce42ef85de0ac401e84c10ba231420dac21d002206d404a43b5898a2a1a1cec4c518250e462608aaa842313044e241b58566144419285071e1a084408a853302ba02ec3e182ef036a1a4c3db87f106322a8a0dacbf103690bbe01e8511062a0834514874914610ace247866f01d904b62608aac81db003c0968511098203b433442b18982314a096c511025a0a7618a89c305370c6435d412d89e628a4076c7f106322a7204ac21d025a0ac414e8249067a03b404a829b019a0a8c29740ed81da13dc5f1429d97b6361414e42b18cde2f6c279829d898203b2096c011043a0844096429b898a2f2a108c361031504b62478d85025904f65f18bdb064229f2096cf0d0a0e0c9407682b917e204540ae80bb042103b618a8a06812313dc2798c7280af110c3be403d89ee13cc6284011843a008c0078269007a015c30a87611e6e0e440668ddd00223a0c0c5828305621df202bc1150eba0e6c055805d067a144400788891b7a1494414877b140e0a744b0868b1392152c4e6403d822a0c940118bf10a0e3c340ae80bb01821f0c09e8761007a2c5c822841b017a3c7201ec7611cae388c02b8023001e00f41588a07014a083435d86930122437a01ec0ed01560fec19e88891e3a029420d80211e0a033c01e80fd0f2a1e641ce87630fda04b444188a50536144a09ec00f0eba04f41588a0714520cf427984c10a22003c6db831913850ac62888fb108863f6c3ec881d046a12cc25b8aa8846b12dc5f5413d8eba0c9408a850702ba))) (q (q (ReplayFast.packedGroup 6 0x48613e800b024a004409082e904e204ec2868523062a20a40d1877b1c2a0fdc34d86eb139504ee13e800b002214342458125027614fc34482fd118504ee193827d00160044092812105d204f4279813b022a0e6c76c80ab02ee06bc50481ab1112110c1198bea835f0fdc8778202835728245f7819f819a2ae209dc13b027b09f4005812500221434291831510521dec4e183f7140d0486286812109e604f408e89fb05fa2dfa09ec11d14e5048619e850d0412148c18a8121025620a421e89f282430cf4245853f062a082409589bc812b3a84430406b897a30ea031cbf5023a2e12005c0630016046c04a80490242008c035886109ee13d46b784bd07222e744ff801d087e2e42035c13d066a0484011800b02360124192809504ca0bb40318511103a207c4148fdb10ba1dec3d28163018e167c035846b0dd22f9c12a83071c2a1a6c30884b314f104f609080230016046c0248063027a062426584f7170a0bdc32e418990c2008a09ec1210046002c08d80490316025413282ed00c620747ed8fd50f4a2e1425e90d709de2e1c34d83470c6a0a8403941218016062c055811b0092140c04a826505da018c2888455162e459c090813d06ce013434d86b50d5a03147418f9f024611c40f8859f04aa0eac2e08103065e1d6c340868502c2176421787a31fb61ea43ff885d103a21c42058df30a4e09245ce409580c6002c08d8049033e04140c480950046218427b863d053a35ba04ac095027906260058063023601240cf81050a22062442d81ab0046218427b811d14f106ae176916702421a6c3088abb22362a620cfc81d10521dec0c484b300c604120c4cfdb0016046c02480630a2229f419a8529024604f401187a5174e29e44de84f710f504f60c5850305da046c22a812102a2025c7cf4049864a0bb4024812d80a63b6208ec4bd072101ae14f86ad0541018e005818b0d66046c17681f7222a0a84183827500c61bbc3f5846480c7002c17691150d66046c15081f703161504183910110321d7c2b08073035e15fc0358e6880930bb419282710bd217b4641811d005500f65c3803386721b5c095884917dd002e024802300660454192806309e20574096803d04ca0c9439986010c8637541be86ab0cca104c28d87f718f6153422f800b0b3d04b627a84f309e20a0c25e8391172e11642c58c3481db12f414d406380c60124076810d86320bdc35d40ed8066099402480230a22045419288c30a4620747ed880d0f4a03b428e87330736067c8928e6881db230c17684cd0b160ea45f7404980c604b4019804909e600f41b8856504090126019826505da018c0968319066a14440c48121021a06ac34980ed0092170433d8097102204f41c4869883570bb418c8da9085e36842e0867b012e04f48c4410d85da0624090837100c604b418c80330aca1dfc08681ab06f21a4c0ee85c1012e1a642e241ab8b1a10bc6d085c122b90626031829b0259061e5f185a3179d04f60c391c4825b144409e82ed17e200cc08a8371025a06ac6f5412d96fa15941768bf1022a04b415c81ab0b82025c3bf815107d2048c290412d8a22148c40e8fd5021310445f240638312008c08485df0066144408a853f04ca148c40e881f1fb621743d2812d066a018c27284a8831304242ef8033022a0c94176812d00c61464106888b049e08fc063830d08d5018e2ef851100c615a4291858b103e06d442e831b03ba12a2096c10914fe2a0c1ef869f09dd042601983250212008c29f812d02760cd4132824f0412031c091812b033e0b9c19f412d837204b2084c109027713cc54e410980661594031856306e2099412780c70b3e04ec53881090c020df411186650fed042628880330aca018c291881d1faa04243c58a9a821300cc2b281088277142480d85ef0901042608a877f0066018c2b183350412048c2888523103a0994176832502a2025c084813b155904267ea8fdb05da04241178307036606fc1b9413b951e0b8c30e412d950a1b5c2c58a6c82432fc408a83251e1a141c0ae80bb01821f0c09d41058a221a72019c033020a04b4090820d0ec20bdc17683470e2e04541928bf10d1614643de81e30ea218dc78685070aa205740c4908701760304126913c824304b40828033022a0484176820d03c60bc417b41e38632144413984f309ea078c5cb82e3012e0a4c26a4273863214440368693012e054409184d505c60de2036c319066a14441af856f00d904b6082851107be04b40828033022a048446182b9091e0bb404b82f102a237ac091847d073d041619d8105055609ca082c27306760414019812100460a6c279863d13f614c45d3427386760cd408280330a220d242ef85230412207c42e812300460bb40958273095329e48838a7286930cec08280330242008c1a484f3072229ca1a4c335041204ac538433b8a3a0414019802302420cec279852e8677144429182b3903a3f6c3d28b7c8373008c1c88a6d024318b410741058066048408281b9055700f414d41b98d160bc414d84f309ea11e46de85cb172d041609080330a321a2c1a385110372177c3b085230f7a1d4440f88210c6e1b0c42e87750aa2041434d81f785da06248554105820a29e417187088373048401982f1037213cc27a8a9283731a2c53885110a4620a43bd853c82431474019868b022a) (ReplayFast.packedGroup 6 0x2ce06c80bd001602cc11780bf027b1474094c519045e1c5c8b38b17088a0dfc16183f50c6102fe01180bd01b202cc11780bf0c9e2f8a05fc00b166902ce05e8105017e02cc06c80bd001614445f0828d06b21dac19688230eee04a402386e30c3619442ec88c502761812094cb3517b60c74410877510461e3c40f87cb103a3f6c27984c10d46247c5be833904da0b841cf816323a60a2c09480c902f203dc09e9173073502ce05e80230a1a02cc34e4155829a2ffa059c023103a3f6c3d280bf0a1a3ec4411878f01b202f41468155022e0e6c56d8b7d068e02ca0aac0bd01b202fc40e8fdb004614347d8800b166a223c56d8347051a208c3c7815501660aca0aac81f042e0e6c07b83b117b502ce17580b2821f14e45ed40eb8b8e18941f8884281b302f406c8a070a2203ac25b8bdb003a2f0c151911e81d7036405e8a070a2220747ed8fd51f6203ac8799089018e186c20890b515b503ae05e8be481b302f4288869d0ebe02fc05e85112036036407582350446008c07ac28d1add03ae22185270a4a13cc25e802304462f6a06cc0bf017a20747ed8fd50ebe406c30390b100162f9487991170d86036401182230d7a03ac40e8fd5081a104206ccfd521ad034e1758594817f281c05ec0bf01ea043c06c80d3017a00740be822f03c102f605f810f066a144405e818900163c4c5338a6909ee0d7a05ec0bf01ea043c06c80d3066a1444005871d0ed6008c0aa83170fe20d443ec8fdb0179055653384bd0d6d036608780f5017e03640aa8183003a05f40f0c8ed03f9060e005818303131bb4551418394ce29a43968a6a82ab02fc07a810f01b21c740aa801d02fa0c5c89687d90306064c01183b50499060e4768a8e82fb002c4768a5e82ab02fc07a810f01b20cd4005875f2036088c011815506a21f647ea825482ab0c5c295818314cd043e05f89c281eb02fc069851101e9034e00588290ef60cd406940f5896e2a7206cc8290ef60cd405f800b01a747d453040bf80160c64288833502aa034c25987f10fb21f847ed87d701ea02f427b80ef0d36062205ec1170a220cd40b180bd017e0e7425e81fe817f1dac17b40bd8d6e149c217843f017e1dac13b80bd0046164c5ac40bf9826007463140bd885e045c13b85f9017a2e9c1ba913301b21ca405f40f589661f843eb800b01ea144437684b716a503d6288815501a60c643f884b30fc21f5c3ec8fdb066a058c06380f50a52048c3ef87770fb61f2c3df800b021e12dc628410f897a008c28c8319065a1ccc25b84c516a62bf46278c0b215e110c1af84cf03c22e8437184ad1de211740be40f58d6e1e44627822f18a1034e0aa8507001608fc08b80f50a321dac1b09167208a115458b815d05860bfc069875481eb08fc0aa85110046103c1138023097a149c2178117146209dc05e810f06ea44cc07a80bf07d21aa42fa8320847f103c124422f865a1cca0aac33502aa13dc25987e101de1f5c34d822f0313459c0c4422f8a2212cc3f087d709ee174412f4227897a0a120aac3350a220c6411784b30fe21f643f08fdb1faa1f5c29481630246031c11f8227022e411412682731e2e055420386c30c3640ec1aa84c51712217c5744273898a3052126c117208a144419a8fdb02c6031c29481231faa1fc435b8527087e09346098ae91e2e055420383550d86186c23f8b88844f08bc25987d91fb614a40918fd50a220c643f887e10fae0cd40b180c704be3c5c36181550c3609cc2608afd0276089a139c6b70f22313c57e90b5044d097e158879118a508fe25987d90fc21f5c7ea8023047e095686b84bd0d6e149c126c86b003a319211fc4b30fc21f5c3ec8fd521ae14e4629422f866a0c6411f822f1fe2045c8228a33066a0c64203903b06aa27e417588da845f002c1178022847f0c64005823f04930e1c514423f90521dec6e290e4845f28cc0c989e6829b053429c41e186620782111c117162e10841cd40b38bd2066c196850701560304072813301e6031c16880b304bd083659c811d164508165a08b31127a2c8a101cb3716820d042f0412f86820cf4573410b825e042a0e0c2e5038107fe822802283fb1bb45464181862e060204ac2e5012907de7ed8fd5092244220f1c2df08f50786172831704da1e7c0f081e30c36194432981ff03fa1bf417d41e3868e127c12f86c303220ee20eec34505b506e63a08722817f02fc81741b5832627ca0d9c2cf13cd06ae59f8847103629720c5c6e3027504f6351826d05c20a2c38680f910a904ee17590a28243300c5fb84b5080502065e6808116f1009e01390728237300c36b8b84806700cc5bf4027a2561952005c27d0016004425e802704fa048408d800b00221434092813d09ee13d4192818b015604ec0d582e91db205dc0d78a0f0f9e222421f8443179600745ff41ab8a1a122c0318319023a1fc44ff413b93962a0c54c87f1111210fc2219003003a2aea013c1212202176413e81c500160044092818b0156009c27a84bd0275009e090818b015644042ec827d001600440928027052204740e289f316f62224861843f16f1009e090818b015609f40058011024a04740e289bd14de222486186ef004d04ee19e850d062a148c104881f02561efc4f990a91379048609d827d00160044286848b024a06ac23781208357177c6c282fd0149)) (q (ReplayFast.packedGroup 6 0x9650685e7086e1ec401287b5141d00b6006850300da0224005816909ea009c05884390a4e207440f8fd50ffe144403a802d00c6115458b83671cde10241f583f3030e042401d8ada80c700b40b484f5004e01d421c8527103a3f54058842b001a01b4044800b0046047486b8be300c615b45be4063809e2e1c573803b822e0e6c17582650336112482181d4805b00340368169004e11845f084390a4e208c3bb881f0ffe02c42f3840b21821be42d7819501f5009e0368a06801b01b4442806d011237ac0058169001a141430c802d01de02c421c842b00ea2b941328f24801b05a4005806d011237ac013803b091614440068a070a4620747ea807502aa2b6c01ed01902110036291881f103a3f6c031800d00ea055456e8bef04ca43241208b7e801b10e4058821700ea055403d86a3007a379c1b68369123202045e682a9221243cc06480cb001901ee03a82051682087410183411d56031c30d90b480c7085c4f18a0914061a8c218836908e6125c6f3403b8016013c0b4806d011237ac2888523103e208c3df878f00760e8450380b108722cd40318beb0bce009407480e502f603ea031c00b00da1444291881f166a0c7421c80b1042e1a8c6f3836d016600f6351845301f241aa01dcdeb0a22148c410877510461ddc40f82170926113c045803d00762f145f585e7032900ee05885110a46207c10b87ff013200ec031831d0d4603e46f3836900fe2f22031c0b1167a2cc42f3883e807b278c5048a03141a1a8c2d8847305020862013c16900da02246f5800b00460434291881f042e217440d8027034600b40d58bed087201d41c6829700c60c7407c810f15ca0db45e5807f20322ffa013c06d011237ac0868523103a3f5401181690016013c03d802721ae281c03a803d02ab0cb43ab90b1218e136c56d403d807a40645734027801602240368169009e01ec1d08deb021a148c41187770f1e207c3ff802714122fac05884390bce102c2d780e901ca03ee0658034804f002c03680891bd605a4027807b07420434291881f042e008c5038027063a0ec407d80f9016701fc5f040ad8e0a213c0e6407f887202c429188230f1e207c3df85e7040e03a407280ad02da032c3b3402780ea10e4058852310461e3c59e820d043a179c074802700fe02ca03dc77f065a14246f5810d0a46207c10b881d1faa3f6c01187a500f6435c0be817914122dfc5f7807502a905f65018b79179a01d422c8ad682f3043c1b48b410eae3e2203dc77f1bd6148c41187770926113c6858f7d00f62f145f585e71b5d01ee29188230f1e207c10b845106d23d645018b3107de0ffc1d880e901ca03e403d4169811201b45e7409981322f2459885e7086e1a8c69a415588b22b72077c6150ec203bc7dd410f8d4647ba086c50d17b903fe0aa8bea81df17ac2f140ed82960e6a012c437004a446a059c5ab01a500f601e8bf680db03bc288806d09ea02cc0c080ec816701b405940ef80da022454840ed8a4a10e44e140d583ee3fc2059c00b14c101b603685c3016612cc3ed885d103628c2059c06d0b8613d418c80b30112002c06a80ed01de1e8406c8a2881df144403684f5011202cc2e1800b01aa0c6414d80ed09661f843eb85250fb237142428ff7080e186c0c680d9072628a408b91670736140435481710c2e0312076c3350a2247d43f087d70a9503562e189e6813313d42188369097e026440f851f09a6134437f40998ffe085c26b406d816602648b3869b011201b419a80ef18510266005808900da144418c828301320a6c26080d481b30cd428881c081ab1bb46194099969e1d245a3406d81660c64044800b0a12013c288833500da118408b916708aa2c5c1cd86a9009a031474180710132028c05083f3168a035417291f50fb230ac7fb84070c360e4c0b884690bad0356288875f00ba112c6fe8e2f011605a4140803b01fe1352036c0b3011201b4250800b066a0c6414d80d90b1e14642ce8757203642c42fd83510d7a15443ec868f1fb6035206cc4c1143e09442c6406d8112128414d806d05f1027e1c0809e817b143405e40b3816613d408640b38112002c05980d901d9041651287f115f103660598089001603643768c2881b30c645a784f70af502ce05980d90632022400580230a1a05e419a83510fb23f6c3d2810f0ada04120bcc0b30112045c1cd9125065a03640bc875709b639a42cf417980160224011810f821e04f602e90f0821f2d344f284bd0a61041656487f113ed02ce059802281db218c61d40b3811202cc14180ec8167008c05984f506321444082829b096a121c344410581660cb406c80890016176c27a810500da1a22082c4f5053502ce19a851101b20c64044800b020a0bcc5a480b3112d041604483350a220c6400584bd020a36dc6e087f11b79041625e832d0a120a6c2798b47023a0b945cb845918621bc46de40d981b2008c19a84b30fb23f547188089063215bc61540d98112002c011840f01b202fc07ac19313c9036651380bf89ea218205ec4bd112d02ce2608c2c8113022405e8a7c8113036405e800b011208bc09e80d9011208bc05980bd004602fc00e80f50f722f0a07ac50d141e280c27b84bb0a4502fe0878022811302f408280bd016602fc06c876b01ea0a340448bda81eb0e1c50440bf817a02cc01180f5140d) (ReplayFast.packedGroup 6 0x32407540e5807a05f403f806b016e03942798afc81cb0d0410e851103f62b6a03fc0b7000600f40358b1f00fe05f4587407f89e601fa05bc06b016e00f40be86950bfe3f6c40e800d0a6614e462740b7816e000c63240b780d600f402b84f3012b05f4046c00318a501ae4ea815500d600f451785111f5a21c43eb8539001a0eb4514406b800628ca01ec03d00d60234577816d012a008a056c4f5068214443a2409589ea07ca046c00315f62c7c27a807f843a1444001808903f62b9a03cc21d0006079c573406b82da000c34a8147019a1e8c3d4885d10e201ac38e84f706de1db43be8c47169a258c6989089063e01fc36986d50c461c8c39286a50faa01e2035c0cd028e018c2ff8d310d9630e2031c6950f4e1e3c0668147000631246238057088600343f780e5065602b202ec4f70006193c33189f0807b05b45158003011200c402a84f50cc600f44ef405581ea289a01ec16d1456000c4308663105227c43bd80548063000c5088a0d140a0b2c4e84003807a002c19180310e2e000c1a38635061608e40f5826301f217cc0398713100a1694147846c800700f40058a550006087402e8333007a002c299850d097a169c01e800b0a66000c10e806300d6051c08e8b9480d700f412e800a80c700f4005853300d6018c01e803108ae002a035c03d006208cc518405d807a002c52a806b09ee0174001821d007a002c29984bd062a04744f9406b8006087401e800b0a6600c422b810c80bb000c10e803d001600c411981690aba1df4503403d807a01ac006803104c618d481880c700ba14cc3958329020a40d414184bd049d01ae006805d0006087401e813300061edc5ad405d88ae00c602e800b0e2e00c41a38edd0282002a02ec05d007a000c0d9855716b50176018806b001a0cb404a8645006205b4011805d0006279c08e84bd011a2ca204ac03102da008c01e8003023212f4430881d1fb605b40118003049e1e9406384eb165101ae2c4800c807b000c59a40318006087404a800d0a6600c40358a55007a12f4097403d807a27ba035c00d0a66003c05b886109ea13dc5dc806b0d6e311205bc21d001a14cc05b881d10523f6c3bd857d0f4a36cc12e89fe816f02dc27a84f7169d02de43080b7103e015c42e89e50b5227ba018c00d0062000c10e813d09e6043c0b183ad16c5058e299818113cd04f62998003043a04f425e8315145d02de05b89ec827b000c02b810f13cd00c604a8003001a14cc01884f5027a2d3423c81c5023a2e9a09ec21d001a0cac2998333027a058c0c0c695088613fa0b1c4f51b7a071408e89f6827b13d428889e5023203342218627015b02ac81a4031800608740068533012a218440e8fdb0afa28bc001821d103a3f6c00685330afa04cc414877b06a60b741998511103a3f6c0b180cf0a66058409387a50afa208c3fd881f042e083c3dd837913ee27ec43f843708a200c4056869b0a8904ce00189e6812b055404a8a070006087434a8fdb103a14e4087817d166d043e52a800a821b05a450780b7897a0c5204ac003043a0034299847d1ade20747ed857d140d017e279802f8a72114425a821a805314b40d3885f0de60772001c09500520b9402f800d07f607e42c485330186174c25e80ed0292035c6c48d411bca06b40018783005d017e00680950a120724014816d027a008a01dc4bd0a1a0b9418b8dbd066a153a014c00d00be025401d8a0704fa05b40118509039200a46b7881d1fb604347d88adb0c8a12f419680b7011b40d4055821303d60d1c085849d011a151c0d383630afd017e006803b012a281c0b6802300be05b401181eb068e0254196827d016e127430f854723a1017e6f584bd062a047428481c9005221844108775103e085c40e880d15b22b1c56e83450d46114404c8297021e0db407b839b015604cc3618705039a161402f86f882670bac325808d026642ca056c09906da114427a886110421dd440e880d1fb610dc25e833d03d2454c2ac8061019e1dc43fc80ad0d8e1b3c1b5403b812a08bc503817d001a162400785330ba6043446180f7051a149c01d881d09122b720bec3ad001905e619a84f5017905b6007800c812b003400780230c9e0252082c1eb068e18d41318072812b00345f1800f00460b9425e8105012a13d4614872b22961d847b14095801e02540114105862e143404a84f502da0eb4082416d89e62c343f880a482d31f3c1d68d8482ab14cc006412f8d2a0c547ed84f7103a1adc5b9411989ea13cc5a3410988960fa207dc2eb0336444c1698045026e39c207cc263202d03be30385f50aa103563e19091005502de5be82c5166902d606a86ba81670ccc05e40758e7e12b201ec4bd0cd900c62d8836900ea00c401e4099896a0e32045c4fd05dd00c627c803080eb130c03a4069865201a2024c1150091022619a812e81030874562407f83f20032008c27d002101ee281821e80eb10cc0fa406d89f6082a001c0b7000602d2031c11d13fd00f608c83cc807713cc2868d79076100b636190b2804f435c4f8402584f61a9a006c00d00da29f2006c06d001a140c016851102d213d40128027016210e403a8525103a207c7ea87ff097a13140118455162e0d9c20483eb07e62b6c01e8bc2804b13d42888117097a008c58b8367004a02c421c8525103e1ffc20585e717c1)))) (q (q (q (ReplayFast.packedGroup 6 0x5ec2f3843b032a102c01a80e8802f002c18b85150fe200460018a2c801f033424c400d80060024505400b97be000e008800d02aa009c005914b02fa29542e9872b0b1203dc0898107001e0d04001801709e613dc0488b6508860c5c01d8350802f05540be8011001a295439585890ba603dc00786d7020e044c8a58021174e1cb400b8b2c80430fec0aa8011045600840648b6318e6265c2ba400382aa1b5c006800302d200bc0108b230066053408d402f81fe2cf2010c341001a00442218c0900421b0c06380f30035003e006800f02aa000c017833507c6143400182af0a1a000c0fd8c85029a31d2017c00317de04845a0400b82aa0034013800b09ea13cc27b802f0dae00f45cb8b9d16f6014c71e8193164d014e0aa802f0dae002c27a860b094900f6013802f0022090c006403b8fb21f840fb822c805f002c27a80031855002e0aa81f3005e002c00184850aae319a005c00b02aa0474008800d065214d405c80d10a1212ac2bc803100062eaa018c1eb068612742388030801700bc19a81550a1a00ec02a803d00a6015c0958209073e12d422184390015015e0018bc1173e17545df4055807600bc19a8011001a0ca4001805500ae04543f482e90259015e5ba8b5102ce2dda02ac003066a0554286831703f615bc623403b805e0cd40aa850d000600ec08e8baa80a7000c36286fb165d00f619a850d00060c5c0fd81e3177d00ee001806b16ba07ec632403184c607ac1a1849d01f206a413c848d044100be0018be4804f00bc01881550076009c0be8bb903e5009e001875b02aa143400684bd014a148c40e8d15004d00ee008800d03d60ca40aa800313e22924508803d022a1bac1878053054900c6017815500620d0401d817d1772198a01dc0a50cc500c601d8056805f00bc19687150022000c006815503d6162401e8027103a00c435f80bf13c900c625e8dbd221d009e00880031fb63f5401887e9004d00f6008800313e2164408e8a00805f0554017803b0022000c006817d0c8a20f4354805d08e2474436b81b4807709f40018a1100aa0552017c15500ae00ec13e8003005e14e440e8fd51fb60cb42848011001a12ac11b81eb01a2431c01881850c52040a01dc0030ebe00ec01e81548077000c3af901b142200340aa860d007501760c98a0d140a10dc252405582fa0c5c0bc805480af000c51e8a1109e60c5c06c403da16209f48638003005e14e440e8fdb1faa003400881eb00d20d0c018c5b3102d005e287833703f5004600b803102aa003400b8011075a00f434a87a910e2435c0a3800318921edc5ec403d86520cf45dc866300062924508805d0dd6047434d871f1401004600b801100630874001800d02fa14cc0448031007a064c0018089007a2b6421c84a4807b08740018afb15ce13d418b80bc8063277c0c989d0802300c400886950f5221c400685f10a65004601886951fb61f640a380170022000c006817d1c7a2d440f38bd88063005c0088031000600340be85331c7a00f427a8055140900f60068533067a198a018c0170022000c006817d0a6638f45138a1113e213d418b80b2802f005c008803100be015c323800d0a6600f457e405f802e00c434a8fdb103a0034299853918a21edc5ed40578006015c10e8b21161e05340aa40578d2a3f6c40e87d900060034299853917de36cc628403d843a032425a814d015a2b92018c00d002e00c42998a551462279c0a68a28806305b43b68031007a08744eb814d13b900f60b6876d0682029401e8a0914760c6c05a403d801a0ca40b6876d0dae0d0438880a50a2214e422884b5103e3d648738209218a3aac10b885d013a171c03081270daa1b4c01e811500be19b451288a500ae27fa02fca0513e6220c02bc197100500f605280670cda1aec18b89ee806305b43b680a5000628f44ef8a49001a053429c84b5067a0ca44f8881f0412045442e812b1402200c2c38a10802f005c0088601021e021434d800d000614cc2e980f700be00bc046819f043a064c56e402f93d228f40c98a08802f05b401185090022000c00684ab01121a6c00b802f033e3704331402f800602246de8662802f05b428880030fde31b429188290ef6005c18a8078802f144400187ef02da31b429188290ef6008c0448209024e439c51e8a27142222a44ef8099005e079c067836d002e1e5407e4011807a0494008833d0062015c34a81471fb61ea440e88710a7238c4005c00b0006311c3d78c7480af00c401e81250022002c02b80630f5e28e2031c003148e0cf41d740578022000c5238125067a08445114031807a049401885ff00ae0dbc279809500c500c609280110016144403f80310dae0b2c7d688710fae1ebc005808b17722182045c1c50eb227da018c07f0022002c2888003011629243d78003144e291418d80308117002c00181c50eb2280451383130256079203fc011024a144403f82cb1f5a21c43eb8539143e022c51d872d141101fe0928011000628f429c88290ef601fc0458a491b662842045c00b000619fa03fc003002212d42888a2700fe2924045803080ff000c00884f3024a0cf425a820902562804035c27105d2002c1918003022a142470a8ed9190218ca01ec03d00d602dc03f80e502aa0fec064817d161503261a087110a2213cc25a84510a92439c7558f590daa) (ReplayFast.packedGroup 6 0xfe0018a4113d61a84002802302ea27f4505805300be2882018c003001e1624002802303de0ca40058011007e0b3441e826301a214d40258579017200c48eb8055022e01c404b81510362012202ac6bd0d2203540ce804980062d5c0018317074e318201fc00f000a008c0f78519007e08dc02480850c12154424f87930a8d012619482130d22187c35e403f800a008c28c83470e2a07ac1948455206a42541308072805b1a4406a4017800a008c06b801680531b34407400f8022003c022802d075a091c001800b007e020458c802903cd00fe001861918e2011413382ac806b000c62f402d8022003c022802d0eb600d406b88a300323f6c3ec8267236e079c040403b80060f2a01ac00315c22cec5fd8bd317fa0c7c35084fd1fc209ba016c00f00370044002802301ae002c00bc3350006011400d91d7002e03341a9918b0fb6132442e8b57100e317a00dc0031b6a011c3e8866718e218641568081163200d458440178006020457a8ad1163213f437a400f8022001401181ef001e452c06185d31cfe137407b81130d36035c00d803b0016000c00b91d7005900ee001869b08ae18148eb800b005b000c1a987db0f962d5c1008ba4801f000c008800f23ae00b401d88a310f200fa016c00f000a008c0f780110652115c010c00b0006475c010913101d90086001844b23ae00841cd903501ee1dfc0164021800602ac0a98b010c56008201fc00301022c6c2dd8ad08077000c57087c7170500b600183530fb61f2c01f802d01022c241f68ad0805b000c1a987df0f1e1f647ed91850012033401d802d02bd00fe00185c9173100ee0018b6d176e31bc18b86a3013d00b621d910301ce3d147a88b6900b6026c3948f568043033439e80e2801f000c002802303de0044005800f059a180c45180191fb61f641338021228a005a010c32907460e6c26e806e802f228c00c8fdb0fb2005a00cc0031f622c0200bc00303ce02045b880cd005a34c2007c005004607bc3e88457008e1b8c11b80190c7d00160018021000a008401d8017001e012401f40458006136201fc00300d2282a01dc02104fa003c03080490006008438e80630e2a00ec4e3831900cd00ee010806304fa003c3f4805d00a90086010800316ad00a600187db10ba4592010c00300160084007803b0052475c01f872b066a015c02286a100d70c7c32d834c808b000c5d2403f80421a840018021001600a48eb806b007e000c18f833500da01141a6865b173101b60018a770da2190201fc0030052475c01d800b00420c7c007848b066a01b401f8f8d069d01b6194831f0c1e09ac0828805116605dc2ec82890f9a37d2035c003144227f4350805f89fa1c2a014c0210d42003c01d80290e56008438e802e80af000c550402980421a84008800b004200a402b82e5008a000c61240458bd602c426f881a805f0d0c132819b05d600bc3ad8f3f008a03ec34885bd0d71015e001831f152e0b9427e81b88053000c01d800b00420c7c014833505ca3cd427e8193188500ee01d802080a7000c38e876100120b943508a3f066a2adc4e3914b075a404201dc0030e3a1d84019c009145900be31a834704ca066c17583b31362095c37081f101260c42014c781001d008601081930015009e28490b12036431c088803a8043000c008802918c200bc0018c5f0016000c007832d0a12116462e8003066a145418b832d1fc60d4406380cb0fb21f6c3ef87dd15423f6c3df87ff0f1e1ddc3ba8161024600cc6269035021602ac0108027184900ce6dd86c3027500a6014802f8016000c18b851503c62e92014c00f0016145418b82e521ca1f647ed9151018e13aa013c0c1115e00a200bc0030c41003e0018017001e020400289d8801f005c007805d005d003e0018017001e014c0138325022a09c417488031db205dc0198057000a155402f403380061a6c00b8027001e1184035831b000a00ca035c01700c1014e001806100a60c9408a827105d23b64031817714820e6c05581af0aaa271a029c00313d6067c5b8400f802e003c029802f800600bc0138057000a01a6001831b00cf27f428a82e308f500be0018061005e04540318a41146e01541cd9101138e02ac41340638006001202ac0031482085451b402f800627ac59591d70da20af401740538006014c007801700aa009c192811505d23b640bb8057000a017e0018325138e28dc034903480af000c31d40278006009c59d405580a6005c030825d004f000c18d802713d5014e007801700ce01840298a5500a9014e001833306522dbc5b08457075a40d40558052801f005c02b805f000627ac0078b2a80af015c00b806700c60182033c01700c2019c001811505d20c9476c81770c4200141cd89c700d302ac0d74067800629944f58319004d015e00b805700ba000c12e8b3b00c70ccc03640618006282c0028b3a80af005c02b805d80ba017e001800504fe27f202ec00304fe2caa02bc003002e002c02b8a5516ad015e001805500ae115c5b740578006114402a89eb16da2dbc5a584b9019a14543f8857d09f20bd43d187a7042e1da43c783ff22050156001820f0c41014e00189eb16da2d2c066843b0a2a189a01ecfb9146d00ee6e58468806b0b940e94033800628dc52184fb11cd00be19990ed0af9009e28a87f0802f005c0018b008043)) (q (ReplayFast.packedGroup 6 0x1400780010ec21d6c015813f0046000c0988137026a0e8432380410c3231c46a18f65000e362c06080491cde01340ef81db0712099436d40499eca3d7c1f284a70dee3dba020c519162e01ec73782291116076c1c990388057000c1d0864702a2054c08b861918e2362c6a180071eca007e33c8ef2800f001c16c88371c8a1cfc7b58581052a21347488e6f1e91000600180050046007c858901b0ae200048eb8dc5026e0024276802b02a2010404b8071009500ae001801f203600046e280090bde001401191d7026e42c42b8832d0a12054c08b90c70d7a05bc348840d21760b5c16a81a10612035c1ad4001803e42c480d8571000a008c000814302920e6c015804b0fe62c5a015c0970001009e0018c608003007c0008027009204fc01590b1000a008c80d839b0fe62c5c8638049026204dc8238135001e013c196871500fe076c11d90388093406c2f790b1001e013c1968509000a008c0a88117218e05bc257903b03b608c40ea4027803e0004013802b84623bda013c01f203600042f784ed065a0014011807f0cea433c1f4816b0efd009628c87a1004d0006001801f20361764007800d001201b451f833506963d8c6a28ef70fbe09a43bb8001143216c41e286548003000c004800f1ec642c480d8571065a14240028023074200043c28815098e118486387890d7a0e640b7840d06b23dcc257835d1065007e00180050046007c053802523ae371409b802b1d2a011c3af86770cd619e42db80850092012c0b88041037e014c0384049800a008c09b815102a640ac271402b826e17043af80470316195c3028084804b007c0538005004600943ab866b0cbe02140158041028601240df804b162e01c47fc84af0b2e46340b9805385a241da025d0c70d7a1a3403340498b6a0f5c1ed84af162e463436e86bc8057007c012866b010a029c196800500460124015805120aa40d40a8804d06b20e12024c01f0b820092015c00f004a007c33b86790cd6021434d8647009e0152012c01f014e0cb438a800f000a008c3af8519004a06ec13481d1068e10944228049020e04fc0c58397005608f403e4049868e146419685090e2a05441cd81370095009600280230ebe146400f80a7001e013c196871500a6025c02483d907a216e40ea8057033a066c1a3802b02a20e6c1ac813107a60094354916680af0f4405385b903aa01dc274845508b61dfc35e848280a7029c20085670b322abc0294049800a008c3af8519003e029c007804f065a142438a809700920d1c42281d5033a066c01581510736012e1ac8131004a116c36c83f30ede1d52015c32d0e2a044c083813f005607c41cb4049800a008c04b8b17001e013c7408ee51dd60e84699804902a604fc6be8e4700b600dc04d90848093000c6688eeb02a2385c091813708ce2eb45b08be902ca2c2200fc003001e013c1968715000a008c00f8041028605241cd80570092475c6e28139011e030401580711d060e0c050804b0eae01a433e826500c201b4172808111461fc2034c00323ae075c1648df680971d7c371818b04d237da024c057003e05241cd832d0e2a0014011804b009201448b386af053211d4416850b00d20994037c00b06a61f647ed8019002101a67758eed00ca0f0c774404980961d5c00f8149000a0124132803c80cf34bc257403d801600f4008402989862eec28b802880bb000c02e404b80ae007c020800500461d7c02580510ed601c2025c00500461d7c28c8057003e05241cd81430082003c1968715011e019c13483470316004c060804b08ba14dc3a64067803e052400280488027004c06280a1072d01267758eed1dca0ef40244057812e007a024c0031dd63bb47728e170fca119c409401f801e013c1968509000a008c00f811708aa40d458b8151009a0d643e1807101460fcc63d875f094601bc1f3401f8006003c0278509000a008c03391d7026e077c0ed80d302a20684134811302a6041c01586730cfa0afc3bf83e900ae01241ab82e5003e2d2a033c00f009e0cb428480050046019c3bf805106b20e841bb815102a601a430084471baa433c2148789034901a63af804b04d201a2025c1ed0aa6116c02540699dd63bb437e806880cf019c03a807f0cfa01e4032407f801e013c0ef4079876e0d5c7ae83c11e8d01d6007804f065a1c5400280230ebe14640ef8269068e034c0ed824504761d5407881b680cf003c027800500460fa41f283950726019c037c67d03bd01b6001907880d342147408d33006e35f2033c00500461d7c225851906b205440898153020e00ac1fa901f0e52120a032c003181d01860018be915c22f1c5e980cd086a109a02fcc711de501764f58a0b13fa20cc1dc405780062f1c1728b4280ab000c8428e811dd23b9469983bb01c1014e0ea859b03bd012e28c80748093000c5e98bc706ae007a01fc00318362f1c5759193183900d64518019006a3f6c18d8fe8807b228c1a987d91fb60062018c00313d600f4520400f800a008c0078031007e1d6c02480450e56098c02583290c32047c81a8b1700e202e416185771de2476c06a404ba2ce00ea024c0030062003c4f58a0b1482012439583a5144101260018031148227ac505833500a60aec510403f8062003c19480050046084c28c81750092011401f404984c618d444580652061) (ReplayFast.packedGroup 6 0xddc0ae8301060603542d683f50206116c1824017800600a40028023001e00040a2814f1cee001c3b0875b02961464017861918e20bac00582dd066a3c4c1a787db10ba00c400c8013002e09948aa80dd0ae62ad41c44029800600140118001029e003c0a28e77000e1d843ad814b0a3200bc30c8c7105d6002c16e83351e260d3c3ed885d0062006400983e7072a056c50b9155002e10548f880c0802739bc1d085190ce219f41e78447095e1d0c0098d831e6634ec01b8e888027056402680128033000c0038005004600040a581450eb61464017800f0ec2053c30c8c7105d6002c16e83351e260d3c3ed885d00620e8432383e907ca19c4332867d088e005c00c801f004f3c047998f3900723cb200fcd911b3a35dc6d18d990b0220d200cc34702b601cc24d80a10bb9001e73b800105ba001401180ed000e1d7c00f916708aa2c5c3578729009a00a4038882d083e142c00c8e950b6e05c43fb806e8033000416e800f0086002c0368335069e1f647ed802d004e3fdc30d868304ca0062016c00313d627f42dd8a428053000407680050046007c58b804d22ce1ca435486af000e1d7c16e800f003a00f40628e8308e2063c2cf8170803f001c3af800101da051400780050046007c053866b0cee021486386bd08b61a3425684af0b82014482080af2249007e00180070ebe0004076832d0a12053c16e801f010a10b41fe8a1700820fa45e38b431432305c60e88530d46450406f8d3a803f001c3af800101da02ac007804f029e0b7434d801f00a20bac014806d066a0d3c3ef878f005a0104217867d03b20644010805c805b000c5a18b8d0b763072014c00317d22f1c5fe80291705008630980e907920f0477e401f8f12431c003875f000203b419685091cee053c0028023003e4634160817301420f941f487f5088e0fe200fc00101da0cb4284800500463bc400f877f0386013405d802c803f00140118ef1000203b40a28e6907421ca4003875f0156003c027814f02960b741f4842f0cca19f401e804304b2064402e800b00da0cd41a791990fbe1e3c01380e900b2011400f8f031e5e021c710401f8dee1b34010801e808b191c77e8f1f038e0b1c2c188310529010e175800080433bfc2af8f2a803f3bfc728879d1c39001e00080ed065a39dc0a2800f000a008c28c8007162e1dac3e89057009a1d0c00940078eae00040a280050046008400380a70802159c1124007804200040768007010a285c3ab80050046003c027814f028a0bac00f80ef089e0194020c3b706ae01041df83bb1f0501061e38e4c803f146425790bb003e127c31c904109064492010c00101da001c0428a170eae0cb4284814f000a008c01f80a705d600843a185510b9e17341c7402180020014011814f01da021401f80a7028a0bac1f08519065a12bc85d84ad07aa120c22d8083093e0084008403fa2ea0fa2003d0c70eae00040a58145029e39dc076800708020144394869b000a008c007850905ba00fc361873f00821fd403280430826113a021c357008601b419a834f10a21f72021c00314162fe42208ec08083000c12d8c0e807f12bc85d844d2082108c892401f84d22432003c789000a008c28c8509000e029c19085512176372a003c789218e001401185190a12001c0b983e507d21fd4209844a800f0cb42848005004642ec7788dcb23e2070c06081088003000c00280230002001c0a18149003e01048eb80970086459c58b82c3007d010e001861918e238cc7e08e7b0e063f140e581bf1d5a092c7714041803e001c0a18001000a008c0219167162e15dc16186b9095e150c202401580820052021c00300a5007e00180070286000400280230eb6007c8eb86e3012e00fe1ee84ae803f00043ad8761000e0014011803f003e140c22a8043025201c200fc00300021d8430c8c71003e000c0038143000218646388e5f1ebe0524712803f000a008c3ad8761001e3d9472286e31eca01141328ef2808b000c1c58ef31d8a19f42588f57056a0f0c5e38a8b168601ac60d403f812e001a017c07b20ad001e0018001001e0014011800723ae371409b804502a2054c08b861918e200fc6d28d7301b600bc06b8e0c807f000c0028023000e475c09b815102a6055c0008dc5008a1d6c81580470dc6002c00b86650cb20402003c0030002001401180070092000c0038001001e00ac00280230096015402b8f630c32105c89f856b022e2c5c7b9854302a239bc09a8137106600fc1328ef6807f351401f9039078a11dc7ad4057800600140118015009101560028023001e0004003802b0b82012a00ac5190e2e1864281811708aa2c5c23a8577002a0a62025c0031ec6012c029c6190c91012e7b3811700f61bdc7b94049a2ce1922020c5190e2e1864281811708aa2c5c03d837b003a11d400a81990ede0572015c003001a00244f589c7147e290419a86a12241001e0018001000a008c73b87610eb600ac003865f0cf201048b3805e8083146430c8417022e2c5c23a875505fe0a62003c02b000a008c000875b0ec2191c73b800f000e01040018151026e459c6388f5f1a863d9471283c9178e2d0c60b8c1b171a118c385404182a204dc28c86190a06115458b847506ca39bc83e888b1b01001e0018153022e18646388d8b1ebe350c7b283c9000d00ae00087610b82))) (q (q (ReplayFast.packedGroup 4 0x35cc7068fb301be004200bc007001e000416e80130056111c00280230002003c00382dd0056094c00d40138006001c000814f028a003c0028023009e03b4858901b00262c5c35482230fe6005c86784690065005e225864d083211a425785a503b1004e00180072162406c00080ed065a14240a78145001e001401190c70f12285c0b784af0026410489284ed083a00240bf8a188027142400390b1218e0cb43c4816f0002406c0768a17029e00fc1f486751e523d0437b8f30800f000c000814f028a052c16e800f000a008c00387610eb61464009802f0c3231c400b86770cbe19e402380191a763c941e28f18802f000c00980070002053c0a582dd001e186463882eb002e006400f80211ad60f0c6b0402187920f147d3401f9ace3ed41e38fa08033000c5e38a8b1686306c5c6833500d5005e0018c710c321d8433886650cfa0064737801f002e000c5408be9178e130c24a4017866a005c7968d3b07923c9200fc41b1fdd00660018c710c32191c00c801f004e3c9430983c91a750066001842f18e202ac0058f13066a0d3c3ed87df10ba1e3c0188021002f000c5458b43183601ac5c64013800e1d842e08003000e00140118001029605143ad8519005e31c430c87611cee053c00782eb0032004c86783e7072a00a400b850721aa) (ReplayFast.packedGroup 3 0x6f40e789eb13fa3af472b82b709c1004e00180070002053c16e800f0026006c00b861918e20bac00c40178036004c00b800f000e000416e802b029e051400280230a06115458b82871cde12bc81d82eb05ba002c0ec8335005a099401a401b8026005c00d8007000a008c8b38001001e0b74015803d04ca00ea00dc013002e003c003800105ba00ac0a2814b000a008c30c8b1706f601ec00e86b9095e00f429d83cf04ca1a1a00bc003001e001c00082dd002600ac0a78005004636d400a916718e2005c00ccfc51ae63f041e48018802f001401180070026003c00082dd005600548b3814f002e000c12980d718e2)) (q (ReplayFast.packedGroup 2 0x36007800700020b74001802b0026001401180150013459c0e7803a8007004c0038001028a03b4001901b21620cb4284800f000a008c3f98b17218e1e24200816f09da12bc89290408007004c2e08003000a008c0008145029e001c00980ed002e003400482eb0059005e00190b10d3636d4012800d0012) (q (ReplayFast.packedGroup 1 0x40038013000600240028023001e00040a2814f000e004c00182dd005600342e08619227e105c58b8543095e0bac0e7800b054e00b40549061134d) (ReplayFast.packedGroup 0 0x100c60042000c0050046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29441 : (runProg 6 (evenMask 217) (s29441,get4 s29441 0) p29441).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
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
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h24 h39 h60 h64 h76 h78 h80 h84 h103 h108
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u16 := (R u80 Z777 80)
  have u72 := (R u80 (R u78 (R u76 Z814 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u124 := (R u60 Z3052 60)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s29441 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3674,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1114,(R Z4848 u72 72),Z1114,Z1114⟩,⟨Z1936,(R Z5749 u96 96),Z1936,Z1936⟩,⟨Z2774,(R Z7155 u108 108),Z2774,Z2774⟩⟩,⟨⟨Z148,(R Z4002 u72 72),Z148,Z148⟩,⟨Z1321,(R (R Z5459 u96 96) u112 112),Z1321,Z1321⟩,⟨(R Z2184 u108 108),(R Z5865 u112 112),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2888,(R Z7501 u24 24),Z2888,Z2888⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),(R (R Z4482 u39 39) u103 103),(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨(R u93 Z1485 93),(R (R (R Z5561 u39 39) u103 103) u112 112),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2361 109),Z6580,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u60 Z3068 60),(R Z7649 u24 24),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4636 u39 39) u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1759,(R Z5657 u96 96),Z1759,Z1759⟩,⟨(R u49 Z2576 49),(R (R Z6975 u24 24) u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3352,(R Z7747 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3760,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1143,(R (R Z4871 u72 72) u112 112),Z1143,Z1143⟩,⟨Z1969,(R (R Z5789 u39 39) u103 103),Z1969,Z1969⟩,⟨Z2796,(R Z7236 u24 24),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z226 65),(R Z4034 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1356,(R (R (R Z5483 u39 39) u103 103) u112 112),Z1356,Z1356⟩,⟨Z2232,Z6128,Z2232,Z2232⟩,⟨(R u60 Z2959 60),Z7542,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u78 Z504 78),(R (R (R Z4522 u39 39) u96 96) u103 103),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u29 Z1509 29),Z5586,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2457 u16 16),Z6704,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3180 u64 64),(R (R Z7668 u24 24) u108 108),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u84 Z970 84),Z4679,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1818,(R (R Z5680 u39 39) u103 103),Z1818,Z1818⟩,⟨(R u113 Z2614 113),(R Z7030 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3460,(R Z7800 u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1179,(R (R Z4896 u72 72) u112 112),Z1179,Z1179⟩,⟨Z2049,(R Z5809 u112 112),Z2049,Z2049⟩,⟨(R Z2837 u103 103),Z7329,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4352 u112 112),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1390,(R (R Z5513 u39 39) u103 103),Z1390,Z1390⟩,⟨(R u60 Z2254 60),Z6408,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R Z2998 u124 124),Z7580,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u76 Z594 76),Z4567,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z5607 u96 96),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2511 113),(R Z6832 u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3243,(R (R Z7687 u24 24) u64 64),Z3243,Z3243⟩⟩,⟨⟨(R u84 Z1026 84),(R Z4804 u72 72),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1834,Z5707,Z1834,Z1834⟩,⟨(R u84 Z2673 84),(R Z7095 u24 24),(R u84 Z2673 84),(R u84 Z2673 84)⟩,⟨Z3531,(R (R Z7831 u64 64) u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3876,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1228 84),(R (R Z5435 u39 39) u103 103),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2136,(R (R (R Z5831 u39 39) u103 103) u112 112),Z2136,Z2136⟩,⟨Z2872,Z7351,Z2872,Z2872⟩⟩,⟨⟨Z366,Z4422,Z366,Z366⟩,⟨(R u60 Z1417 60),(R (R Z5537 u96 96) u112 112),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2316 109),Z6496,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3043,Z7625,Z3043,Z3043⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),(R Z4604 u112 112),(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5633 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2529 49),Z6860,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z7716 u108 108),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z1042,(R Z4826 u72 72),Z1042,Z1042⟩,⟨(R Z1866 u108 108),(R (R (R Z5728 u39 39) u96 96) u103 103),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2747,Z7119,Z2747,Z2747⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3708,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1121 u24 24),(R (R Z4852 u72 72) u96 96),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1946,Z5757,Z1946,Z1946⟩,⟨Z2778,(R Z7166 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),(R Z4010 u72 72),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1329,Z5466,Z1329,Z1329⟩,⟨(R Z2188 u108 108),(R Z5984 u24 24),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2893,(R Z7509 u24 24),Z2893,Z2893⟩⟩,⟨⟨(R u76 Z488 76),Z4492,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1490 93),(R Z5567 u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z6600 u64 64),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7653 u24 24) u108 108),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z4646 u39 39) u103 103),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1763,(R (R Z5664 u39 39) u103 103),Z1763,Z1763⟩,⟨(R u49 Z2586 49),(R Z6985 u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3359,(R (R Z7753 u64 64) u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3764,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1147,(R (R (R Z4876 u39 39) u72 72) u103 103),Z1147,Z1147⟩,⟨Z1974,(R (R Z5794 u39 39) u103 103),Z1974,Z1974⟩,⟨(R Z2812 u39 39),(R Z7256 u64 64),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R Z244 u77 77),(R Z4045 u72 72),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1360,Z5490,Z1360,Z1360⟩,⟨(R Z2236 u108 108),Z6192,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2978,(R (R Z7551 u64 64) u108 108),Z2978,Z2978⟩⟩,⟨⟨(R u15 Z529 15),(R Z4530 u96 96),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R (R Z5590 u39 39) u103 103),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6740,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3195,(R (R (R Z7672 u24 24) u64 64) u108 108),Z3195,Z3195⟩⟩,⟨⟨Z980,(R Z4695 u112 112),Z980,Z980⟩,⟨Z1822,(R (R Z5685 u39 39) u103 103),Z1822,Z1822⟩,⟨Z2626,(R Z7046 u108 108),Z2626,Z2626⟩,⟨Z3465,Z7806,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3827,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1184,(R Z4903 u72 72),Z1184,Z1184⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),Z5816,(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨Z2841,(R Z7333 u24 24),Z2841,Z2841⟩⟩,⟨⟨(R u15 Z302 15),Z4374,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1401,Z5523,Z1401,Z1401⟩,⟨(R u45 Z2297 45),Z6428,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3004 60),(R Z7590 u108 108),(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4583,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R (R Z1604 u79 79) u96 96),Z5619,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u113 Z2515 113),Z6840,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3254,Z7694,Z3254,Z3254⟩⟩,⟨⟨(R u84 Z1030 84),(R Z4809 u72 72),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1838,(R Z5713 u96 96),Z1838,Z1838⟩,⟨Z2705,(R Z7100 u108 108),Z2705,Z2705⟩,⟨Z3542,Z7844,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3880,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1251 u72 72) u96 96),Z5441,(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨Z2152,Z5839,Z2152,Z2152⟩,⟨Z2876,Z7364,Z2876,Z2876⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4435,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u76 Z1442 76),(R (R Z5543 u39 39) u103 103),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2322 109),Z6516,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3048 u124 124),(R Z7635 u24 24),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4616,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1723,(R Z5638 u112 112),Z1723,Z1723⟩,⟨(R u113 Z2549 113),(R (R Z6868 u64 64) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3323,Z7725,Z3323,Z3323⟩⟩,⟨⟨(R u29 Z1057 29),(R Z4831 u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1870 u108 108),(R (R Z5733 u96 96) u112 112),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2752,Z7126,Z2752,Z2752⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1128,(R (R Z4858 u72 72) u96 96),Z1128,Z1128⟩,⟨Z1953,(R (R Z5764 u39 39) u103 103),Z1953,Z1953⟩,⟨Z2782,(R Z7176 u24 24),Z2782,Z2782⟩⟩,⟨⟨(R u76 Z176 76),(R Z4016 u72 72),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1342,(R (R Z5473 u39 39) u103 103),Z1342,Z1342⟩,⟨Z2199,(R Z6004 u108 108),Z2199,Z2199⟩,⟨(R u113 Z2928 113),Z7519,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z495,Z4506,Z495,Z495⟩,⟨(R u93 Z1497 93),(R Z5572 u112 112),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u15 Z2386 15) 45),(R Z6644 u108 108),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7660 u24 24) u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z936,Z4652,Z936,Z936⟩,⟨(R Z1791 u39 39),Z5670,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2590 49),Z6998,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3397,(R Z7769 u108 108),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3774,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1167,(R (R (R Z4881 u39 39) u72 72) u103 103),Z1167,Z1167⟩,⟨Z2041,Z5798,Z2041,Z2041⟩,⟨Z2818,Z7285,Z2818,Z2818⟩⟩,⟨⟨Z263,Z4318,Z263,Z263⟩,⟨Z1374,Z5495,Z1374,Z1374⟩,⟨(R Z2240 u108 108),Z6228,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2990,(R Z7569 u24 24),Z2990,Z2990⟩⟩,⟨⟨(R u76 Z542 76),(R Z4546 u96 96),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1554 29),(R Z5598 u96 96),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2495 49),Z6809,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3207,(R (R Z7677 u24 24) u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u84 Z1017 84),(R Z4703 u112 112),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1826,(R Z5693 u112 112),Z1826,Z1826⟩,⟨(R u60 Z2645 60),Z7057,(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3495,(R Z7814 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3860,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1191,Z5424,Z1191,Z1191⟩,⟨(R u45 Z2084 45),(R (R Z5821 u39 39) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7337 u24 24),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z4390 u39 39) u103 103),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1407,(R Z5527 u112 112),Z1407,Z1407⟩,⟨(R u45 Z2302 45),(R Z6451 u24 24),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u60 Z3009 60),Z7599,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z4590 u39 39) u103 103),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5624,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2519 113),Z6848,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3260,(R Z7705 u108 108),Z3260,Z3260⟩⟩,⟨⟨(R u84 Z1034 84),(R (R Z4815 u72 72) u96 96),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1847,(R Z5718 u96 96),Z1847,Z1847⟩,⟨(R u113 Z2719 113),(R Z7109 u24 24),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3575,(R Z7852 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3885,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1281 93),(R (R Z5446 u39 39) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2159,(R Z5845 u112 112),Z2159,Z2159⟩,⟨Z2880,(R Z7381 u108 108),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z440 65),Z4447,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1469 29),Z5552,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2329,(R Z6531 u64 64),Z2329,Z2329⟩,⟨(R u60 Z3054 60),(R Z7639 u24 24),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4627 u39 39) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1736,(R Z5646 u112 112),Z1736,Z1736⟩,⟨(R u113 Z2553 113),(R Z6877 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3327,(R Z7731 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4837 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1894 u39 39),(R (R Z5738 u96 96) u112 112),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2763,Z7131,Z2763,Z2763⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3735,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1137,(R (R Z4863 u72 72) u112 112),Z1137,Z1137⟩,⟨Z1962,Z5773,Z1962,Z1962⟩,⟨Z2786,(R Z7229 u24 24),Z2786,Z2786⟩⟩,⟨⟨Z194,(R Z4026 u72 72),Z194,Z194⟩,⟨Z1350,Z5479,Z1350,Z1350⟩,⟨Z2212,Z6060,Z2212,Z2212⟩,⟨Z2942,(R Z7532 u108 108),Z2942,Z2942⟩⟩,⟨⟨(R u76 Z499 76),(R Z4513 u96 96),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1502 29),(R Z5579 u112 112),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2420 109),Z6664,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7664 u24 24),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z960 u20 20),Z4666,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1812 u103 103),(R Z5675 u112 112),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2604 113),(R Z7019 u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3417,Z7789,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3800,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1173 u24 24),(R Z4885 u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2045,Z5803,Z2045,Z2045⟩,⟨Z2831,Z7323,Z2831,Z2831⟩⟩,⟨⟨(R u78 Z281 78),(R (R Z4340 u39 39) u103 103),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1381,(R Z5502 u112 112),Z1381,Z1381⟩,⟨(R u60 Z2245 60),Z6260,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z2994 u124 124),(R Z7575 u24 24),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z554,(R (R Z4560 u39 39) u103 103),Z554,Z554⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z5602 u96 96),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2507 113),(R Z6823 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3234 u64 64),(R Z7682 u24 24),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u84 Z1021 84),Z4718,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1830,(R Z5700 u112 112),Z1830,Z1830⟩,⟨(R u84 Z2664 84),Z7087,(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3503,(R Z7825 u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3868,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1197,Z5429,Z1197,Z1197⟩,⟨(R u109 Z2116 109),(R (R Z5826 u39 39) u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2868,Z7344,Z2868,Z2868⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R Z4402 u112 112),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1411,(R Z5533 u96 96),Z1411,Z1411⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z6468 u24 24) u108 108),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3037,Z7606,Z3037,Z3037⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4596,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5628 u39 39) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2525 49),(R Z6856 u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R (R Z3311 u112 112) u124 124),Z7710,(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨(R u84 Z1038 84),(R (R Z4821 u72 72) u112 112),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1856,(R Z5724 u96 96),Z1856,Z1856⟩,⟨Z2734,(R Z7114 u24 24),Z2734,Z2734⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3994 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1293 93),Z5452,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2179,(R Z5853 u112 112),Z2179,Z2179⟩,⟨Z2884,Z7390,Z2884,Z2884⟩⟩,⟨⟨Z469,Z4466,Z469,Z469⟩,⟨(R u29 Z1476 29),Z5557,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2334 45),(R Z6544 u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u60 Z3061 60),(R Z7643 u24 24),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z900,(R (R (R Z4632 u39 39) u103 103) u112 112),Z900,Z900⟩,⟨Z1751,(R Z5653 u96 96),Z1751,Z1751⟩,⟨(R u113 Z2557 113),Z6951,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3337,Z7735,Z3337,Z3337⟩⟩,⟨⟨Z1095,(R (R (R Z4841 u39 39) u72 72) u103 103),Z1095,Z1095⟩,⟨(R Z1920 u103 103),(R (R Z5743 u96 96) u112 112),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2770,(R Z7145 u108 108),Z2770,Z2770⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3675,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1116 u24 24),(R (R Z4849 u72 72) u96 96),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1937,(R Z5752 u96 96),Z1937,Z1937⟩,⟨Z2775,(R (R Z7157 u64 64) u108 108),Z2775,Z2775⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4005 u72 72) u96 96),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1322,(R Z5462 u96 96),Z1322,Z1322⟩,⟨(R Z2185 u108 108),(R Z5868 u112 112),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2889,(R Z7503 u24 24),Z2889,Z2889⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4484 u39 39) u103 103),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1486 93),(R (R Z5562 u39 39) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6584,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u60 Z3072 60),(R Z7650 u24 24),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z4642 u39 39) u103 103),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1760,(R (R Z5658 u96 96) u112 112),Z1760,Z1760⟩,⟨(R u49 Z2577 49),(R Z6979 u24 24),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3353,(R Z7748 u108 108),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3761,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1144,(R Z4872 u72 72),Z1144,Z1144⟩,⟨Z1971,(R (R Z5790 u39 39) u103 103),Z1971,Z1971⟩,⟨Z2802,(R (R Z7237 u24 24) u64 64),Z2802,Z2802⟩⟩,⟨⟨(R u65 Z227 65),(R Z4036 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1357,(R (R Z5486 u39 39) u103 103),Z1357,Z1357⟩,⟨Z2233,Z6136,Z2233,Z2233⟩,⟨(R u60 Z2962 60),Z7543,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z512,(R (R (R Z4523 u39 39) u96 96) u103 103),Z512,Z512⟩,⟨(R u93 Z1531 93),(R Z5587 u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6712 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3181 u64 64),(R (R Z7669 u24 24) u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u84 Z971 84),Z4687,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1819,(R (R Z5681 u39 39) u103 103),Z1819,Z1819⟩,⟨(R u113 Z2615 113),Z7031,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3462,(R Z7801 u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3824,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1180,(R (R Z4897 u72 72) u112 112),Z1180,Z1180⟩,⟨Z2050,(R Z5810 u112 112),Z2050,Z2050⟩,⟨(R Z2838 u103 103),Z7330,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u78 Z293 78),Z4362,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1393,Z5515,Z1393,Z1393⟩,⟨(R u60 Z2256 60),Z6412,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z2999,(R Z7581 u108 108),Z2999,Z2999⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4568,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1590 93),(R Z5612 u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2512 113),Z6836,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3244,Z7688,Z3244,Z3244⟩⟩,⟨⟨(R u84 Z1027 84),(R (R (R Z4805 u39 39) u72 72) u103 103),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1835,(R (R (R Z5709 u39 39) u96 96) u103 103),Z1835,Z1835⟩,⟨(R Z2675 u124 124),Z7096,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3534,Z7835,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3877,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1231,Z5437,Z1231,Z1231⟩,⟨Z2149,(R (R Z5833 u39 39) u103 103),Z2149,Z2149⟩,⟨Z2873,(R Z7352 u64 64),Z2873,Z2873⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4426 u96 96),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u60 Z1420 60),(R Z5538 u96 96),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2318 109),Z6500,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3044,(R Z7631 u64 64),Z3044,Z3044⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z4605,(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5634,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2530 49),(R Z6862 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3317,(R (R Z7717 u64 64) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4827 u72 72) u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1867,(R (R (R Z5730 u39 39) u96 96) u103 103),Z1867,Z1867⟩,⟨Z2748,Z7120,Z2748,Z2748⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3710,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1124,(R (R (R Z4854 u72 72) u96 96) u112 112),Z1124,Z1124⟩,⟨Z1947,(R (R Z5761 u39 39) u103 103),Z1947,Z1947⟩,⟨Z2779,(R Z7169 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),(R Z4012 u72 72),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1330,(R Z5468 u112 112),Z1330,Z1330⟩,⟨Z2189,Z5988,Z2189,Z2189⟩,⟨(R u49 Z2895 49),(R Z7510 u24 24),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4494 u112 112),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1492 93),Z5568,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2382,(R Z6603 u108 108),Z2382,Z2382⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7654 u24 24),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z926,(R (R Z4647 u39 39) u103 103),Z926,Z926⟩,⟨(R Z1787 u39 39),Z5666,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2587 49),Z6989,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3373,(R Z7758 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3767,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1148,(R (R (R Z4877 u39 39) u72 72) u103 103),Z1148,Z1148⟩,⟨Z1975,(R (R Z5795 u39 39) u103 103),Z1975,Z1975⟩,⟨(R Z2813 u39 39),(R Z7258 u108 108),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z247,(R Z4046 u72 72),Z247,Z247⟩,⟨Z1368,Z5492,Z1368,Z1368⟩,⟨(R Z2237 u108 108),Z6200,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2979,Z7559,Z2979,Z2979⟩⟩,⟨⟨(R u15 Z531 15),(R Z4531 u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u93 Z1535 93),(R Z5593 u112 112),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2490 49),Z6766,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3196,(R Z7673 u24 24),Z3196,Z3196⟩⟩,⟨⟨Z981,(R Z4696 u112 112),Z981,Z981⟩,⟨Z1823,(R (R Z5686 u39 39) u103 103),Z1823,Z1823⟩,⟨Z2628,Z7047,Z2628,Z2628⟩,⟨Z3488,(R Z7807 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3829,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1186,Z5419,Z1186,Z1186⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R Z5817 u39 39) u103 103),(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,⟨Z2843,(R Z7334 u24 24),Z2843,Z2843⟩⟩,⟨⟨(R u15 Z305 15),(R Z4377 u96 96),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1402,(R (R Z5524 u39 39) u103 103),Z1402,Z1402⟩,⟨(R u45 Z2298 45),Z6436,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3005 60),(R Z7596 u64 64),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4584,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5620 u112 112),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2516 113),(R Z6841 u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3255,(R Z7696 u64 64),Z3255,Z3255⟩⟩,⟨⟨(R u84 Z1031 84),(R Z4811 u72 72),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1839,(R Z5715 u96 96),Z1839,Z1839⟩,⟨(R u113 Z2708 113),Z7101,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3564,Z7846,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1254,Z5442,Z1254,Z1254⟩,⟨Z2156,Z5841,Z2156,Z2156⟩,⟨Z2877,(R Z7370 u108 108),Z2877,Z2877⟩⟩,⟨⟨Z406,(R (R Z4439 u39 39) u103 103),Z406,Z406⟩,⟨(R u84 (R u76 Z1447 76) 84),(R Z5546 u112 112),(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨(R u109 Z2323 109),Z6520,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3049 u124 124),(R (R Z7636 u24 24) u108 108),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4619,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1729,Z5639,Z1729,Z1729⟩,⟨(R u113 Z2550 113),Z6871,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3324,Z7727,Z3324,Z3324⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4833 u72 72) u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1871,(R Z5734 u96 96),Z1871,Z1871⟩,⟨Z2754,(R Z7127 u64 64),Z2754,Z2754⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3726,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1133,(R Z4859 u72 72),Z1133,Z1133⟩,⟨Z1954,(R (R Z5766 u39 39) u103 103),Z1954,Z1954⟩,⟨Z2783,Z7207,Z2783,Z2783⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),(R (R (R Z4018 u39 39) u72 72) u103 103),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1343,Z5474,Z1343,Z1343⟩,⟨Z2209,Z6008,Z2209,Z2209⟩,⟨(R u113 Z2933 113),(R Z7521 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u78 (R u76 Z496 76) 78),Z4510,(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5573,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2394 45),(R Z6648 u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7661 u24 24),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z957 u20 20),(R Z4654 u112 112),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1799,Z5671,Z1799,Z1799⟩,⟨(R u49 Z2591 49),(R Z7009 u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3399,Z7770,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3793,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1169 u24 24),(R (R (R Z4882 u39 39) u72 72) u103 103),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2042,Z5800,Z2042,Z2042⟩,⟨Z2820,(R Z7291 u64 64),Z2820,Z2820⟩⟩,⟨⟨(R Z268 u14 14),Z4322,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1376,Z5498,Z1376,Z1376⟩,⟨Z2241,Z6244,Z2241,Z2241⟩,⟨Z2991,(R Z7570 u24 24),Z2991,Z2991⟩⟩,⟨⟨(R u76 Z546 76),(R Z4550 u96 96),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1555 29),(R Z5599 u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2497 49),(R Z6818 u24 24),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3208,(R Z7679 u24 24),Z3208,Z3208⟩⟩,⟨⟨(R u84 Z1018 84),(R Z4704 u112 112),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1827,Z5694,Z1827,Z1827⟩,⟨(R Z2651 u20 20),Z7060,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3496,(R Z7816 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1193,Z5425,Z1193,Z1193⟩,⟨(R u45 Z2090 45),(R (R Z5822 u39 39) u103 103),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7340 u24 24),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R Z4391 u39 39) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1408,Z5528,Z1408,Z1408⟩,⟨(R u45 Z2303 45),(R Z6452 u24 24),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3011,Z7603,Z3011,Z3011⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (R Z4591 u39 39) u103 103),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5625 u39 39) u103 103),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2521 113),(R Z6849 u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3261,Z7706,Z3261,Z3261⟩⟩,⟨⟨(R u84 Z1035 84),(R Z4817 u72 72),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1848,(R (R Z5720 u96 96) u112 112),Z1848,Z1848⟩,⟨(R u113 Z2720 113),(R Z7110 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3886,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1286 93),Z5447,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2162,Z5848,Z2162,Z2162⟩,⟨Z2881,(R (R Z7382 u64 64) u108 108),Z2881,Z2881⟩⟩,⟨⟨(R u65 Z446 65),(R Z4450 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1470 29),Z5553,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2330 45),(R Z6532 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u60 Z3055 60),(R Z7640 u24 24),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4628 u39 39) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1737,Z5648,Z1737,Z1737⟩,⟨(R u113 Z2554 113),(R Z6882 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3328,(R Z7732 u64 64),Z3328,Z3328⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z4838 u72 72) u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1905 109),(R Z5739 u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2764,Z7137,Z2764,Z2764⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1139,(R Z4864 u72 72),Z1139,Z1139⟩,⟨Z1963,(R Z5781 u112 112),Z1963,Z1963⟩,⟨Z2787,(R (R Z7231 u24 24) u108 108),Z2787,Z2787⟩⟩,⟨⟨(R u1 Z195 1),(R Z4027 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1353,Z5480,Z1353,Z1353⟩,⟨Z2229,Z6068,Z2229,Z2229⟩,⟨Z2946,(R Z7539 u108 108),Z2946,Z2946⟩⟩,⟨⟨(R u76 Z501 76),(R Z4518 u96 96),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1504 29),(R Z5580 u112 112),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),Z6668,(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7665 u24 24),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u84 Z967 84),Z4668,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1814 u103 103),Z5676,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2605 113),(R (R Z7021 u64 64) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3418,(R Z7797 u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3801,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1175,(R Z4887 u72 72),Z1175,Z1175⟩,⟨Z2046,Z5805,Z2046,Z2046⟩,⟨(R Z2834 u103 103),Z7324,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u78 Z282 78),Z4342,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1382,Z5504,Z1382,Z1382⟩,⟨Z2247,(R Z6268 u108 108),Z2247,Z2247⟩,⟨(R Z2995 u124 124),(R Z7576 u24 24),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z558,Z4562,Z558,Z558⟩,⟨(R u29 Z1566 29),(R (R Z5603 u96 96) u112 112),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2508 113),(R Z6826 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3235 u64 64),(R Z7683 u24 24),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u84 Z1022 84),Z4730,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1831,(R Z5701 u112 112),Z1831,Z1831⟩,⟨Z2666,(R Z7088 u108 108),Z2666,Z2666⟩,⟨Z3505,(R (R Z7826 u64 64) u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3873,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1198,Z5430,Z1198,Z1198⟩,⟨(R u109 Z2121 109),(R (R Z5827 u39 39) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2869,(R Z7346 u108 108),Z2869,Z2869⟩⟩,⟨⟨Z354,Z4406,Z354,Z354⟩,⟨Z1412,(R (R (R Z5534 u39 39) u96 96) u103 103),Z1412,Z1412⟩,⟨(R u109 Z2313 109),(R Z6472 u24 24),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3038,Z7610,Z3038,Z3038⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z4599,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5630 u39 39) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2526 49),Z6857,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7711 u64 64),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u84 Z1039 84),(R Z4822 u72 72),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1860,(R (R (R Z5725 u39 39) u96 96) u103 103),Z1860,Z1860⟩,⟨Z2737,(R Z7115 u24 24),Z2737,Z2737⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3998 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1304,Z5453,Z1304,Z1304⟩,⟨Z2180,(R Z5855 u112 112),Z2180,Z2180⟩,⟨Z2885,(R Z7396 u64 64),Z2885,Z2885⟩⟩,⟨⟨Z479,(R Z4470 u96 96),Z479,Z479⟩,⟨(R u29 Z1477 29),Z5558,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2335 45),Z6548,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u60 Z3062 60),(R Z7644 u24 24),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z901,(R (R Z4633 u39 39) u103 103),Z901,Z901⟩,⟨Z1752,(R Z5654 u96 96),Z1752,Z1752⟩,⟨(R u113 Z2558 113),Z6960,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3339,(R Z7740 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z1101,(R Z4842 u72 72),Z1101,Z1101⟩,⟨Z1924,(R (R Z5745 u96 96) u112 112),Z1924,Z1924⟩,⟨Z2771,Z7146,Z2771,Z2771⟩,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3679,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1118 u24 24),(R (R Z4850 u72 72) u96 96),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1940,(R (R Z5753 u39 39) u103 103),Z1940,Z1940⟩,⟨Z2776,(R Z7162 u64 64),Z2776,Z2776⟩⟩,⟨⟨(R Z163 u12 12),(R (R Z4006 u72 72) u96 96),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1327,(R Z5463 u96 96),Z1327,Z1327⟩,⟨(R Z2186 u108 108),Z5871,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2891,(R Z7504 u24 24),Z2891,Z2891⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),Z4486,(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R u93 Z1488 93),(R (R Z5564 u39 39) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2363 109),Z6588,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7651 u24 24) u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z4643 u39 39) u103 103),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1761,(R Z5661 u96 96),Z1761,Z1761⟩,⟨(R u49 Z2578 49),(R (R Z6981 u24 24) u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3355,(R Z7749 u108 108),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3762,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1145,(R Z4874 u72 72),Z1145,Z1145⟩,⟨Z1972,(R (R (R Z5791 u39 39) u103 103) u112 112),Z1972,Z1972⟩,⟨(R Z2810 u39 39),Z7245,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4041 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1358,Z5488,Z1358,Z1358⟩,⟨Z2234,Z6148,Z2234,Z2234⟩,⟨Z2964,Z7544,Z2964,Z2964⟩⟩,⟨⟨(R u15 Z524 15),(R (R (R Z4524 u39 39) u96 96) u103 103),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5588,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6719 u24 24),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3182 u64 64),(R (R Z7670 u24 24) u108 108),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u84 Z972 84),Z4691,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1820,(R (R (R Z5682 u39 39) u103 103) u112 112),Z1820,Z1820⟩,⟨(R u113 Z2616 113),(R Z7035 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3463,(R (R Z7802 u64 64) u108 108),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3825,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1181,(R Z4899 u72 72),Z1181,Z1181⟩,⟨(R Z2051 u39 39),Z5812,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R Z2839 u103 103),(R Z7331 u64 64),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z296 u72 72),Z4366,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1395,(R Z5516 u112 112),Z1395,Z1395⟩,⟨(R u60 Z2259 60),Z6416,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3000 60),Z7585,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4576,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1592 93),(R (R Z5617 u39 39) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2513 113),(R Z6838 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3245,Z7689,Z3245,Z3245⟩⟩,⟨⟨(R u84 Z1028 84),(R Z4806 u72 72),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1836,(R Z5710 u96 96),Z1836,Z1836⟩,⟨(R u49 Z2682 49),Z7098,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3536,(R Z7841 u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3878,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1234 84),(R Z5438 u112 112),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2150,(R (R Z5834 u39 39) u103 103),Z2150,Z2150⟩,⟨Z2874,(R Z7361 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4430,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u60 Z1426 60),(R Z5540 u96 96),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2319 109),(R Z6508 u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3046 u124 124),(R Z7633 u24 24),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4606,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5636,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2531 49),(R Z6863 u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3319,Z7720,Z3319,Z3319⟩⟩,⟨⟨(R u29 Z1050 29),(R Z4829 u72 72),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1868 u108 108),(R (R (R Z5731 u39 39) u96 96) u103 103),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2749,(R Z7121 u108 108),Z2749,Z2749⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3716,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1125,(R (R Z4855 u72 72) u96 96),Z1125,Z1125⟩,⟨Z1948,(R (R Z5762 u39 39) u103 103),Z1948,Z1948⟩,⟨Z2780,(R Z7171 u64 64),Z2780,Z2780⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),(R Z4014 u72 72),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1337,Z5471,Z1337,Z1337⟩,⟨Z2197,Z5992,Z2197,Z2197⟩,⟨(R u113 Z2921 113),(R (R Z7511 u24 24) u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u78 Z491 78),(R Z4495 u112 112),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u93 Z1493 93),Z5570,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2383 45),Z6608,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7657 u24 24),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z927,(R (R Z4648 u39 39) u103 103),Z927,Z927⟩,⟨(R Z1788 u39 39),(R Z5667 u112 112),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2588 49),(R Z6991 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3375,Z7761,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z35,Z3769,Z35,Z35⟩,⟨Z1160,(R (R (R (R Z4878 u39 39) u72 72) u103 103) u112 112),Z1160,Z1160⟩,⟨Z1976,Z5796,Z1976,Z1976⟩,⟨Z2815,(R Z7264 u64 64),Z2815,Z2815⟩⟩,⟨⟨Z250,(R Z4047 u72 72),Z250,Z250⟩,⟨Z1369,Z5493,Z1369,Z1369⟩,⟨(R Z2238 u108 108),(R Z6208 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2982,(R Z7565 u64 64),Z2982,Z2982⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4534 u96 96) u112 112),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5596,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u49 Z2493 49),Z6770,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3205,(R Z7675 u24 24),Z3205,Z3205⟩⟩,⟨⟨Z988,(R Z4701 u112 112),Z988,Z988⟩,⟨Z1824,(R Z5688 u112 112),Z1824,Z1824⟩,⟨(R u60 Z2633 60),Z7055,(R u60 Z2633 60),(R u60 Z2633 60)⟩,⟨Z3489,Z7810,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1187,(R Z5420 u96 96),Z1187,Z1187⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z5818 u39 39) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,⟨Z2846,(R Z7335 u24 24),Z2846,Z2846⟩⟩,⟨⟨(R u15 Z308 15),(R Z4378 u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1404,Z5525,Z1404,Z1404⟩,⟨(R u45 Z2299 45),Z6440,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 Z3006 60),Z7597,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u76 Z605 76),Z4587,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5621,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2517 113),Z6842,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3258,(R Z7698 u108 108),Z3258,Z3258⟩⟩,⟨⟨(R u84 Z1032 84),(R Z4812 u72 72),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1844,(R Z5716 u96 96),Z1844,Z1844⟩,⟨(R u113 Z2713 113),Z7105,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3566,(R Z7848 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3882,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1255 29),(R Z5443 u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2157,Z5842,Z2157,Z2157⟩,⟨Z2878,(R Z7376 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4440 u39 39) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u84 (R u76 Z1453 76) 84),Z5549,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u109 Z2325 109),Z6524,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3050 u124 124),(R Z7637 u24 24),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4623 u39 39) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1730,(R Z5643 u112 112),Z1730,Z1730⟩,⟨(R u113 Z2551 113),(R Z6873 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3325,(R Z7729 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4834 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z1879 45),(R Z5736 u96 96),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2757,Z7129,Z2757,Z2757⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3729,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1134,(R (R (R Z4860 u39 39) u72 72) u103 103),Z1134,Z1134⟩,⟨Z1957,(R (R Z5767 u39 39) u103 103),Z1957,Z1957⟩,⟨Z2784,Z7219,Z2784,Z2784⟩⟩,⟨⟨(R u76 Z182 76),(R (R (R Z4019 u39 39) u72 72) u103 103),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1348,Z5475,Z1348,Z1348⟩,⟨Z2210,Z6024,Z2210,Z2210⟩,⟨(R u113 Z2934 113),Z7523,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 (R u76 Z497 76) 78),Z4511,(R u78 (R u76 Z497 76) 78),(R u78 (R u76 Z497 76) 78)⟩,⟨Z1500,Z5576,Z1500,Z1500⟩,⟨(R u45 (R u15 Z2395 15) 45),(R (R Z6652 u64 64) u108 108),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7662 u24 24),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z958 u20 20),(R Z4656 u112 112),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1800,(R (R Z5672 u39 39) u103 103),Z1800,Z1800⟩,⟨(R u113 Z2602 113),(R Z7015 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3412,(R Z7776 u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3794,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1170 u24 24),(R Z4883 u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2043,Z5801,Z2043,Z2043⟩,⟨Z2822,Z7312,Z2822,Z2822⟩⟩,⟨⟨(R Z271 u14 14),(R Z4326 u96 96),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1377,(R Z5499 u112 112),Z1377,Z1377⟩,⟨Z2243,(R Z6248 u24 24),Z2243,Z2243⟩,⟨Z2992,(R (R Z7571 u24 24) u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u76 Z547 76),Z4556,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R (R (R Z5600 u39 39) u96 96) u103 103),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u49 Z2505 49),(R Z6821 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3209,(R Z7680 u24 24),Z3209,Z3209⟩⟩,⟨⟨(R u84 Z1019 84),(R Z4706 u112 112),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1828,Z5697,Z1828,Z1828⟩,⟨Z2660,(R Z7061 u108 108),Z2660,Z2660⟩,⟨Z3498,(R Z7820 u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z87,Z3864,Z87,Z87⟩,⟨Z1195,(R Z5426 u112 112),Z1195,Z1195⟩,⟨(R u109 Z2110 109),(R (R (R Z5823 u39 39) u103 103) u112 112),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7341 u24 24),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4392 u39 39) u103 103),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1409,Z5531,Z1409,Z1409⟩,⟨(R u45 Z2304 45),(R Z6456 u24 24),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3016,(R Z7604 u64 64),Z3016,Z3016⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R Z4592 u39 39) u103 103),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5626 u39 39) u103 103),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨Z2522,Z6850,Z2522,Z2522⟩,⟨Z3263,Z7707,Z3263,Z3263⟩⟩,⟨⟨(R u84 Z1036 84),(R (R (R Z4818 u39 39) u72 72) u103 103),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1850,(R Z5721 u96 96),Z1850,Z1850⟩,⟨(R u113 Z2726 113),(R (R Z7111 u24 24) u108 108),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3959,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1287 93),Z5448,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2170,Z5849,Z2170,Z2170⟩,⟨Z2882,Z7386,Z2882,Z2882⟩⟩,⟨⟨(R Z455 u77 77),(R Z4451 u112 112),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1472 29),(R Z5554 u112 112),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2331 45),Z6536,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u60 Z3056 60),(R Z7641 u24 24),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4630 u39 39) u103 103) u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1749,Z5649,Z1749,Z1749⟩,⟨(R u113 Z2555 113),(R Z6889 u24 24),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3333,Z7733,Z3333,Z3333⟩⟩,⟨⟨(R u93 Z1088 93),(R Z4839 u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z1906 109),(R Z5741 u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2768,(R Z7138 u108 108),Z2768,Z2768⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3758,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1140,(R (R (R Z4868 u39 39) u72 72) u103 103),Z1140,Z1140⟩,⟨Z1966,(R Z5782 u112 112),Z1966,Z1966⟩,⟨Z2791,(R Z7232 u24 24),Z2791,Z2791⟩⟩,⟨⟨(R u1 Z207 1),(R Z4028 u72 72),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1354,(R (R Z5481 u39 39) u103 103),Z1354,Z1354⟩,⟨Z2230,Z6080,Z2230,Z2230⟩,⟨Z2953,Z7540,Z2953,Z2953⟩⟩,⟨⟨(R u78 Z502 78),(R Z4519 u96 96),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u29 Z1505 29),Z5582,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2446,Z6696,Z2446,Z2446⟩,⟨Z3158,(R (R Z7666 u24 24) u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u84 Z968 84),Z4670,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1815,Z5678,Z1815,Z1815⟩,⟨(R u113 Z2612 113),Z7024,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3422,(R Z7798 u108 108),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3813,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1177,(R Z4888 u72 72),Z1177,Z1177⟩,⟨Z2047,Z5806,Z2047,Z2047⟩,⟨Z2835,(R Z7325 u108 108),Z2835,Z2835⟩⟩,⟨⟨Z283,Z4347,Z283,Z283⟩,⟨Z1383,Z5505,Z1383,Z1383⟩,⟨(R u60 Z2248 60),Z6288,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z2996 u124 124),(R (R Z7577 u24 24) u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z564 u79 79),Z4564,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z5604 u96 96),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2509 113),(R (R Z6828 u24 24) u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3237,(R (R Z7684 u24 24) u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u84 Z1024 84),(R Z4801 u72 72),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1832,Z5703,Z1832,Z1832⟩,⟨(R u84 Z2667 84),Z7089,(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3506,(R (R Z7829 u64 64) u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3874,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1199,(R Z5432 u96 96),Z1199,Z1199⟩,⟨(R u109 Z2122 109),(R (R (R Z5828 u39 39) u103 103) u112 112),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2870,Z7347,Z2870,Z2870⟩⟩,⟨⟨Z357,Z4414,Z357,Z357⟩,⟨Z1413,(R Z5535 u96 96),Z1413,Z1413⟩,⟨(R u109 Z2314 109),(R Z6484 u24 24),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3041,(R Z7611 u64 64),Z3041,Z3041⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z4602 u112 112),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5631 u39 39) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2527 49),Z6858,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7712 u108 108),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨(R u84 Z1040 84),(R Z4824 u72 72),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1863,(R (R (R Z5726 u39 39) u96 96) u103 103),Z1863,Z1863⟩,⟨Z2743,(R (R Z7117 u24 24) u64 64),Z2743,Z2743⟩,Z3616⟩⟩,⟨⟨⟨Z139,(R Z3999 u72 72),Z139,Z139⟩,⟨Z1307,(R (R (R Z5456 u39 39) u96 96) u103 103),Z1307,Z1307⟩,⟨Z2182,Z5859,Z2182,Z2182⟩,⟨Z2886,Z7490,Z2886,Z2886⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z4474,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z5559 u39 39) u103 103),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2337 45),Z6564,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u60 Z3066 60),(R (R Z7645 u24 24) u108 108),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4634 u39 39) u103 103),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1753,(R (R (R Z5655 u39 39) u96 96) u103 103),Z1753,Z1753⟩,⟨Z2574,(R Z6971 u24 24),Z2574,Z2574⟩,⟨Z3341,(R Z7741 u108 108),Z3341,Z3341⟩⟩,⟨⟨Z1102,(R (R Z4844 u72 72) u112 112),Z1102,Z1102⟩,⟨Z1930,(R (R Z5746 u96 96) u112 112),Z1930,Z1930⟩,⟨Z2772,(R Z7151 u64 64),Z2772,Z2772⟩,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3691,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1119 u24 24),(R (R (R (R Z4851 u39 39) u72 72) u96 96) u103 103),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1943,Z5754,Z1943,Z1943⟩,⟨Z2777,Z7165,Z2777,Z2777⟩⟩,⟨⟨(R Z164 u20 20),(R (R Z4007 u72 72) u96 96),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1328,(R (R Z5465 u39 39) u103 103),Z1328,Z1328⟩,⟨Z2187,Z5980,Z2187,Z2187⟩,⟨Z2892,(R (R Z7505 u24 24) u108 108),Z2892,Z2892⟩⟩,⟨⟨(R u78 (R u76 Z486 76) 78),Z4491,(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,⟨(R u93 Z1489 93),(R (R Z5565 u39 39) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6596,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7652 u24 24),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z4644 u39 39) u103 103),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1762,(R Z5662 u96 96),Z1762,Z1762⟩,⟨(R u49 Z2579 49),Z6984,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3357,(R Z7750 u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1146,(R Z4875 u72 72),Z1146,Z1146⟩,⟨Z1973,(R (R Z5792 u39 39) u103 103),Z1973,Z1973⟩,⟨(R Z2811 u39 39),(R Z7247 u64 64),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4042 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1359,(R Z5489 u112 112),Z1359,Z1359⟩,⟨Z2235,Z6184,Z2235,Z2235⟩,⟨Z2965,(R Z7545 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z525 15),(R Z4526 u96 96),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u93 Z1533 93),Z5589,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6736 u24 24),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3183,(R (R Z7671 u24 24) u108 108),Z3183,Z3183⟩⟩,⟨⟨Z979,(R Z4694 u112 112),Z979,Z979⟩,⟨Z1821,(R (R Z5683 u39 39) u103 103),Z1821,Z1821⟩,⟨(R u113 Z2617 113),Z7045,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3464,Z7805,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3826,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1182,(R Z4900 u72 72),Z1182,Z1182⟩,⟨Z2068,Z5813,Z2068,Z2068⟩,⟨Z2840,(R Z7332 u24 24),Z2840,Z2840⟩⟩,⟨⟨Z300,Z4370,Z300,Z300⟩,⟨Z1396,(R Z5521 u96 96),Z1396,Z1396⟩,⟨(R Z2264 u12 12),(R Z6424 u108 108),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u60 Z3002 60),Z7589,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u76 Z599 76),Z4582,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1594 93),Z5618,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2514 113),Z6839,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3246,(R Z7690 u108 108),Z3246,Z3246⟩⟩,⟨⟨(R u84 Z1029 84),(R (R Z4808 u72 72) u112 112),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1837,(R (R Z5712 u96 96) u112 112),Z1837,Z1837⟩,⟨(R u49 Z2693 49),Z7099,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3540,(R Z7842 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3879,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1240 84),Z5439,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2151,(R (R Z5837 u39 39) u103 103),Z2151,Z2151⟩,⟨Z2875,(R Z7363 u108 108),Z2875,Z2875⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4434,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u84 Z1441 84),(R Z5541 u96 96),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2320 109),Z6512,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3047 u124 124),(R Z7634 u24 24),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z830,Z4607,Z830,Z830⟩,⟨Z1712,Z5637,Z1712,Z1712⟩,⟨(R u49 Z2532 49),(R Z6866 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3320,(R Z7722 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R u29 Z1051 29),(R (R (R Z4830 u39 39) u72 72) u103 103),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1869 u108 108),(R Z5732 u96 96),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2750,Z7122,Z2750,Z2750⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3719,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1127,(R (R Z4857 u72 72) u96 96),Z1127,Z1127⟩,⟨Z1950,(R (R (R Z5763 u39 39) u103 103) u112 112),Z1950,Z1950⟩,⟨Z2781,(R Z7172 u64 64),Z2781,Z2781⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),(R Z4015 u72 72),(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1341,Z5472,Z1341,Z1341⟩,⟨Z2198,Z5996,Z2198,Z2198⟩,⟨(R u113 Z2927 113),Z7514,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u78 Z492 78),Z4498,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u93 Z1495 93),Z5571,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2385 45),(R Z6632 u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7659 u24 24) u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z934,Z4651,Z934,Z934⟩,⟨Z1789,Z5668,Z1789,Z1789⟩,⟨(R u49 Z2589 49),(R Z6994 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3395,(R Z7767 u64 64),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3773,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1166,(R (R (R Z4879 u39 39) u72 72) u103 103),Z1166,Z1166⟩,⟨Z2030,(R Z5797 u112 112),Z2030,Z2030⟩,⟨Z2817,(R Z7271 u64 64),Z2817,Z2817⟩⟩,⟨⟨Z251,Z4314,Z251,Z251⟩,⟨Z1370,(R Z5494 u112 112),Z1370,Z1370⟩,⟨(R Z2239 u108 108),Z6212,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2989,(R Z7567 u24 24),Z2989,Z2989⟩⟩,⟨⟨(R u76 Z541 76),(R Z4538 u96 96),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1553,Z5597,Z1553,Z1553⟩,⟨(R u49 Z2494 49),Z6798,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3206,(R Z7676 u24 24),Z3206,Z3206⟩⟩,⟨⟨(R u84 Z1016 84),(R Z4702 u112 112),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1825,Z5691,Z1825,Z1825⟩,⟨(R u60 Z2639 60),(R Z7056 u24 24),(R u60 Z2639 60),(R u60 Z2639 60)⟩,⟨Z3493,(R Z7811 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1190,(R (R Z5423 u39 39) u103 103),Z1190,Z1190⟩,⟨(R (R Z2082 u72 72) u112 112),(R (R Z5819 u39 39) u103 103),(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z7336 u24 24) u108 108),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u15 Z314 15),Z4386,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1406,Z5526,Z1406,Z1406⟩,⟨(R u45 Z2300 45),Z6444,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u60 Z3007 60),(R Z7598 u108 108),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4588,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5623,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2518 113),(R Z6847 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3259,(R Z7704 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u84 Z1033 84),(R Z4814 u72 72),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1845,(R (R (R Z5717 u39 39) u96 96) u103 103),Z1845,Z1845⟩,⟨(R u113 Z2714 113),(R Z7107 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3572,(R Z7850 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3883,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1261 29),Z5445,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2158,(R Z5843 u112 112),Z2158,Z2158⟩,⟨Z2879,(R Z7377 u108 108),Z2879,Z2879⟩⟩,⟨⟨(R u65 Z434 65),Z4442,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1468 29),(R (R Z5551 u39 39) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6528,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3051,(R Z7638 u24 24),Z3051,Z3051⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4624 u39 39) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1735,(R Z5645 u112 112),Z1735,Z1735⟩,⟨(R u113 Z2552 113),Z6876,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3326,Z7730,Z3326,Z3326⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4836 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 Z1880 45),(R Z5737 u96 96),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2762,(R Z7130 u108 108),Z2762,Z2762⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3733,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1135,(R Z4861 u72 72),Z1135,Z1135⟩,⟨Z1960,(R Z5769 u112 112),Z1960,Z1960⟩,⟨Z2785,(R Z7227 u24 24),Z2785,Z2785⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),(R (R (R Z4020 u39 39) u72 72) u103 103),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1349,(R Z5476 u112 112),Z1349,Z1349⟩,⟨Z2211,Z6052,Z2211,Z2211⟩,⟨(R u113 Z2939 113),Z7531,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u78 (R u76 Z498 76) 78),Z4512,(R u78 (R u76 Z498 76) 78),(R u78 (R u76 Z498 76) 78)⟩,⟨(R u29 Z1501 29),(R Z5577 u112 112),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z6660,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7663 u24 24),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z959 u20 20),Z4657,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1811,Z5673,Z1811,Z1811⟩,⟨(R u113 Z2603 113),(R Z7017 u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3413,(R (R Z7781 u64 64) u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3799,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1172 u24 24),(R (R Z4884 u72 72) u112 112),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2044,(R Z5802 u112 112),Z2044,Z2044⟩,⟨Z2828,(R Z7320 u24 24),Z2828,Z2828⟩⟩,⟨⟨(R Z273 u14 14),Z4330,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1380,(R Z5501 u112 112),Z1380,Z1380⟩,⟨Z2244,Z6252,Z2244,Z2244⟩,⟨(R Z2993 u124 124),(R Z7572 u24 24),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4559 u39 39) u103 103),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1557 29),(R Z5601 u96 96),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2506 113),(R (R Z6822 u24 24) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3211,(R (R Z7681 u24 24) u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u84 Z1020 84),Z4714,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1829,(R Z5698 u112 112),Z1829,Z1829⟩,⟨(R u84 Z2661 84),Z7062,(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3500,(R (R Z7822 u64 64) u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z88,Z3866,Z88,Z88⟩,⟨Z1196,Z5427,Z1196,Z1196⟩,⟨(R u109 Z2115 109),(R (R Z5824 u39 39) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2867,(R (R Z7342 u24 24) u64 64),Z2867,Z2867⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z4398,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1410,(R Z5532 u96 96),Z1410,Z1410⟩,⟨(R u45 Z2306 45),(R Z6460 u24 24),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3018,(R Z7605 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4594,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5627 u39 39) u103 103) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2523 49),(R Z6855 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3292,Z7709,Z3292,Z3292⟩⟩,⟨⟨(R u84 Z1037 84),(R Z4819 u72 72),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1854,(R Z5723 u96 96),Z1854,Z1854⟩,⟨Z2731,(R Z7113 u24 24),Z2731,Z2731⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3990 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1292 93),(R Z5449 u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2171,Z5852,Z2171,Z2171⟩,⟨Z2883,(R Z7387 u64 64),Z2883,Z2883⟩⟩,⟨⟨Z459,Z4462,Z459,Z459⟩,⟨(R u29 Z1474 29),Z5555,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2332 45),(R Z6543 u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u60 Z3060 60),(R (R Z7642 u24 24) u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z883,(R (R (R Z4631 u39 39) u103 103) u112 112),Z883,Z883⟩,⟨Z1750,Z5652,Z1750,Z1750⟩,⟨(R u113 Z2556 113),Z6914,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3335,(R Z7734 u108 108),Z3335,Z3335⟩⟩,⟨⟨Z1091,(R Z4840 u72 72),Z1091,Z1091⟩,⟨(R u109 Z1917 109),(R Z5742 u96 96),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2769,Z7139,Z2769,Z2769⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3759,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1142,(R Z4869 u72 72),Z1142,Z1142⟩,⟨Z1968,Z5788,Z1968,Z1968⟩,⟨Z2792,(R Z7235 u24 24),Z2792,Z2792⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4030 u72 72) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1355,(R (R Z5482 u39 39) u103 103),Z1355,Z1355⟩,⟨Z2231,Z6096,Z2231,Z2231⟩,⟨(R u60 Z2958 60),Z7541,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u78 Z503 78),(R (R (R Z4521 u39 39) u96 96) u103 103),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u29 Z1507 29),Z5583,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2456 u64 64),(R Z6700 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3179 u64 64),(R (R Z7667 u24 24) u108 108),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u84 Z969 84),(R Z4676 u112 112),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1817 u103 103),Z5679,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2613 113),Z7029,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3427,(R Z7799 u108 108),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3820,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1178,(R (R Z4894 u72 72) u112 112),Z1178,Z1178⟩,⟨Z2048,(R Z5807 u112 112),Z2048,Z2048⟩,⟨(R Z2836 u103 103),Z7326,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4350 u112 112),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1388,Z5508,Z1388,Z1388⟩,⟨Z2253,Z6372,Z2253,Z2253⟩,⟨Z2997,Z7579,Z2997,Z2997⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4566,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1568 29),(R Z5606 u96 96),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2510 113),Z6831,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3242,(R (R Z7686 u24 24) u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u84 Z1025 84),(R (R Z4802 u72 72) u96 96),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1833,Z5704,Z1833,Z1833⟩,⟨(R u84 Z2670 84),(R Z7094 u64 64),(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3528,(R Z7830 u108 108),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3875,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1200,Z5433,Z1200,Z1200⟩,⟨Z2133,(R (R (R Z5830 u39 39) u103 103) u112 112),Z2133,Z2133⟩,⟨Z2871,Z7350,Z2871,Z2871⟩⟩,⟨⟨Z360,Z4418,Z360,Z360⟩,⟨Z1414,(R Z5536 u96 96),Z1414,Z1414⟩,⟨(R u109 Z2315 109),(R Z6488 u24 24),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3042,(R (R Z7617 u64 64) u108 108),Z3042,Z3042⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),(R Z4603 u112 112),(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5632,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2528 49),Z6859,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),(R Z7715 u108 108),(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u84 Z1041 84),(R Z4825 u72 72),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R Z1865 u108 108),(R (R (R (R Z5727 u39 39) u96 96) u103 103) u112 112),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2746,Z7118,Z2746,Z2746⟩,Z3617⟩⟩,⟨⟨⟨Z141,(R Z4001 u72 72),Z141,Z141⟩,⟨Z1315,(R Z5457 u96 96),Z1315,Z1315⟩,⟨(R Z2183 u108 108),(R Z5864 u112 112),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2887,Z7493,Z2887,Z2887⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4476,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u93 Z1484 93),(R (R Z5560 u39 39) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2360 109),(R Z6576 u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u60 Z3067 60),(R Z7646 u24 24),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4635 u39 39) u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1756,(R Z5656 u96 96),Z1756,Z1756⟩,⟨Z2575,(R Z6974 u24 24),Z2575,Z2575⟩,⟨Z3351,Z7742,Z3351,Z3351⟩⟩,⟨⟨Z1105,(R Z4847 u72 72),Z1105,Z1105⟩,⟨Z1931,(R Z5748 u96 96),Z1931,Z1931⟩,⟨Z2773,(R Z7152 u108 108),Z2773,Z2773⟩,Z3672⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29441 ok29441)
