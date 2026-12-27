import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s32619 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16577667257) (lf 57349) (lf 57349)) (node (lf 6509813789) (lf 900815593925050414) (lf 6509813789) (lf 6509813789)) (node (lf 12416639129) (lf 8855355985369596788782) (lf 12416639129) (lf 12416639129)) (node (lf 6241755165) (lf 8781695104366632828964) (lf 6241755165) (lf 6241755165))) (node (node (lf 92919001325701) (lf 3195139) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104447402121) (lf 100067101294636) (lf 128104447402121) (lf 128104447402121)) (node (lf 1581121) (lf 936833944174329870) (lf 1581121) (lf 1581121)) (lf 7852597349)) (node (node (lf 29139004465171) (lf 3309873) (lf 29139004465171) (lf 29139004465171)) (node (lf 61026049810471) (lf 6641530511643681980440) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912724082829) (lf 1062950677531951160) (lf 114912724082829) (lf 114912724082829)) (lf 15906726093)) (node (node (lf 31337759301653) (lf 3309929) (lf 31337759301653) (lf 31337759301653)) (node (lf 64324987297813) (lf 1080956280149770270) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106587159) (lf 9076861010750892507148) (lf 48934106587159) (lf 48934106587159)) (lf 141303419347177))) (node (node (node (lf 1335443) (lf 1040507) (lf 1335443) (lf 1335443)) (node (lf 1400995) (lf 109961363914776) (lf 1400995) (lf 1400995)) (node (lf 1564861) (lf 8265096213702441074752) (lf 1564861) (lf 1564861)) (node (lf 8523603999) (lf 9003074048749571244070) (lf 8523603999) (lf 8523603999))) (node (node (lf 13624254603) (lf 3326217) (lf 13624254603) (lf 13624254603)) (node (lf 1400875) (lf 123156980039726) (lf 1400875) (lf 1400875)) (node (lf 1459212463857270788) (lf 1071941933398343700) (lf 1459212463857270788) (lf 1459212463857270788)) (lf 7449944167)) (node (node (lf 117108525703317) (lf 3391803) (lf 117108525703317) (lf 117108525703317)) (node (lf 131404458746023) (lf 954855490180513816) (lf 131404458746023) (lf 131404458746023)) (node (lf 1663119) (lf 1062977065811017832) (lf 1663119) (lf 1663119)) (lf 13503584177088541573222)) (node (node (lf 5973155865) (lf 3342709) (lf 5973155865) (lf 5973155865)) (node (lf 31339772796967) (lf 9371810767442782191646) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777753) (lf 9445471638550141501462) (lf 1777753) (lf 1777753)) (lf 16577880275))) (node (node (node (lf 10000375941) (lf 1153061708850118878) (lf 10000375941) (lf 10000375941)) (node (lf 8412526040113757855906) (lf 116558702215196) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4094074909) (lf 738675560167014408) (lf 4094074909) (lf 4094074909)) (node (lf 106390194929471084095537232) (lf 9003074054247129382960) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 774704907278172292) (lf 3293463) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 33538124849165) (lf 117659958689846) (lf 33538124849165) (lf 33538124849165)) (node (lf 7047159881) (lf 936838892849070116) (lf 7047159881) (lf 7047159881)) (lf 1908841)) (node (node (lf 47830836387863) (lf 3342661) (lf 47830836387863) (lf 47830836387863)) (node (lf 1369155863667154988) (lf 7822320290746845429784) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 15101206733) (lf 6789077433839769534472) (lf 15101206733) (lf 15101206733)) (lf 140203773452463)) (node (node (lf 972878684850651272) (lf 3473791) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 101717107859607) (lf 864790095776448564) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622509721) (lf 9445669796933746163734) (lf 123709622509721) (lf 123709622509721)) (lf 2007221))) (node (node (node (lf 11208351879) (lf 17249067201) (lf 11208351879) (lf 11208351879)) (node (lf 100617059360903) (lf 131951999451166) (lf 100617059360903) (lf 100617059360903)) (node (lf 4228309039) (lf 747682759690207244) (lf 4228309039) (lf 4228309039)) (node (lf 942187) (lf 9445777915210640457808) (lf 942187) (lf 942187))) (node (node (lf 11745222795) (lf 3227943) (lf 11745222795) (lf 11745222795)) (node (lf 130304812916909) (lf 139651399532616) (lf 130304812916909) (lf 130304812916909)) (node (lf 128107668906121) (lf 1098969578946330662) (lf 128107668906121) (lf 128107668906121)) (lf 8855486620552901755048)) (node (node (lf 118207768879239) (lf 3440987) (lf 118207768879239) (lf 118207768879239)) (node (lf 1466419) (lf 1144006674798854172) (lf 1466419) (lf 1466419)) (node (lf 5704933397) (lf 9445669789237164769288) (lf 5704933397) (lf 5704933397)) (lf 70926084186193)) (node (node (lf 990878240020267148) (lf 16107462768) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 35737953558581) (lf 1080976072030158924) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810643) (lf 7674638258362913259556) (lf 1810643) (lf 1810643)) (lf 17114783975)))) (node (node (node (node (lf 155659) (lf 16443580633) (lf 155659) (lf 155659)) (node (lf 4362313753) (lf 954862087988478004) (lf 4362313753) (lf 4362313753)) (node (lf 12416622761) (lf 9371810779537410097204) (lf 12416622761) (lf 12416622761)) (node (lf 15101304989) (lf 9445804912619148918820) (lf 15101304989) (lf 15101304989))) (node (node (lf 756688309476966532) (lf 3285391) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 128105521160357) (lf 116559775957036) (lf 128105521160357) (lf 128105521160357)) (node (lf 8657575985) (lf 1071941932995690510) (lf 8657575985) (lf 8657575985)) (lf 7315693605)) (node (node (lf 46732801187861) (lf 3473717) (lf 46732801187861) (lf 46732801187861)) (node (lf 91277957943850287122169894) (lf 9371648634557661675544) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1062963875027697804) (lf 1153022668267544632) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 132507057823949)) (node (node (lf 5972893719) (lf 3309933) (lf 5972893719) (lf 5972893719)) (node (lf 103916265447589) (lf 8855247890182446678046) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038939215151126) (lf 9076861011850404134926) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 141303419347121))) (node (node (node (lf 1409359877) (lf 140753864851644) (lf 1409359877) (lf 1409359877)) (node (lf 10773132750418740527108) (lf 123155503644696) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1564851) (lf 8855355999663247949896) (lf 1564851) (lf 1564851)) (node (lf 15101321375) (lf 7674674293757002055728) (lf 15101321375) (lf 15101321375))) (node (node (lf 42334217674763) (lf 3162383) (lf 42334217674763) (lf 42334217674763)) (node (lf 15772000427) (lf 105565196386356) (lf 15772000427) (lf 15772000427)) (node (lf 1761481) (lf 792718756635082774) (lf 1761481) (lf 1761481)) (lf 7449927719)) (node (node (lf 99516339626117) (lf 3522875) (lf 99516339626117) (lf 99516339626117)) (node (lf 8781442908838841073806) (lf 1144006674530418712) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071978771065159822) (lf 1099008061853302892) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 140203907735787)) (node (node (lf 119307280507029) (lf 3252619) (lf 119307280507029) (lf 119307280507029)) (node (lf 65424767508519) (lf 8855392005370522796062) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287348761) (lf 8707655918795945803798) (lf 53332287348761) (lf 53332287348761)) (lf 2007157))) (node (node (node (lf 1105927) (lf 1148553160883421374) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 139648446742556) (lf 1368103) (lf 1368103)) (node (lf 12953559197) (lf 936833943771676680) (lf 12953559197) (lf 12953559197)) (node (lf 9445746397716005191888) (lf 8560226100085774745656) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 7527046286980775231620) (lf 3473693) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 90673421184014633310388236) (lf 109964048269376) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 48933703852041) (lf 1062939682415673380) (lf 48933703852041) (lf 48933703852041)) (lf 1621353597059760200)) (node (node (lf 47832446984199) (lf 3375445) (lf 47832446984199) (lf 47832446984199)) (node (lf 106114751783081) (lf 7084261378811794538524) (lf 106114751783081) (lf 106114751783081)) (node (lf 16175079633) (lf 7969732104954111623176) (lf 16175079633) (lf 16175079633)) (lf 1974385)) (node (node (lf 1286299) (lf 10939990040) (lf 1286299) (lf 1286299)) (node (lf 135801968418983) (lf 900819992307105846) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709622493337) (lf 8781695096670051434518) (lf 123709622493337) (lf 123709622493337)) (lf 16443547861))) (node (node (node (lf 1368199) (lf 2105585) (lf 1368199) (lf 1368199)) (node (lf 8486285992611741450374) (lf 12080971828) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8523341855) (lf 972862741059141644) (lf 8523341855) (lf 8523341855)) (node (lf 1925349) (lf 9003074076237361938520) (lf 1925349) (lf 1925349))) (node (node (lf 11745353871) (lf 3375405) (lf 11745353871) (lf 11745353871)) (node (lf 6936768500368374268044) (lf 131955086458956) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15772262603) (lf 936845489918836784) (lf 15772262603) (lf 15772262603)) (lf 15906726091)) (node (node (lf 100615985488007) (lf 3375457) (lf 100615985488007) (lf 100615985488007)) (node (lf 12148170899) (lf 6715425576528734748700) (lf 12148170899) (lf 12148170899)) (node (lf 7852433429) (lf 9445777875628221857800) (lf 7852433429) (lf 7852433429)) (lf 70926084153393)) (node (node (lf 1302559) (lf 954846689523687448) (lf 1302559) (lf 1302559)) (node (lf 11511056563710617616408) (lf 7527082324569524437036) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1827019) (lf 7674674287159932289060) (lf 1827019) (lf 1827019)) (lf 16577781943)))) (node (node (node (node (lf 1138821) (lf 17248886969) (lf 1138821) (lf 1138821)) (node (lf 1297071879068287000) (lf 85772107743256) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 12953526425) (lf 7527136373262611120182) (lf 12953526425) (lf 12953526425)) (node (lf 1810637) (lf 8781442903887011250214) (lf 1810637) (lf 1810637))) (node (node (lf 900812294652502150) (lf 3482023) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 128104984289417) (lf 139649520484396) (lf 128104984289417) (lf 128104984289417)) (node (lf 869299194305118384) (lf 738675560972320788) (lf 869299194305118384) (lf 869299194305118384)) (lf 15906709733)) (node (node (lf 83418980840616371656237060) (lf 3424567) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 105015240155303) (lf 7084261376612771282968) (lf 105015240155303) (lf 105015240155303)) (node (lf 1712331) (lf 1071971070926241872) (lf 1712331) (lf 1712331)) (lf 132507057627309)) (node (node (lf 1677893641) (lf 3285391) (lf 1677893641) (lf 1677893641)) (node (lf 134702322458773) (lf 7527091324072197799966) (lf 134702322458773) (lf 134702322458773)) (node (lf 16577667287) (lf 7674674278363839266836) (lf 16577667287) (lf 16577667287)) (lf 9445818464107210014928))) (node (node (node (lf 2483134469) (lf 70927023792239) (lf 2483134469) (lf 2483134469)) (node (lf 95119098552453) (lf 11275567132) (lf 95119098552453) (lf 95119098552453)) (node (lf 1466523) (lf 8265105231896812109908) (lf 1466523) (lf 1466523)) (node (lf 2089183) (lf 9445561724836340236336) (lf 2089183) (lf 2089183))) (node (node (lf 9887797121270128132100) (lf 3522835) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1417261) (lf 117659824472116) (lf 1417261) (lf 1417261)) (node (lf 1892567) (lf 1062934734277804054) (lf 1892567) (lf 1892567)) (lf 1908967)) (node (node (lf 7822122132367603810436) (lf 3506497) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1450033) (lf 7822230218754297856024) (lf 1450033) (lf 1450033)) (node (lf 62128917192781) (lf 1099009161364930670) (lf 62128917192781) (lf 62128917192781)) (lf 16175194343)) (node (node (lf 101715094446217) (lf 3449251) (lf 101715094446217) (lf 101715094446217)) (node (lf 34638307581975) (lf 783720904437121068) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691792317210438565912) (lf 8560117995003019984918) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 13724904574675183108148))) (node (node (node (lf 1543626759) (lf 70927023611969) (lf 1543626759) (lf 1543626759)) (node (lf 10847144912192639614982) (lf 98966650126366) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1548469) (lf 1071941932593037320) (lf 1548469) (lf 1548469)) (node (lf 1153045214564909264) (lf 8781623057767711047736) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 9961448981879698046982) (lf 3178789) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 97318390292621) (lf 123158187999296) (lf 97318390292621) (lf 97318390292621)) (node (lf 15638077641) (lf 1153011674963247140) (lf 15638077641) (lf 15638077641)) (lf 15638257833)) (node (node (lf 84023517546408279848181766) (lf 3490135) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 132503030833321) (lf 8855148809891132719132) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430150867) (lf 7969786148149640167432) (lf 14430150867) (lf 14430150867)) (lf 70926084202601)) (node (node (lf 1286173) (lf 11544059948) (lf 1286173) (lf 1286173)) (node (lf 135801968320663) (lf 900825489865244736) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101272265) (lf 9003074039953478221846) (lf 15101272265) (lf 15101272265)) (lf 13798732086116386390102))) (node (node (node (lf 9740205143286557491204) (lf 17248952513) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 101716168335525) (lf 13691584588) (lf 101716168335525) (lf 101716168335525)) (node (lf 17114341567) (lf 1098963530625744908) (lf 17114341567) (lf 17114341567)) (node (lf 1990887) (lf 9445804941206451241048) (lf 1990887) (lf 1990887))) (node (node (lf 82814444134824463330082835) (lf 3506477) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8707709974640019669132) (lf 139652204838996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679437) (lf 1071953478740197424) (lf 1679437) (lf 1679437)) (lf 1071986469458493610)) (node (node (lf 7895918115861830975622) (lf 3514795) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8929043885775664726162) (lf 7527091322972686172188) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704738771093) (lf 9445831918823750402056) (lf 134704738771093) (lf 134704738771093)) (lf 111225898279994892218925104)) (node (node (lf 52228882882575) (lf 783715955829489692) (lf 52228882882575) (lf 52228882882575)) (node (lf 1405158271937314840) (lf 7822338316140471222316) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1663131) (lf 8707800041680603316260) (lf 1663131) (lf 1663131)) (lf 16577896681)))) (node (node (node (node (lf 1204359) (lf 1153056760913395896) (lf 1204359) (lf 1204359)) (node (lf 303139) (lf 95667712540696) (lf 303139) (lf 303139)) (node (lf 516147) (lf 7822338327135587500096) (lf 516147) (lf 516147)) (node (lf 8523620447) (lf 8707836071577133973542) (lf 8523620447) (lf 8523620447))) (node (node (lf 2885804043) (lf 3211529) (lf 2885804043) (lf 2885804043)) (node (lf 8560081976655523119240) (lf 109962840309806) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1153027620231119024) (lf 936833944576983060) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 15906676901)) (node (node (lf 99516339626131) (lf 3211577) (lf 99516339626131) (lf 99516339626131)) (node (lf 131403519221903) (lf 783718704340123672) (lf 131403519221903) (lf 131403519221903)) (node (lf 1958097) (lf 1044953871208480856) (lf 1958097) (lf 1958097)) (lf 8855504637150434525356)) (node (node (lf 48929945329673) (lf 3482023) (lf 48929945329673) (lf 48929945329673)) (node (lf 9002839869819446395028) (lf 7527136360068471586846) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16577716439) (lf 6789140491931134230550) (lf 16577716439) (lf 16577716439)) (lf 7986913395))) (node (node (node (lf 303109) (lf 115457138711704186097745982) (lf 303109) (lf 303109)) (node (lf 125905424130181) (lf 100066027552796) (lf 125905424130181) (lf 125905424130181)) (node (lf 4362575925) (lf 698134917183275016) (lf 4362575925) (lf 4362575925)) (node (lf 8657838173) (lf 8781623053369664536624) (lf 8657838173) (lf 8657838173))) (node (node (lf 95118293049477) (lf 3326229) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055082509) (lf 105565330604086) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646665) (lf 747687708499165220) (lf 1646665) (lf 1646665)) (lf 16040911015)) (node (node (lf 7822230220957885309060) (lf 3195205) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 62126769446957) (lf 8265006119719660945432) (lf 62126769446957) (lf 62126769446957)) (node (lf 1513271052884082760) (lf 5534689829625983565832) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 17114718443)) (node (node (lf 828746454143238280) (lf 3359103) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 93696104730988573316399126) (lf 810743601713020974) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311441764553) (lf 8560226081394077073430) (lf 119311441764553) (lf 119311441764553)) (lf 16443662517))) (node (node (node (lf 10134560903) (lf 17249067233) (lf 10134560903) (lf 10134560903)) (node (lf 127005338443943) (lf 112160789856286) (lf 127005338443943) (lf 127005338443943)) (node (lf 1564735) (lf 698136016963354636) (lf 1564735) (lf 1564735)) (node (lf 942181) (lf 9445795916415010439224) (lf 942181) (lf 942181))) (node (node (lf 1215997190170861574) (lf 3309861) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 103915728511141) (lf 116561655005256) (lf 103915728511141) (lf 103915728511141)) (node (lf 15638012041) (lf 972868789379727398) (lf 15638012041) (lf 15638012041)) (lf 16175145161)) (node (node (lf 87421443301511) (lf 3277145) (lf 87421443301511) (lf 87421443301511)) (node (lf 1080961229026328744) (lf 900812294920405020) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14430134419) (lf 8781478916191355863048) (lf 14430134419) (lf 14430134419)) (lf 70926084202545)) (node (node (lf 85837127663780156267462668) (lf 12886237248) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9076626847213796245654) (lf 963880282695057480) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778315) (lf 9445831926520331796502) (lf 778315) (lf 778315)) (lf 13798732086115580952630))) (node (node (node (lf 1188989885655097348) (lf 17248821441) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 97318121824393) (lf 16107503728) (lf 97318121824393) (lf 97318121824393)) (node (lf 12819226783) (lf 738675560569667598) (lf 12819226783) (lf 12819226783)) (node (lf 1990819) (lf 9076897092324469669996) (lf 1990819) (lf 1990819))) (node (node (lf 12013723795) (lf 3178801) (lf 12013723795) (lf 12013723795)) (node (lf 26941189316623) (lf 131956428636256) (lf 26941189316623) (lf 26941189316623)) (node (lf 7315529805) (lf 1153018272033013808) (lf 7315529805) (lf 7315529805)) (lf 13429720636300764741676)) (node (node (lf 7896026205551422750854) (lf 3178857) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 33538930286629) (lf 7527172387765978988572) (lf 33538930286629) (lf 33538930286629)) (node (lf 1098997070630109332) (lf 9445669791436188024844) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 132507192107185)) (node (node (lf 999903581552459918) (lf 95668787241006) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115288719529) (lf 7527091332868290822190) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510321741) (lf 9445669804630327558180) (lf 6510321741) (lf 6510321741)) (lf 17249001689))))) (node (node (node (node (node (lf 90117) (lf 17248985321) (lf 90117) (lf 90117)) (node (lf 4362330137) (lf 918829992434565166) (lf 4362330137) (lf 4362330137)) (node (lf 106115288703129) (lf 7822239241346715402292) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101305045) (lf 8781713118765142343716) (lf 15101305045) (lf 15101305045))) (node (node (lf 110511187370117) (lf 3219847) (lf 110511187370117) (lf 110511187370117)) (node (lf 97318121808009) (lf 105564659515436) (lf 97318121808009) (lf 97318121808009)) (node (lf 4362543153) (lf 972862741193359374) (lf 4362543153) (lf 4362543153)) (lf 860261)) (node (node (lf 29139004497941) (lf 3375413) (lf 29139004497941) (lf 29139004497941)) (node (lf 34637770711055) (lf 7084252369413516525592) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306155323533) (lf 1071957876786708536) (lf 130306155323533) (lf 130306155323533)) (lf 15906726061)) (node (node (lf 48929945346069) (lf 3342697) (lf 48929945346069) (lf 48929945346069)) (node (lf 93091568025198314593337364) (lf 7527046288075924013086) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 52232775720983) (lf 7674584203072756809742) (lf 52232775720983) (lf 52232775720983)) (lf 132507057856721))) (node (node (node (lf 729663413244969092) (lf 17248985325) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 1466531) (lf 112160387203096) (lf 1466531) (lf 1466531)) (node (lf 1548467) (lf 9371909865326282195008) (lf 1548467) (lf 1548467)) (node (lf 15101321431) (lf 9076861025044543668262) (lf 15101321431) (lf 15101321431))) (node (node (lf 11476787339) (lf 3195149) (lf 11476787339) (lf 11476787339)) (node (lf 3154485291) (lf 131953073193006) (lf 3154485291) (lf 3154485291)) (node (lf 1459221259950292996) (lf 1153006726691160084) (lf 1459221259950292996) (lf 1459221259950292996)) (lf 7986815079)) (node (node (lf 99516071190661) (lf 3440955) (lf 99516071190661) (lf 99516071190661)) (node (lf 131403384938639) (lf 963862689435271192) (lf 131403384938639) (lf 131403384938639)) (node (lf 1958111) (lf 1071984265065775208) (lf 1958111) (lf 1958111)) (lf 13503521126143666995246)) (node (node (lf 48932092846089) (lf 3162487) (lf 48932092846089) (lf 48932092846089)) (node (lf 31339772796951) (lf 7822338308443889827870) (lf 31339772796951) (lf 31339772796951)) (node (lf 53332287348821) (lf 7674593214670058078230) (lf 53332287348821) (lf 53332287348821)) (lf 16577880243))) (node (node (node (lf 11074117765) (lf 1153061708850118846) (lf 11074117765) (lf 11074117765)) (node (lf 8412490009117514285188) (lf 117658213859356) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4094009373) (lf 747682759421771784) (lf 4094009373) (lf 4094009373)) (node (lf 123710025179345) (lf 9076861030542101807152) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 918820095354028164) (lf 3326231) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 59926403915789) (lf 123157516910646) (lf 59926403915789) (lf 59926403915789)) (node (lf 5973286921) (lf 936838890701586468) (lf 5973286921) (lf 5973286921)) (lf 13282160193960349040712)) (node (node (lf 47832447000599) (lf 3490125) (lf 47832447000599) (lf 47832447000599)) (node (lf 97318524526761) (lf 8265096191712208519192) (lf 97318524526761) (lf 97318524526761)) (node (lf 16174948557) (lf 7674521149379438624776) (lf 16174948557) (lf 16174948557)) (lf 16040911023)) (node (node (lf 1269787) (lf 3506559) (lf 1269787) (lf 1269787)) (node (lf 135802102669479) (lf 900818892795478068) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564384969) (lf 8707836062781040951318) (lf 14564384969) (lf 14564384969)) (lf 16443547861))) (node (node (node (lf 1171591) (lf 141304358904033) (lf 1171591) (lf 1171591)) (node (lf 127005875364007) (lf 139648580960286) (lf 127005875364007) (lf 127005875364007)) (node (lf 4228309023) (lf 792718755963994124) (lf 4228309023) (lf 4228309023)) (node (lf 942115) (lf 9003074071839315427408) (lf 942115) (lf 942115))) (node (node (lf 96217938911367) (lf 3260711) (lf 96217938911367) (lf 96217938911367)) (node (lf 130304007577741) (lf 116561923440716) (lf 130304007577741) (lf 130304007577741)) (node (lf 1044953874766045320) (lf 1107976778201088038) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 1925227)) (node (node (lf 118209782161559) (lf 3490139) (lf 118209782161559) (lf 118209782161559)) (node (lf 3691421747) (lf 7527046286976412385308) (lf 3691421747) (lf 3691421747)) (node (lf 7852466261) (lf 8707836055084459556872) (lf 7852466261) (lf 7852466261)) (lf 70926084186161)) (node (node (lf 990895282651873428) (lf 17046986878) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 31339772813337) (lf 963886879764824148) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810635) (lf 7969786163542802956324) (lf 1810635) (lf 1810635)) (lf 17114783959)))) (node (node (node (node (lf 286739) (lf 16443580601) (lf 286739) (lf 286739)) (node (lf 6509797401) (lf 900819991971561526) (lf 6509797401) (lf 6509797401)) (node (lf 12416622745) (lf 7822338320538517733428) (lf 12416622745) (lf 12416622745)) (node (lf 14832804045) (lf 7674638259462424887334) (lf 14832804045) (lf 14832804045))) (node (node (lf 900803497552822404) (lf 3318163) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 128104447385737) (lf 117659287601196) (lf 128104447385737) (lf 128104447385737)) (node (lf 96718788228421268288241712) (lf 1098963530759962638) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 958565)) (node (node (lf 83417800140907063963435012) (lf 3506485) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 91277957943850287122169870) (lf 756691609017630744) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898132620) (lf 972891879123910736) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 132507057823917)) (node (node (lf 31337759301641) (lf 3162479) (lf 31337759301641) (lf 31337759301641)) (node (lf 101716973625493) (lf 9371756724247253647390) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564384979) (lf 6789077440436839301140) (lf 14564384979) (lf 14564384979)) (lf 132507057660081))) (node (node (node (lf 2483101701) (lf 140753864720572) (lf 2483101701) (lf 2483101701)) (node (lf 10773348923200854310916) (lf 131951596797976) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1564843) (lf 8265096218100487585864) (lf 1564843) (lf 1564843)) (node (lf 1827031) (lf 7969822198936891752496) (lf 1827031) (lf 1827031))) (node (node (lf 42334217805837) (lf 3244303) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745452171) (lf 109963242962996) (lf 11745452171) (lf 11745452171)) (node (lf 1892553) (lf 936833944711200790) (lf 1892553) (lf 1892553)) (lf 7986798631)) (node (node (lf 117108525670533) (lf 3350935) (lf 117108525670533) (lf 117108525670533)) (node (lf 8781505959783715651726) (lf 7527046284777389129752) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1712209) (lf 1108015258624950299) (lf 1712209) (lf 1712209)) (lf 16175194347)) (node (node (lf 101715094462601) (lf 3277175) (lf 101715094462601) (lf 101715094462601)) (node (lf 65424767508503) (lf 8855401012569777553438) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287332425) (lf 9002803823975835500566) (lf 53332287332425) (lf 53332287332425)) (lf 1675403390463279188))) (node (node (node (lf 1006706695) (lf 2105473) (lf 1006706695) (lf 1006706695)) (node (lf 10846928735012479320070) (lf 11275583518) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1581245) (lf 972862740790706184) (lf 1581245) (lf 1581245)) (node (lf 1013431976714764496) (lf 8707800052675719594040) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 918828892453707908) (lf 3490077) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 90673421238059478307651596) (lf 112163071557696) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729796874249) (lf 1071946881670430756) (lf 57729796874249) (lf 57729796874249)) (lf 1621357445551800392)) (node (node (lf 84022336846697872777953286) (lf 3391829) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 132503030849705) (lf 7379409283991684235292) (lf 132503030849705) (lf 132503030849705)) (node (lf 1080987069898653896) (lf 8707601867903835865096) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 62129856946281)) (node (node (lf 1302683) (lf 10940022812) (lf 1302683) (lf 1302683)) (node (lf 135801968418967) (lf 918834390816620598) (lf 135801968418967) (lf 135801968418967)) (node (lf 14564368585) (lf 9076843001849941131286) (lf 14564368585) (lf 14564368585)) (lf 16443416757))) (node (node (node (lf 1122313) (lf 2105569) (lf 1122313) (lf 1122313)) (node (lf 8486322021408760414342) (lf 12215189558) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12953575607) (lf 1044920335097200652) (lf 12953575607) (lf 12953575607)) (node (lf 1990885) (lf 9076861052532334362712) (lf 1990885) (lf 1990885))) (node (node (lf 783713206178758790) (lf 3391789) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8707709976289488486564) (lf 139651667968076) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13758980235) (lf 972874286937866288) (lf 13758980235) (lf 13758980235)) (lf 15906726059)) (node (node (lf 118208171532423) (lf 3408225) (lf 118208171532423) (lf 118208171532423)) (node (lf 16308936883) (lf 7822230220953321111580) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726248130400632852) (lf 9003074032256896827400) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 62129454063665)) (node (node (lf 2080563215) (lf 954852741401444376) (lf 2080563215) (lf 2080563215)) (node (lf 1405158271937331252) (lf 7822230229749414133804) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1826971) (lf 9076626836764408348708) (lf 1826971) (lf 1826971)) (lf 16577650871)))) (node (node (node (node (lf 1204357) (lf 17248755897) (lf 1204357) (lf 1204357)) (node (lf 1297089471254331416) (lf 86871619387416) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 12416524441) (lf 9371864823832450269238) (lf 12416524441) (lf 12416524441)) (node (lf 14832738461) (lf 9445525690541763067942) (lf 14832738461) (lf 14832738461))) (node (node (lf 900812294652502148) (lf 3514795) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 128105521160329) (lf 98967723868206) (lf 128105521160329) (lf 128105521160329)) (node (lf 9445602264933595545776) (lf 747682760227078164) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 16443580645)) (node (node (lf 86321931657363) (lf 3506487) (lf 86321931657363) (lf 86321931657363)) (node (lf 97318524477583) (lf 7379409281792660979736) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040730827) (lf 1098992668690514000) (lf 16040730827) (lf 16040730827)) (lf 15906676941)) (node (node (lf 3825410069) (lf 3342703) (lf 3825410069) (lf 3825410069)) (node (lf 6936804533563976614036) (lf 8855256897381701435422) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564384919) (lf 9445669795834234535956) (lf 14564384919) (lf 14564384919)) (lf 9445818464107210014896))) (node (node (node (lf 106501) (lf 115457138711704186634747998) (lf 106501) (lf 106501)) (node (lf 125905692598437) (lf 94568469331996) (lf 125905692598437) (lf 125905692598437)) (node (lf 1400987) (lf 85221547401228) (lf 1400987) (lf 1400987)) (node (lf 1826975) (lf 7969930285327948841008) (lf 1826975) (lf 1826975))) (node (node (lf 95118293049483) (lf 3178773) (lf 95118293049483) (lf 95118293049483)) (node (lf 26941055131661) (lf 123157382692916) (lf 26941055131661) (lf 26941055131661)) (node (lf 1761415) (lf 1071941933532561430) (lf 1761415) (lf 1761415)) (lf 15638257831)) (node (node (lf 7822230220957885309074) (lf 3522881) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35737416622125) (lf 9371765728147973521432) (lf 35737416622125) (lf 35737416622125)) (node (lf 62128917192777) (lf 1108016360619688046) (lf 62128917192777) (lf 62128917192777)) (lf 132507192058031)) (node (node (lf 119307280490633) (lf 3187075) (lf 119307280490633) (lf 119307280490633)) (node (lf 65424633159703) (lf 900814494748966956) (lf 65424633159703) (lf 65424633159703)) (node (lf 12691760790363645214744) (lf 8707691947592964833302) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 1675403389523623988))) (node (node (node (lf 2617368583) (lf 70926084087873) (lf 2617368583) (lf 2617368583)) (node (lf 88859811120685952352403462) (lf 100066161770526) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12684992669) (lf 1098963530357309448) (lf 12684992669) (lf 12684992669)) (node (lf 1153045214430691536) (lf 9445705844422462865464) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 1215988393071165446) (lf 3195173) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 130304007577771) (lf 131954281152576) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027399305) (lf 792724804284579878) (lf 14027399305) (lf 14027399305)) (lf 16175145189)) (node (node (lf 87421443301523) (lf 3539287) (lf 87421443301523) (lf 87421443301523)) (node (lf 132504104607917) (lf 9371657643955939688476) (lf 132504104607917) (lf 132504104607917)) (node (lf 16309199059) (lf 7674674271766769500168) (lf 16309199059) (lf 16309199059)) (lf 62129856913489)) (node (node (lf 1946329101) (lf 11678277678) (lf 1946329101) (lf 1946329101)) (node (lf 7010591510958326464662) (lf 1008911880922333248) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272217) (lf 9076861016248450646038) (lf 15101272217) (lf 15101272217)) (lf 13798732086116386390070))) (node (node (node (lf 1188989884648439812) (lf 17248821441) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 92919941079177) (lf 14228455508) (lf 92919941079177) (lf 92919941079177)) (node (lf 12819292335) (lf 1107970729880502284) (lf 12819292335) (lf 12819292335)) (node (lf 1892515) (lf 9445831962804215513176) (lf 1892515) (lf 1892515))) (node (node (lf 10134659219) (lf 3359023) (lf 10134659219) (lf 10134659219)) (node (lf 8707709976289488437388) (lf 123159664394326) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436448843) (lf 1098975076504469552) (lf 5436448843) (lf 5436448843)) (lf 1941613)) (node (node (lf 7896026205551489900690) (lf 3539297) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1482805) (lf 7379562406379015110684) (lf 1482805) (lf 1482805)) (node (lf 1098999269854716114) (lf 7674584201973245181964) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 132507192107241)) (node (node (lf 855771350710796430) (lf 92369916772382) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 101717107974313) (lf 8855355984270085161004) (lf 101717107974313) (lf 101717107974313)) (node (lf 999920077649821850) (lf 8781587017975575740452) (lf 999920077649821850) (lf 999920077649821850)) (lf 16577896665)))) (node (node (node (node (lf 1335431) (lf 1108019664322756792) (lf 1335431) (lf 1335431)) (node (lf 319523) (lf 98966247473176) (lf 319523) (lf 319523)) (node (lf 516139) (lf 7896125303430559924288) (lf 516139) (lf 516139)) (node (lf 6510338079) (lf 8781623047872106397734) (lf 6510338079) (lf 6510338079))) (node (node (lf 5033287691) (lf 3227913) (lf 5033287691) (lf 5033287691)) (node (lf 8560118005452542083208) (lf 112161863598126) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1153027620096901296) (lf 972862741596012564) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 16443547813)) (node (node (lf 117108525670547) (lf 3277113) (lf 117108525670547) (lf 117108525670547)) (node (lf 96218744414351) (lf 864783497632940056) (lf 96218744414351) (lf 96218744414351)) (node (lf 1712271) (lf 1062968269717995608) (lf 1712271) (lf 1712271)) (lf 1957999)) (node (node (lf 48932092846101) (lf 3178869) (lf 48932092846101) (lf 48932092846101)) (node (lf 9002857884217955877012) (lf 7822284265248361283614) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14967038103) (lf 7674584207470803320854) (lf 14967038103) (lf 14967038103)) (lf 16577896691))) (node (node (node (lf 9463472261) (lf 115457101795695841518534718) (lf 9463472261) (lf 9463472261)) (node (lf 99517413499013) (lf 105563585773596) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362575917) (lf 698136016694919176) (lf 4362575917) (lf 4362575917)) (node (lf 70925010280529) (lf 9002983982254581809200) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 112710479093893) (lf 3162391) (lf 112710479093893) (lf 112710479093893)) (node (lf 59926672416805) (lf 109963377180726) (lf 59926672416805) (lf 59926672416805)) (node (lf 5973352521) (lf 792723704772952100) (lf 5973352521) (lf 5973352521)) (lf 2023655)) (node (node (lf 1237015) (lf 3227973) (lf 1237015) (lf 1237015)) (node (lf 1369129474381430828) (lf 8855301930079440338968) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1513271053890756680) (lf 6789068426640514777096) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 140203773485231)) (node (node (lf 972861642219094152) (lf 3383707) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 101717107957927) (lf 900815594260594734) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564384981) (lf 8707800033984021921814) (lf 14564384981) (lf 14564384981)) (lf 16443662549))) (node (node (node (lf 11208302727) (lf 17249067201) (lf 11208302727) (lf 11208302727)) (node (lf 100616656707719) (lf 116558836432926) (lf 100616656707719) (lf 100616656707719)) (node (lf 4362592311) (lf 698139315498287116) (lf 4362592311) (lf 4362592311)) (node (lf 827427) (lf 9445804923614265196600) (lf 827427) (lf 827427))) (node (node (lf 9961448981879698046982) (lf 3326245) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 97318390243469) (lf 117661166649416) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107668971721) (lf 1044926383417786406) (lf 128107668971721) (lf 128107668971721)) (lf 16175145129)) (node (node (lf 100615985504407) (lf 3293529) (lf 100615985504407) (lf 100615985504407)) (node (lf 1080969475564880044) (lf 918826693429919772) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1089988771796639890) (lf 9445561702846107680776) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 62129856716849)) (node (node (lf 103914386137229) (lf 13690830883) (lf 103914386137229) (lf 103914386137229)) (node (lf 9076653869361651826838) (lf 1008916278968844360) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778267) (lf 7674593222366639472676) (lf 778267) (lf 778267)) (lf 17114783987))) (node (node (node (lf 92919001325703) (lf 141303419248833) (lf 92919001325703) (lf 92919001325703)) (node (lf 128104984289447) (lf 17047027838) (lf 128104984289447) (lf 128104984289447)) (node (lf 17114325167) (lf 747682759824424974) (lf 17114325167) (lf 17114325167)) (node (lf 1089999768121016482) (lf 9445831973799331790956) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 14161207443) (lf 3211569) (lf 14161207443) (lf 14161207443)) (node (lf 61026184060967) (lf 139653010145376) (lf 61026184060967) (lf 61026184060967)) (node (lf 5436448781) (lf 936849887965347896) (lf 5436448781) (lf 5436448781)) (lf 16175177963)) (node (node (lf 1253401) (lf 3211625) (lf 1253401) (lf 1253401)) (node (lf 31339638464533) (lf 7822320292945868685340) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269653364884) (lf 9002983962463372509196) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 141303419363561)) (node (node (lf 8191210140077751713934) (lf 100066833752118) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953526455) (lf 9371765740242601426990) (lf 12953526455) (lf 12953526455)) (node (lf 6510321693) (lf 8707836070477622345764) (lf 6510321693) (lf 6510321693)) (lf 17249001657))))) (node (node (node (node (node (lf 155653) (lf 17248985305) (lf 155653) (lf 155653)) (node (lf 6509813785) (lf 1144009973803499566) (lf 6509813785) (lf 6509813785)) (node (lf 12953526453) (lf 7527136372163099492404) (lf 12953526453) (lf 12953526453)) (node (lf 15101305037) (lf 9076861023945032040484) (lf 15101305037) (lf 15101305037))) (node (node (lf 110512261111941) (lf 3227907) (lf 110512261111941) (lf 110512261111941)) (node (lf 128104984289445) (lf 109962706092076) (lf 128104984289445) (lf 128104984289445)) (node (lf 70922862534705) (lf 1044920335231418382) (lf 70922862534705) (lf 70922862534705)) (lf 7047258149)) (node (node (lf 46731190542357) (lf 3391797) (lf 46731190542357) (lf 46731190542357)) (node (lf 61026049777679) (lf 7379400274593406222360) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472298815690) (lf 1153022668266995739) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 130307900154029)) (node (node (lf 1677910025) (lf 3195245) (lf 1677910025) (lf 1677910025)) (node (lf 101716973740197) (lf 7084360459103108497438) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426915254295) (lf 9445705821332718682126) (lf 65426915254295) (lf 65426915254295)) (lf 132507057856689))) (node (node (node (lf 1089541) (lf 16443613405) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 116558433779736) (lf 1351717) (lf 1351717)) (node (lf 1548459) (lf 8855446067257749012544) (lf 1548459) (lf 1548459)) (node (lf 1843423) (lf 9445795906519405789222) (lf 1843423) (lf 1843423))) (node (node (lf 7453250302387237781643) (lf 3244301) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11745468587) (lf 139649654702126) (lf 11745468587) (lf 11745468587)) (node (lf 1459221260487163908) (lf 738675561106538518) (lf 1459221260487163908) (lf 1459221260487163908)) (lf 7047274535)) (node (node (lf 117108257235077) (lf 3473723) (lf 117108257235077) (lf 117108257235077)) (node (lf 7010555477762724118670) (lf 1008898685709058072) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1826959) (lf 1099005862830047336) (lf 1826959) (lf 1826959)) (lf 13503584177088541573166)) (node (node (lf 84122774184073) (lf 3211639) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638441930791) (lf 7896125284738862252062) (lf 34638441930791) (lf 34638441930791)) (node (lf 48934106603545) (lf 8560036930209727168534) (lf 48934106603545) (lf 48934106603545)) (lf 16309182643))) (node (node (node (lf 11074183301) (lf 1153061708849987774) (lf 11074183301) (lf 11074183301)) (node (lf 8412526037914533249156) (lf 123155772080156) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953559221) (lf 792718755695558664) (lf 12953559221) (lf 12953559221)) (node (lf 123709890961617) (lf 9445831940813982957616) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 918828891447050372) (lf 3375389) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 90671650296583557193433100) (lf 131953610063926) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7047028745) (lf 972867689868099620) (lf 7047028745) (lf 7047028745)) (lf 1621357445551800420)) (node (node (lf 30238650327059) (lf 3244369) (lf 30238650327059) (lf 30238650327059)) (node (lf 106114751783085) (lf 9372026936926361485336) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101206729) (lf 8559964864919107715080) (lf 15101206729) (lf 15101206729)) (lf 17114718383)) (node (node (lf 237595) (lf 3539327) (lf 237595) (lf 237595)) (node (lf 135802102669463) (lf 954862088324022324) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564384921) (lf 8781623039076013375510) (lf 14564384921) (lf 14564384921)) (lf 16443547829))) (node (node (node (lf 11208417415) (lf 141304358904001) (lf 11208417415) (lf 11208417415)) (node (lf 6715398561535624495238) (lf 11544100908) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8523341879) (lf 828747552983023628) (lf 8523341879) (lf 8523341879)) (node (lf 13060808272824844976162) (lf 9076861048134287851600) (lf 13060808272824844976162) (lf 13060808272824844976162))) (node (node (lf 10671480967) (lf 3309863) (lf 10671480967) (lf 10671480967)) (node (lf 103915460010125) (lf 117661435084876) (lf 103915460010125) (lf 103915460010125)) (node (lf 1663051) (lf 1153012774474874918) (lf 1663051) (lf 1663051)) (lf 7449976939)) (node (node (lf 100615985488019) (lf 3539291) (lf 100615985488019) (lf 100615985488019)) (node (lf 3557187603) (lf 8855211860285916020764) (lf 3557187603) (lf 3557187603)) (node (lf 5973385237) (lf 9002983960264349253640) (lf 5973385237) (lf 5973385237)) (lf 62129722499121)) (node (node (lf 990895282651873420) (lf 92369177567256) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 35737953558553) (lf 1080980470076670036) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810587) (lf 8707655926492527198244) (lf 1810587) (lf 1810587)) (lf 17114783927)))) (node (node (node (node (lf 9518673074317735018500) (lf 16443449529) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 6510092317) (lf 918844286085726280) (lf 6510092317) (lf 6510092317)) (node (lf 106115288604825) (lf 9371900851529957670964) (lf 106115288604825) (lf 106115288604825)) (node (lf 1810645) (lf 7969786164642314584102) (lf 1810645) (lf 1810645))) (node (node (lf 900812293645844612) (lf 3350935) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 101716705222793) (lf 123156845821996) (lf 101716705222793) (lf 101716705222793)) (node (lf 141300197728433) (lf 1107970730014720014) (lf 141300197728433) (lf 141300197728433)) (lf 7852564517)) (node (node (lf 83418980732527781374738436) (lf 3359031) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 97318524510375) (lf 6641539518842936737816) (lf 97318524510375) (lf 97318524510375)) (node (lf 1062970472097464460) (lf 1044949473161969744) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 16175177933)) (node (node (lf 48929945346057) (lf 3244399) (lf 48929945346057) (lf 48929945346057)) (node (lf 134702591025317) (lf 7084369466302363254814) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441748119) (lf 7674521155976508391444) (lf 119311441748119) (lf 119311441748119)) (lf 141303419314353))) (node (node (node (lf 73733) (lf 140753327849660) (lf 73733) (lf 73733)) (node (lf 10773348927598900822020) (lf 139648178307096) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1564827) (lf 8855392028460266979400) (lf 1564827) (lf 1564827)) (node (lf 17114587351) (lf 8707691961886615994416) (lf 17114587351) (lf 17114587351))) (node (node (lf 9887652997285959254020) (lf 3260687) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 15772016811) (lf 112162266251316) (lf 15772016811) (lf 15772016811)) (node (lf 1646727) (lf 972862741730230294) (lf 1646727) (lf 1646727)) (lf 16040927463)) (node (node (lf 117110136348821) (lf 3375425) (lf 117110136348821) (lf 117110136348821)) (node (lf 8781505959783715618958) (lf 6641611576436974796824) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53331750395977) (lf 1108015261108060268) (lf 53331750395977) (lf 53331750395977)) (lf 132507192090799)) (node (node (lf 119307280507017) (lf 3309943) (lf 119307280507017) (lf 119307280507017)) (node (lf 30239992635415) (lf 9371909846634584522782) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287332377) (lf 9445525681745670045718) (lf 53332287332377) (lf 53332287332377)) (lf 1675403390463279156))) (node (node (node (lf 1543577607) (lf 70927023743073) (lf 1543577607) (lf 1543577607)) (node (lf 10847144912193109418018) (lf 94568603549726) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12685058221) (lf 1044920334828765192) (lf 12685058221) (lf 12685058221)) (node (lf 1153045214564942040) (lf 9445669815625443835960) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 1171471) (lf 3522845) (lf 1171471) (lf 1171471)) (node (lf 90673421238057828838834188) (lf 116561118134336) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57730333745161) (lf 1098968479434702884) (lf 57730333745161) (lf 57730333745161)) (lf 1621357445551784008)) (node (node (lf 84023517438318590189256710) (lf 3539285) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132504104607919) (lf 7526983236581629083676) (lf 132504104607919) (lf 132504104607919)) (node (lf 1728595) (lf 8781388844198808289288) (lf 1728595) (lf 1728595)) (lf 70926084202605)) (node (node (lf 1269907) (lf 10940039198) (lf 1269907) (lf 1269907)) (node (lf 105015642742935) (lf 954863187835650102) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311307448473) (lf 9445777883324803252246) (lf 119311307448473) (lf 119311307448473)) (lf 2023543))) (node (node (node (lf 40133852209159) (lf 2105537) (lf 40133852209159) (lf 40133852209159)) (node (lf 8486322024707295297670) (lf 12886278208) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953575599) (lf 1062934733606715404) (lf 12953575599) (lf 12953575599)) (node (lf 1876131) (lf 9445795934007196483672) (lf 1876131) (lf 1876131))) (node (node (lf 1204243) (lf 3440941) (lf 1204243) (lf 1204243)) (node (lf 8707655931444491223180) (lf 123159530176596) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1925323) (lf 1044931880975925296) (lf 1925323) (lf 1925323)) (lf 16040943819)) (node (node (lf 118209782210711) (lf 3473761) (lf 118209782210711) (lf 118209782210711)) (node (lf 12282388627) (lf 7896017197248293535772) (lf 12282388627) (lf 12282388627)) (node (lf 119311307530389) (lf 9076861008551869251592) (lf 119311307530389) (lf 119311307530389)) (lf 70926083956785)) (node (node (lf 6375596047) (lf 1143997876691820568) (lf 6375596047) (lf 6375596047)) (node (lf 1405154423445291032) (lf 7527172396562072010796) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1728715) (lf 7969930278730879074340) (lf 1728715) (lf 1728715)) (lf 9372058511608756486326)))) (node (node (node (node (lf 1335429) (lf 15638143161) (lf 1335429) (lf 1335429)) (node (lf 1297089473536049176) (lf 11275534360) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 499763) (lf 9371900852629469298742) (lf 499763) (lf 499763)) (node (lf 1810589) (lf 7969930279830390702118) (lf 1810589) (lf 1810589))) (node (node (lf 1138699) (lf 3547567) (lf 1138699) (lf 1138699)) (node (lf 6789194545579406164104) (lf 100067235512366) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1153027620231151800) (lf 792718756500865044) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 15638241445)) (node (node (lf 99516071190675) (lf 3522871) (lf 99516071190675) (lf 99516071190675)) (node (lf 131403519221927) (lf 7526983234382605828120) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027415695) (lf 1107999867945271376) (lf 14027415695) (lf 14027415695)) (lf 15906676909)) (node (node (lf 5972893717) (lf 3375473) (lf 5972893717) (lf 5972893717)) (node (lf 9002857885867424759972) (lf 9371765731446508404766) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16577650899) (lf 9076861015148939018260) (lf 16577650899) (lf 16577650899)) (lf 8892402629997261095088))) (node (node (node (lf 2483200005) (lf 115457138711704186634747966) (lf 2483200005) (lf 2483200005)) (node (lf 99517145063557) (lf 95667980976156) (lf 99517145063557) (lf 99517145063557)) (node (lf 855787295240175770) (lf 96767426125872) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 17114587295) (lf 9445669811227397324848) (lf 17114587295) (lf 17114587295))) (node (node (lf 112710479093899) (lf 3277077) (lf 112710479093899) (lf 112710479093899)) (node (lf 24741897609229) (lf 131953475846196) (lf 24741897609229) (lf 24741897609229)) (node (lf 1892487) (lf 1107970730551590934) (lf 1892487) (lf 1892487)) (lf 16577847527)) (node (node (lf 7822230218758660702340) (lf 3547567) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 62125695688749) (lf 7379562404179991855128) (lf 62125695688749) (lf 62125695688749)) (node (lf 12396716473473078755400) (lf 1153052356893474926) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 17114734831)) (node (node (lf 119309428007061) (lf 3219847) (lf 119309428007061) (lf 119309428007061)) (node (lf 93696104730989123407855654) (lf 918828893258481708) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691792317210438467608) (lf 9445561710542689075222) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 2007283))) (node (node (node (lf 2617434119) (lf 2105599) (lf 2617434119) (lf 2617434119)) (node (lf 100617059377319) (lf 105563719991326) (lf 100617059377319) (lf 100617059377319)) (node (lf 1548461) (lf 1107970729612066824) (lf 1548461) (lf 1548461)) (node (lf 843877) (lf 8781713129760258621496) (lf 843877) (lf 843877))) (node (node (lf 1215997189164187654) (lf 3227941) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 95119232770189) (lf 139650862661696) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638143177) (lf 828753601303609382) (lf 15638143177) (lf 15638143177)) (lf 15638241481)) (node (node (lf 100615582834835) (lf 3178841) (lf 100615582834835) (lf 100615582834835)) (node (lf 132504104607913) (lf 774711505353801756) (lf 132504104607913) (lf 132504104607913)) (node (lf 14295916691) (lf 8560117987306438590472) (lf 14295916691) (lf 14295916691)) (lf 62129856913457)) (node (node (lf 4093878293) (lf 12080930868) (lf 4093878293) (lf 4093878293)) (node (lf 9076653869361651925158) (lf 918844286421270600) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564270233) (lf 9445795897723312766998) (lf 14564270233) (lf 14564270233)) (lf 13798732086116386258998))) (node (node (node (lf 9740205143286557491204) (lf 17248952545) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 128104447402149) (lf 14362673238) (lf 128104447402149) (lf 128104447402149)) (node (lf 12819292319) (lf 1153006726154289164) (lf 12819292319) (lf 12819292319)) (node (lf 1990891) (lf 9076861061328427384936) (lf 1990891) (lf 1990891))) (node (node (lf 12013707411) (lf 3408175) (lf 12013707411) (lf 12013707411)) (node (lf 1433647) (lf 131955757547606) (lf 1433647) (lf 1433647)) (node (lf 5167996941) (lf 1107982275759226928) (lf 5167996941) (lf 5167996941)) (lf 62129722466349)) (node (node (lf 7896026202252887867526) (lf 3195235) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339638579237) (lf 7527136358968959959068) (lf 31339638579237) (lf 31339638579237)) (node (lf 990910679573217428) (lf 9445525676248111906828) (lf 990910679573217428) (lf 990910679573217428)) (lf 141303419363565)) (node (node (lf 999886538786652302) (lf 900806791724818462) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 101717107974297) (lf 7822230230848925761582) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810525) (lf 9002947946860493013028) (lf 1810525) (lf 1810525)) (lf 16577896633)))) (node (node (node (node (lf 1204363) (lf 1153056760108089528) (lf 1204363) (lf 1204363)) (node (lf 1351843) (lf 100065759117336) (lf 1351843) (lf 1351843)) (node (lf 417835) (lf 8855355995265201438784) (lf 417835) (lf 417835)) (node (lf 8523604055) (lf 9445705834526858215462) (lf 8523604055) (lf 8523604055))) (node (node (lf 9597722763) (lf 3260681) (lf 9597722763) (lf 9597722763)) (node (lf 8560118009301034123400) (lf 116559910174766) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5704884297) (lf 1044920335634071572) (lf 5704884297) (lf 5704884297)) (lf 1099008067021611172)) (node (node (lf 86321931657349) (lf 3309881) (lf 86321931657349) (lf 86321931657349)) (node (lf 131403384971431) (lf 900812294651969560) (lf 131403384971431) (lf 131403384971431)) (node (lf 16040730767) (lf 1071975468972752984) (lf 16040730767) (lf 16040730767)) (lf 69826572574823)) (node (node (lf 3825410057) (lf 3277173) (lf 3825410057) (lf 3825410057)) (node (lf 9002857885867424645268) (lf 7896071241543333707806) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16577650839) (lf 8707601875600417259542) (lf 16577650839) (lf 16577650839)) (lf 16443662547))) (node (node (node (lf 10000343173) (lf 141304358953199) (lf 10000343173) (lf 10000343173)) (node (lf 125906229502117) (lf 109961632350236) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362575901) (lf 698139315229851656) (lf 4362575901) (lf 4362575901)) (node (lf 6510288977) (lf 9076770958549554233392) (lf 6510288977) (lf 6510288977))) (node (node (lf 112711552835717) (lf 3211543) (lf 112711552835717) (lf 112711552835717)) (node (lf 33538393350157) (lf 112162400469046) (lf 33538393350157) (lf 33538393350157)) (node (lf 7047094345) (lf 828752501791981604) (lf 7047094345) (lf 7047094345)) (lf 16577781927)) (node (node (lf 17044108140563) (lf 3260741) (lf 17044108140563) (lf 17044108140563)) (node (lf 1369155862660497452) (lf 9371810764144247308312) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 12396716473473078755400) (lf 7674512142180183867400) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 16040943791)) (node (node (lf 972878684850667668) (lf 3408255) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 101717107957911) (lf 918829992770109486) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441764505) (lf 8781587010278994346006) (lf 119311441764505) (lf 119311441764505)) (lf 2007269))) (node (node (node (lf 1122439) (lf 17249067249) (lf 1122439) (lf 1122439)) (node (lf 127005875314855) (lf 117658348077086) (lf 127005875314855) (lf 127005875314855)) (node (lf 4362592303) (lf 698140415009931276) (lf 4362592303) (lf 4362592303)) (node (lf 876647) (lf 9002983999846767853648) (lf 876647) (lf 876647))) (node (node (lf 96217938911371) (lf 3162407) (lf 96217938911371) (lf 96217938911371)) (node (lf 130304007577765) (lf 123158724870216) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311039013001) (lf 1062940781927301158) (lf 119311039013001) (lf 119311039013001)) (lf 132506789159081)) (node (node (lf 118208171548823) (lf 3342681) (lf 118208171548823) (lf 118208171548823)) (node (lf 1080969475564880040) (lf 954855490448949276) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1744981) (lf 7969930263337716285448) (lf 1744981) (lf 1744981)) (lf 70926084186217)) (node (node (lf 121506572181645) (lf 13691543628) (lf 121506572181645) (lf 121506572181645)) (node (lf 9076653868811560468630) (lf 1080973873006903368) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608356753915930) (lf 8707610890496253411364) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 16577880279))) (node (node (node (lf 110511187370119) (lf 3162371) (lf 110511187370119) (lf 110511187370119)) (node (lf 101716168335497) (lf 95669054717996) (lf 101716168335497) (lf 101716168335497)) (node (lf 17114325151) (lf 792718756098211854) (lf 17114325151) (lf 17114325151)) (node (lf 1876069) (lf 9445840980998586548332) (lf 1876069) (lf 1876069))) (node (node (lf 7748434236364146507923) (lf 3244337) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 61026184060943) (lf 139654083887216) (lf 61026184060943) (lf 61026184060943)) (node (lf 7315496973) (lf 972878684984377400) (lf 7315496973) (lf 7315496973)) (lf 132507057873101)) (node (node (lf 1677910037) (lf 3228009) (lf 1677910037) (lf 1677910037)) (node (lf 64325255864357) (lf 9371846795140289593372) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098999269854716052) (lf 9445705820233207054348) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 132507192074417)) (node (node (lf 2080612377) (lf 783720904101576748) (lf 2080612377) (lf 2080612377)) (node (lf 101717107875993) (lf 8855301942174068244526) (lf 101717107875993) (lf 101717107875993)) (node (lf 6241820749) (lf 8781623046772594769956) (lf 6241820749) (lf 6241820749)) (lf 16577798361))))) (node (node (node (node (node (lf 90119) (lf 17248985273) (lf 90119) (lf 90119)) (node (lf 6510092319) (lf 819754099167117364) (lf 6510092319) (lf 6510092319)) (node (lf 101716973658265) (lf 8855301945472603127860) (lf 101716973658265) (lf 101716973658265)) (node (lf 1843421) (lf 9445795905419894161444) (lf 1843421) (lf 1843421))) (node (node (lf 110512261243017) (lf 3260675) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716168319113) (lf 112161729380396) (lf 101716168319113) (lf 101716168319113)) (node (lf 8657575993) (lf 1062934733740933134) (lf 8657575993) (lf 8657575993)) (lf 893029)) (node (node (lf 46732801155093) (lf 3424565) (lf 46732801155093) (lf 46732801155093)) (node (lf 91276186993368266130636814) (lf 7526974227183351070744) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 990906280989769868) (lf 1153022670079524920) (lf 990906280989769868) (lf 990906280989769868)) (lf 16175177957)) (node (node (lf 3825410071) (lf 3244397) (lf 3825410071) (lf 3825410071)) (node (lf 134702322573461) (lf 7527082316872943042590) (lf 134702322573461) (lf 134702322573461)) (node (lf 12618104422856315822162) (lf 8781713106670514438158) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 141303419347153))) (node (node (node (lf 872488965) (lf 140753864851676) (lf 872488965) (lf 872488965)) (node (lf 55528894341157) (lf 117657945423896) (lf 55528894341157) (lf 55528894341157)) (node (lf 1548443) (lf 7822338331533634011208) (lf 1548443) (lf 1548443)) (node (lf 17114603743) (lf 9445804913718660546598) (lf 17114603743) (lf 17114603743))) (node (node (lf 1155085) (lf 3326221) (lf 1155085) (lf 1155085)) (node (lf 11611234443) (lf 100067638165556) (lf 11611234443) (lf 11611234443)) (node (lf 1459221260487196676) (lf 747682760361295894) (lf 1459221260487196676) (lf 1459221260487196676)) (lf 7986864231)) (node (node (lf 117110136316053) (lf 3506491) (lf 117110136316053) (lf 117110136316053)) (node (lf 8781505959783715651750) (lf 1080956279747117080) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1958031) (lf 1071986464089030764) (lf 1958031) (lf 1958031)) (lf 13503584177088541540398)) (node (node (lf 101715094462613) (lf 3228023) (lf 101715094462613) (lf 101715094462613)) (node (lf 31339772698647) (lf 8855355976573503766558) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348809) (lf 7969786155846221561878) (lf 53332287348809) (lf 53332287348809)) (lf 1108019665060905138))) (node (node (node (lf 738671712145571973) (lf 1153061708313116862) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 8412526040113556504708) (lf 131951865233436) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953559213) (lf 828747552714588168) (lf 12953559213) (lf 12953559213)) (node (lf 141302345441489) (lf 7969930289725995352120) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 918828892453707914) (lf 3391773) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 90673421238059478307651620) (lf 139650191573046) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57730333810761) (lf 1044925283906158628) (lf 57730333810761) (lf 57730333810761)) (lf 13282160193960349040712)) (node (node (lf 47832447049751) (lf 3342673) (lf 47832447049751) (lf 47832447049751)) (node (lf 132503030849709) (lf 6715326497336932417564) (lf 132503030849709) (lf 132503030849709)) (node (lf 16174948553) (lf 7674584199774221926408) (lf 16174948553) (lf 16174948553)) (lf 9372026984762366017710)) (node (node (lf 253979) (lf 10200834072) (lf 253979) (lf 253979)) (node (lf 100617327796375) (lf 864791195288076342) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272277) (lf 9445705825730765193238) (lf 15101272277) (lf 15101272277)) (lf 16443416757))) (node (node (node (lf 1237127) (lf 141304358772929) (lf 1237127) (lf 1237127)) (node (lf 8486322024707362447522) (lf 11678318638) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8523341871) (lf 936833944040112140) (lf 8523341871) (lf 8523341871)) (node (lf 1892581) (lf 9445831958406169002064) (lf 1892581) (lf 1892581))) (node (node (lf 11745222791) (lf 3326247) (lf 11745222791) (lf 11745222791)) (node (lf 130303739076749) (lf 123158993305676) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679563) (lf 828759098861748272) (lf 1679563) (lf 1679563)) (lf 16040960235)) (node (node (lf 118208171532435) (lf 3318163) (lf 118208171532435) (lf 118208171532435)) (node (lf 12282405043) (lf 6715398554930970476572) (lf 12282405043) (lf 12282405043)) (node (lf 64327403610133) (lf 9445705818034183798792) (lf 64327403610133) (lf 64327403610133)) (lf 70926084153425)) (node (node (lf 8117414155484147122316) (lf 92369916723224) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 35737953542169) (lf 7527055302971760164908) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827027) (lf 9445525689442251440164) (lf 1827027) (lf 1827027)) (lf 16577781975)))) (node (node (node (node (lf 1106053) (lf 17248887001) (lf 1106053) (lf 1106053)) (node (lf 6510092313) (lf 1008922875703066708) (lf 6510092313) (lf 6510092313)) (node (lf 12953526441) (lf 9372026952319524274228) (lf 12953526441) (lf 12953526441)) (node (lf 14832803997) (lf 8707655927592038826022) (lf 14832803997) (lf 14832803997))) (node (node (lf 7379454317793297612932) (lf 3449251) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128105521225897) (lf 131952938975276) (lf 128105521225897) (lf 128105521225897)) (node (lf 141300197695665) (lf 698140415546802196) (lf 141300197695665) (lf 141300197695665)) (lf 827429)) (node (node (lf 83418980840614172431630340) (lf 3408183) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 97318524510351) (lf 6715326495137909162008) (lf 97318524510351) (lf 97318524510351)) (node (lf 1062970472298815628) (lf 1062963871671484496) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 16175177901)) (node (node (lf 48932092846103) (lf 3260783) (lf 48932092846103) (lf 48932092846103)) (node (lf 134702591025301) (lf 7379517371482252951582) (lf 134702591025301) (lf 134702591025301)) (node (lf 14967054551) (lf 7674584206371291693076) (lf 14967054551) (lf 14967054551)) (lf 132506789224625))) (node (node (node (lf 1409392645) (lf 134156258083004) (lf 1409392645) (lf 1409392645)) (node (lf 99517413531813) (lf 86871887822876) (lf 99517413531813) (lf 99517413531813)) (node (lf 1466539) (lf 8855446073854818779212) (lf 1466539) (lf 1466539)) (node (lf 14967038111) (lf 8781478938181588418608) (lf 14967038111) (lf 14967038111))) (node (node (lf 9887797112474035109892) (lf 3424531) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 8633859947400709554314) (lf 116560312827956) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430052487) (lf 1044920335768289302) (lf 14430052487) (lf 14430052487)) (lf 16577798375)) (node (node (lf 6641530511650192507012) (lf 3408193) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8781505959233624260750) (lf 7379508360984463310872) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843418185) (lf 1108015258960576620) (lf 62127843418185) (lf 62127843418185)) (lf 140203907735783)) (node (node (lf 119309428007063) (lf 3342711) (lf 119309428007063) (lf 119309428007063)) (node (lf 65424633258023) (lf 9372026940224896368670) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332287234073) (lf 7674674279463350894614) (lf 53332287234073) (lf 53332287234073)) (lf 1675403390463148084))) (node (node (node (lf 2617319431) (lf 70927023743041) (lf 2617319431) (lf 2617319431)) (node (lf 10847144907794593103878) (lf 95668115193886) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12685058205) (lf 1062934733338279944) (lf 12685058205) (lf 12685058205)) (node (lf 1153045214564942032) (lf 8707836081472738623544) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 25840603750411) (lf 3244321) (lf 25840603750411) (lf 25840603750411)) (node (lf 90673421238059478307602444) (lf 117660629778496) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14564335817) (lf 1107975678689460260) (lf 14564335817) (lf 14564335817)) (lf 16175145191)) (node (node (lf 84023517546404981246148614) (lf 3424599) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106114751766697) (lf 7822131141761518780444) (lf 106114751766697) (lf 106114751766697)) (node (lf 5839167571) (lf 9445471630853560107016) (lf 5839167571) (lf 5839167571)) (lf 62129856946225)) (node (node (lf 1269899) (lf 1376419) (lf 1269899) (lf 1269899)) (node (lf 135802505322663) (lf 1144014372185554998) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564368537) (lf 8781713111068560949270) (lf 14564368537) (lf 14564368537)) (lf 69826975031351))) (node (node (node (lf 1188963496369373188) (lf 17248952545) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 97318121824421) (lf 13423149128) (lf 97318121824421) (lf 97318121824421)) (node (lf 12953575583) (lf 1071941932861472780) (lf 12953575583) (lf 12953575583)) (node (lf 1925351) (lf 9003083083436616695896) (lf 1925351) (lf 1925351))) (node (node (lf 1543675923) (lf 3457325) (lf 1543675923) (lf 1543675923)) (node (lf 8707709976289488486540) (lf 131955623329876) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1663115) (lf 1062946279485440048) (lf 1663115) (lf 1663115)) (lf 16040943787)) (node (node (lf 6715326495144419672198) (lf 3490145) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16308953267) (lf 9371756723147742019612) (lf 16308953267) (lf 16308953267)) (node (lf 121510599237781) (lf 9003083039456151584776) (lf 121510599237781) (lf 121510599237781)) (lf 111225898279995991998988336)) (node (node (lf 34636696838159) (lf 92369916755996) (lf 34636696838159) (lf 34636696838159)) (node (lf 1405158271937331224) (lf 7822320301741961707564) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1728667) (lf 8560226089090658467876) (lf 1728667) (lf 1728667)) (lf 17249001717)))) (node (node (node (node (lf 1138823) (lf 1153056760913526968) (lf 1138823) (lf 1138823)) (node (lf 1297089473536032792) (lf 94568200896536) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 499755) (lf 8265042170506912530496) (lf 499755) (lf 499755)) (node (lf 6510338135) (lf 9445669805729839185958) (lf 6510338135) (lf 6510338135))) (node (node (lf 1006739467) (lf 3178761) (lf 1006739467) (lf 1006739467)) (node (lf 8560118009301034123428) (lf 105564793733166) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1153027620231151792) (lf 828747553519894548) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 16443613413)) (node (node (lf 117108257235091) (lf 3178809) (lf 117108257235091) (lf 117108257235091)) (node (lf 131404458762415) (lf 7822131139562495524888) (lf 131404458762415) (lf 131404458762415)) (node (lf 1827025) (lf 1153035864219058256) (lf 1827025) (lf 1827025)) (lf 15906480301)) (node (node (lf 31337759285257) (lf 3457393) (lf 31337759285257) (lf 31337759285257)) (node (lf 9002857885867424759956) (lf 7379562407478526738462) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134423) (lf 6493992586751244533782) (lf 14430134423) (lf 14430134423)) (lf 9445818464106941382832))) (node (node (node (lf 172037) (lf 115457138711704186634616894) (lf 172037) (lf 172037)) (node (lf 125906229469349) (lf 98966515908636) (lf 125906229469349) (lf 125906229469349)) (node (lf 1548349) (lf 129752774959212) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 8707836077074692112432) (lf 1843297) (lf 1843297))) (node (node (lf 112711552835723) (lf 3293461) (lf 112711552835723) (lf 112711552835723)) (node (lf 59926403964941) (lf 139650057355316) (lf 59926403964941) (lf 59926403964941)) (node (lf 126458200129670) (lf 1153003976569085974) (lf 126458200129670) (lf 126458200129670)) (lf 1958119)) (node (node (lf 7822230220957683957892) (lf 3178821) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62126769446959) (lf 7527136356769936703512) (lf 62126769446959) (lf 62126769446959)) (node (lf 1513262256791060552) (lf 1153056754939986038) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 16175194287)) (node (node (lf 119309428007049) (lf 3416479) (lf 119309428007049) (lf 119309428007049)) (node (lf 93696104730989123407855638) (lf 954857690277511212) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691792317210304249880) (lf 7969930271034297679894) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 16443662549))) (node (node (node (lf 9597689991) (lf 17249067249) (lf 9597689991) (lf 9597689991)) (node (lf 96218610196615) (lf 109961766567966) (lf 96218610196615) (lf 96218610196615)) (node (lf 1548445) (lf 1153006725885853704) (lf 1548445) (lf 1548445)) (node (lf 876645) (lf 9076861034940148318264) (lf 876645) (lf 876645))) (node (node (lf 1215997190170861578) (lf 3260709) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 130303739125901) (lf 112163608428616) (lf 130303739125901) (lf 130303739125901)) (node (lf 14564270217) (lf 936839992360697894) (lf 14564270217) (lf 14564270217)) (lf 15638241449)) (node (node (lf 118207768879251) (lf 3211609) (lf 118207768879251) (lf 118207768879251)) (node (lf 864788446912544936) (lf 819747501627588636) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16309215443) (lf 8707691939896383438856) (lf 16309215443) (lf 16309215443)) (lf 70926084202577)) (node (node (lf 6241361941) (lf 12215148598) (lf 6241361941) (lf 6241361941)) (node (lf 9076653869361651925142) (lf 954873083440300104) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778333) (lf 9445804904922567524374) (lf 778333) (lf 778333)) (lf 13798700558169410289718))) (node (node (node (lf 1188989885655097350) (lf 17248952513) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 101716705222823) (lf 15033761888) (lf 101716705222823) (lf 101716705222823)) (node (lf 17114325175) (lf 698140415144149006) (lf 17114325175) (lf 17114325175)) (node (lf 1925283) (lf 9076870070726705397868) (lf 1925283) (lf 1925283))) (node (node (lf 14161191059) (lf 3457327) (lf 14161191059) (lf 14161191059)) (node (lf 26941189349415) (lf 139652339056726) (lf 26941189349415) (lf 26941189349415)) (node (lf 6241787981) (lf 1153018270220419099) (lf 6241787981) (lf 6241787981)) (lf 110016382146554406048989228)) (node (node (lf 7896026205551489900678) (lf 3342691) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 29140480991253) (lf 8855301932278463594524) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002018649834406036) (lf 9445561705045130936332) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 132507192107217)) (node (node (lf 999903581552459926) (lf 94569275613228) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12416639157) (lf 7084369475098456277038) (lf 12416639157) (lf 12416639157)) (node (lf 6510321749) (lf 9076734923155465437220) (lf 6510321749) (lf 6510321749)) (lf 17249001705)))) (node (node (node (node (lf 1335435) (lf 1153055660596461752) (lf 1335435) (lf 1335435)) (node (lf 1368227) (lf 105563317338136) (lf 1368227) (lf 1368227)) (node (lf 94905178124558540946620442) (lf 9371864829330008408128) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6376054815) (lf 8781713119864653971494) (lf 6376054815) (lf 6376054815))) (node (node (lf 11476770955) (lf 3293449) (lf 11476770955) (lf 11476770955)) (node (lf 8560118009301034107016) (lf 117659421818926) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1459221260487196744) (lf 1062934734143586324) (lf 1459221260487196744) (lf 1459221260487196744)) (lf 1892455)) (node (node (lf 99516339658901) (lf 3359035) (lf 99516339658901) (lf 99516339658901)) (node (lf 131403384971407) (lf 918826693161484312) (lf 131403384971407) (lf 131403384971407)) (node (lf 1958091) (lf 1153040262265569368) (lf 1958091) (lf 1958091)) (lf 69826572574767)) (node (node (lf 5972893705) (lf 3309941) (lf 5972893705) (lf 5972893705)) (node (lf 1499191) (lf 8855301933377975222302) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 9076536757075279380502) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16443662515))) (node (node (node (lf 11074084997) (lf 141304358887615) (lf 11074084997) (lf 11074084997)) (node (lf 6641602578041397330052) (lf 112160655638556) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4094074925) (lf 698140414741495816) (lf 4094074925) (lf 4094074925)) (node (lf 8657838169) (lf 9445705840024416354352) (lf 8657838169) (lf 8657838169))) (node (node (lf 112711552966797) (lf 3277079) (lf 112711552966797) (lf 112711552966797)) (node (lf 59926672416781) (lf 116560447045686) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436416009) (lf 936838887815544859) (lf 5436416009) (lf 5436416009)) (lf 1892519)) (node (node (lf 30238650343447) (lf 3293509) (lf 30238650343447) (lf 30238650343447)) (node (lf 1369155863667154990) (lf 7527172385566955733016) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 14027432137) (lf 8559955857719852957704) (lf 14027432137) (lf 14027432137)) (lf 17114718439)) (node (node (lf 972878684850667656) (lf 3441023) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 105015777091751) (lf 1008901985317683246) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272279) (lf 9076734915458884042774) (lf 15101272279) (lf 15101272279)) (lf 2007253))) (node (node (node (lf 10134610055) (lf 17249067233) (lf 10134610055) (lf 10134610055)) (node (lf 127004935774343) (lf 123155906297886) (lf 127004935774343) (lf 127004935774343)) (node (lf 8523358271) (lf 738675560435449868) (lf 8523358271) (lf 8523358271)) (node (lf 942183) (lf 9445705857616602398800) (lf 942183) (lf 942183))) (node (node (lf 10671480971) (lf 3211559) (lf 10671480971) (lf 10671480971)) (node (lf 103915728511117) (lf 131954818023496) (lf 103915728511117) (lf 103915728511117)) (node (lf 128107132035209) (lf 1071947981182058534) (lf 128107132035209) (lf 128107132035209)) (lf 15638012073)) (node (node (lf 100615582834823) (lf 3391835) (lf 100615582834823) (lf 100615582834823)) (node (lf 1080969475564863656) (lf 1008898685977493532) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 5973385299) (lf 9002947931467330224136) (lf 5973385299) (lf 5973385299)) (lf 62129722695729)) (node (node (lf 846763051944411276) (lf 15033720928) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1515577) (lf 954875282463555660) (lf 1515577) (lf 1515577)) (node (lf 1827037) (lf 9445480653445977653284) (lf 1827037) (lf 1827037)) (lf 16577880247))) (node (node (node (lf 110512261111943) (lf 3187075) (lf 110512261111943) (lf 110512261111943)) (node (lf 128105521160359) (lf 98967589650476) (lf 128105521160359) (lf 128105521160359)) (node (lf 9371810785588483047582) (lf 828747553117241358) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 7315726437)) (node (node (lf 1220629) (lf 3260721) (lf 1220629) (lf 1220629)) (node (lf 25841409253391) (lf 5829873772398985314328) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939109294114947084) (lf 1044936279022436408) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 132507057873069)) (node (node (lf 13745439023113) (lf 3260777) (lf 13745439023113) (lf 13745439023113)) (node (lf 64325255864341) (lf 1008898686111711262) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761367) (lf 8781713105571002810380) (lf 1761367) (lf 1761367)) (lf 141303419363505)) (node (node (lf 4362330141) (lf 918828892922937388) (lf 4362330141) (lf 4362330141)) (node (lf 12416639145) (lf 7527172397661583638574) (lf 12416639145) (lf 12416639145)) (node (lf 6241820701) (lf 9445705833427346587684) (lf 6241820701) (lf 6241820701)) (lf 16577798329))))))
set_option maxRecDepth 524288 in
private def p32619 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdc80ac5650949404e6a3829f005a01d4189804b1b05404602d80ef1b1e06cc045500f80b605ec047827d201b061c6f4500b809a00160a7800500e9402635187990fae15fc2c28ded00d21afc25b84b92002135c4c08d4712ce0134016889f200f061403a500587663fba801c92b13061b12800c4b91fff1a0c3644ffd93023fee03a8ff992ce227a7fbc1ad00b2023a7fac6bb07b7017425b43d987b210a41ed4ff380763eca0a6c05103d605327f8c051012e00327a9c2191ea53fbe10d8fda9fdb05d4009808a9fd7086c17c824f01a23fa64708fe7935222aa7f2c6711fc7164c25b4fe18026003c0b74fdf801e05c27eec21b049e3e0c03a4fdb8d4a01541284fd9843603bc0c083a704a2053c7ebc8e31fab264445f439d852613840484399873a108c1cc4ecb80d23b2a7e9c15d0c5e167a7e8c5491f9f18943274fcd8cca1f444ba89b513493b663188735108105de23d8ed882e705dc00c81729e4f1f947934fcb843a010c11f499981e604ba477c99911dd3f26151830a9f8f1b9c3a34fc5813a03027e1c0df00453f0623a847904d93efe23983d28cf319e40114fbd81e605c27ddc6670cd21d1a747c30b10423a3a7d7c92b130523ae7d788ea8457086401882c304553ee607981349f6f02740754fb58c5617ca7d9c09d01893ec6079809d00453ebe4db89bc9d57072c75585f29f5b087c7d5c6bd04d93ea6207809283ef18cc0fb4fa7884a10ac329c34f092d194632985df0ca13e964e28fa3883e24d44944fa1876e26fc488c9b112213e7e23c8eda83cb07240f24f9d881e12427cdc09d01853e660e781c901853e5e11082a700453e5617c80d49f270ea41284f9185f22a5a7c7c46d09213db61a28f6c9f1b235c4cec99113393e2e213843305d13e2610f86b90cf53e1e10d8185076601bc7c2c2511f073a4c44b458d81f616342ad4f8184fa1ae402d82689eff01cc469c8d31efb26d444c4f7b92fa23f64d488fc9ef31b1c1278f779d2625e247cc9b311f13dd64d988969ee728c41008a4a9ee30a941924f6f95a6291c0ff8a609edb0d0c5188a6d03fe292a7b5c9b310f93da622e848a9ecf17942f8850696e708641154b4b96e62d2c1018b049ecb01640454f6383a628c26c5c191030a06746c54f61942607fc50f4f5f83d6292a7aeca27143a051c5094f5b9eb630fc0be8c3c9eb706440c28c8e9eb31a0c25e84a2968706542b28b429eaf139c2834f558c4a192a3cec79d0be53d4e1bd8685006a08b27a8c68309821b227a7c3ed1e9b23744d989169e971f2c4154f4981e604c2065c63508fa211a063c0c70022032a74cc4751d313d1e30585069e8b218442247bb8f921eec33d4f43839607da79ec6271e793d062fb85ab0c813cfe30687bf105d3cf64338f3b88e2211a24dc6111059126627686310e72211c21586f0827320ac416879b0d2e19ea099c133002604e2049c49b08421262048c093001e024279cc0590121220e006888311011406050850101893cde3ed88450bce1e9a79ace8712d13ae61a28eb89d7f000475f4f338d2a09d43704f31843e0f0413f826a9e5f1d54796c6a10d953cae342822a9e53087c13b83c104d53c9e23b8842916f2364085888b911622da792c591096d222610f86b304f609a243fc917123621fc44489a312fe3c8e3eb86590d913bd60008ef49e430dbc21a4f1f89a23c7635884b69e370d9c1ea4f199dfa246278bc88912b216ca78ac2b106b53c4e07981749e23264448d4f0f8c1617ca786cf010d913c2e4bc898b9366262a784c88b133d3c1e28885171e0b165c2f94f03991217ca780cefd12f53bfe4b3893e9d2f1e3c74b4efd936a234a77dc57f0b653be62c984cf096d236e07a8434911b223446d40a5839e029277bc311061a10d277ac6830d923bce4dc84a49d7f16cc75f84a49de326444ac4eef8c0a139c2a085069ddb146c775c51906553ba613686b90d7a2122773c21f04d93b96079816e9d0718247414ee388a6078a770c12b0237046c0114edf822e04940114edd8a3633a20f1c60f03c53b6e31981cb01d207e276cc6310e8a211a76bc21f0d7e09b2452c9a911493b5622584969da7175473f4ec583923b12768c93d1d9f264445a49879352261a766c9b512713b2e35f826a9d93000434386f70946261c4d4893a9d8f26dc475495192e22542447c88f129d244e4a889711225265e0e489969d8b11240f24ec3927e259c46c4ec18c22143275fc939136a255a05fc613017d265e30a89969d7b103c36f881c9d77000434184a30d9226e649c89b512f5265e22b81e4932b0d2475b476f8ede26e44dd8994912322444cb4eb9888e124275bc40d09213a162018e849d6b10bc1974eb381760792758c221044610d2757c2a505dd3ab622a8717105d3a6e22d8e9a918f26dc4634eab81f607da754c92f120b26dc4824ea78a9e15aa752c54f0b113a8e1b382a5089a10d2750c44f023e3a0274fca21041228f274ec1e503c2113c09a4e9b86c60eda74cc1cb02b607da74bc28f06b93a564688e9393662372499c9c50916225644a89329d1f3a3c41c4e9180f6057c0df4e8f938223de4cc88f691e726ec4794e8d81e6008a745c1cb03f13a262a885769d0f26ec4dc4e85888a124205fc1c9017e3a0e22981e49127224c46541e3839204840f14e818392078a73fc0870381) (ReplayFast.packedGroup 6 0x37bc345897500161a446f847ab9bde01a4016906d2076378424287aa92eb37d43458df70f3237e46f786b11be621043538831166627b47e686e30cf60dbc3d3400b8d4e1b943eb89a5135e26d4495897511861994005814e8f5701bc3d583ee923b259c48e50a78efa1b82852c8e1135222ac8464f4f832e0dfc7a74985936a2612851c68b0ad21ec27a7c3a91e9e3e4a850c0d5213f26cc454498d9352263237bc2bf0d0e13f437b48f991f20cf283cc21b20f142760d9909b807a023a84cc72311ce24ac4c950958c4e193a846c1eb01b1418e15f84fd01610026004814aa053120c19f491f9376247c20f47ab9236264444e40059bde1eac024806900ce01746ed8d9b1a8e40a440a87ff101637b46fb8df5031a0ecc35585850f321f5c4d589af132224ac44e88c3000940a6033805d00d2376c6a38de90092366c0c590291f0a1aac6fb87f11bea197c32a8ded00ba418c6a35029805a1ff403a8df7113e40a47c9508b81de060c2b28037021d40fe10d903ea10f264445f81eb02a13b4634886e70ee61c62615c46f03e52f166c78de91bea0e641bf8b418ad22f12597ced12101267e0d9909492031b7c04547ab9202351c6f786b109b212dc3158b2f0526205440887ff101637b46fb8df50f322d040d5808f007a422c6c7893f0aca1a2c4b3899f0f552d066fc8ded1b36167c2f085510c9230ac047803d1b1e15940c18b40985706c46c785670c7e30aa597c4d91bd2421c8468fe31bda4264047803d1b1e15940cd8b410f7e2cba84cc6b109b212dc84690871bd2058c84b8ddb209e2f2284bc21f1d9542368438de90d62136425b862b1b364234047803d1b1e060459788090fe237b42cf85650aa22d02846d08d212300f4046508d896e17140de50879bd21ac426c84b70502376c827908d1fc616746f68df70d56421c8489095807a022a849cfe901a942462ce8df71bd215fc6c7819b2111421e0d29086a11b0a048468abaa11f1aac833cf930f321f5c83388e6a11b1fac1ec508b804a407a2bec03d011115e62bc85e10af942262b280370b66255c4ad89b512ce24e44d684a50cb21f5a784c025007a363c345837f0ad2129478487b0a10f363c6f482911bc2120c5648093100637d41cc837f155542160778565029e16cc461892b12b92cbe6c78de91bea0e641bf8b2ea10705f46c75081806603bc2b281d3021941fe01e81931b1d41f60d08deca0f7183c0f05079849e0cfc47cc8f911b941de01b856501de12940a7893720eb26cc45d465b8cb61954839c3a704a141c627385289f27086c7c9504f87520e9c8278df6a0df00b403a506d8316068c6cd8fe31bd91bde37286f68e4320c439041f783ee3eda835c0ef029d41a60208e8c9fc71ac426a8fe2a0bf0c4c44450418ce6008a792c5950be52c8e35784d51e4924066f7890116450c3e31f85b485a70c3c16980a3055d240632d865520d637dc4808ddb208237a44059068a083013c1d482511df723744d9889720812406480905f1bd12406835906d1bda068c03b88a1113e24ac4b3895d135e247448086b3043e37dc77d8de104f609ac1cf83ef20de416a77dc6b3043e196432a9071073e09ac13686df05ea12dc77d857f1bea16d43e888031bf21214426833ea0e30fbc2428df920df200c834506d901241a2835c7f120d31a2c6fa43cf8fb619ea1e4c3c9079e10d282fc80b1bea20546f686b31e62366c0c6804d20bd419e49589aea0cb087c1355063805a158c80f87ab1e133c2449f499b8f561f5c4cd89b313454186824867aa0bf00b480f905d9efa01c2826c1911b1d41160c28d9aa03b00740644b239bde41146f6904d1bd2202c6fa8b231bb6013c8208899136a24e480e4b238ffe37dc358821f1e6209fc6cd826b031a16142008b2309522c72826d0451bda068c03b8899113e26d44b3893911ca41346ed821b009e40746fa87f11f2637da80ec02d20393bee25b85631df541368228ded034601dc450892b12ba1ac410f904d04d61b7c25b857f0b6616d42b18df5100618fc6fc504da08a37b40d18077113e259c48e8899136a24e41cf83ef005a416c82684a4a0b7121c6fc50599be6149c6c14f938d563e4a82bc6e70e3101de03b800100f141561e1826aa0a7069c789505189060fba827c59d1b35413640185631be9412e1568434a09313b43784f7d9efa24e23ecc1db026d1f563ec865f0fa9411e016901ea08b1ac426a84b70b2616446cd8df7009a4104450889f112e24ac4b389b3135e239445d90451bb6086c35583b304a1411635884d5096e16446fb85931b36087c822839f07563b2c13f8de8a08b411440a8de8a08b1ac426a84b70b26366c02685911bee15fc0c58151208a1f5c3538df30a4e07ac6c150458f3220246fa50438d663cc2820c02d00e53e1610d818b074e3e1403b503f85f2093a81ec401164540ee18a8888a07306dc81bc28d012140d623e86351e8540ce3cc87d6a06326043645003a006239a817c3a706fe3d3c7f742d185be0b4421a502d8ae240ae1c78134a053259c47250278cea1d1a812c2df2047076c7e2502185f6093a80fc68b203b158c252501b850209e46f78de10eaa3cbc2418f7b067d40662de85510b3d405e0bd81a51b36053402881eb0012034a809c17b0d821a0c2608f5112f626044da89671272227c80981a51b1e)) (q (ReplayFast.packedGroup 6 0x3f3636486cb0d021da46fa88071bf13ebe4c180050fea1fec6fa8df90d021da436645c3800a04fc2d086c109c6170a7a7c0e100452f166f98b439e5e279e4bf8991123641422e1c00506621b0414f8d47000a04fc2668a6e827f351c0028ded027e170c4098801101a2cc46fc8df71bea1da435186810f321b144bc89b311ba268c7e689e7168612dc2bf85930fae366c1cf83b3212e376a5a1c4b91685279e35f86b71bb637cc4b0c21b2041170e6f6813f1a8e00146f489610b86164c2e28d9b03163f624b0cde91a8e06746f6813f1a8e279c6c78f4f0972172c5e287f31bee258403b4f4f9bd23ebc7a78fe300ce12da7a7c00506621b0435d86bf0d6e37dc6ed8df3009e3d3c3aa8df5208a2c9a7d7cde9000a17547d78fe3805200146cd804d098a3f8a822c8050f2d3f8e00280751142227c4958967130623947978fcd1be63e1e35b84b693cf37b409f8d471f0e279c7f190450092013c026804b1bb6366c6c186bf04d203a47de5045805a001434184b900ea2d0c4b086cd1bee1da43fc8df89fc700147ecc4c516393e1e6f68d470baa06a46cd804d005a01bc44f896711ca3f3425b869f0d761afc6fb8f871bb53f36002806900c6376c7a68d829f5f019c25b869f0d7e1adc2418ddb1be6013c17d875520f12cc60278faf043e376a4b0c8a11256260c598494f8b0e17744a789b112c13ebe027804d1bb6366c7bac3c11d953d36352903e9e6301040114f25814217ca789cdf51bdf20146fc47d18d7a415209fcd47000a0cc43608299053e204c400880d07fe104c6fc8df71bea1da435186810f321b144bc89811366259c45489a3113e01a435f8ed705ea37bc25c84b70afe164c3e887d71b3620c40268df30a4e360c06c80d5027e000c0374def80d200146fb86a30d0237e43b486c51302259c44f80771bde164c8224def92f626d449c80050d0200b425285691b1e2d0c0268f131b35300e6c78029032201d25e6cf7511512d0e01689811667259c44f807296630014594c6a320012c6e4508faf0d8d25d67d788a0811f26cc44b807680171d7c36340059bde001425c800b102a20444058ded1bf2023c6cd806712ea351c149898f0356363c2bc86510c7e2d0a4bac00b1bde001440a8974811f002c6f7880b1bea1ffc6fb8799011e1aac40a8ded043601542c283b30fae26ac4c888e304a1266e0778183029d263e0d8909a91733e0c03745998b323c922d8c0671fc515b62b685f28b2b14942f9419b80ce167425b408f9bb6002c6f786b1000a12e413f880b1bea01a410f826b078612dc3158f311b36066c6a38815080237b42cf808f0aa200f46c7856303062c820cdc00b1bde1ac4034821f04fe09ac1e18005097212dc3158f311b3609a440a881108020fec6f6859f1bf205dc0c685e116522c6c32488511649002e6f7819b0d2637d44c78ded0ac61b5c00284b90d6222e402e84b70c5637a40058ddb209e33042d886ab0d5237dc6f985950fd6147c5e6860d0be516c66f7819b0d2637d44c78ded0ac619f46f4800b1bb61ac400284b91172017425b904f0afe16c46fb8799133516c66f7819b0d2637d44c78ded0ac637a40058ddb0d62001425c88b900ba12dc827857f0b3a1fdc6cd85b11bf1066e0058ddb166237dc3558de91bde1ac400284b91172017425b904f0afe086c0cd88031bea1e643eb89ab1322238c128824d00a6360c2938df305f63784148878d0dc1066e0058ddb166237dc3558de91bde1ac400284b91172017425b904f043637e40cd8d8f007a2ccc601825100aa366c0d2808a9667263c6f681a11bd1066e6fc800b1bb62cc46fb86ab131e37b400284b91bde1ac445c805d096e18ac6f4904f0afe086c0cd8b331b36300c128824d00a6360c2938df310820bec4188de105222f3c0b18b2898072cc46fb8de90016376c6f786b1000a12e445c805d096e413c2bf88e711ba24ac4d989af122e1f541f78831090a37cc4f68de0966701547ec4b31931e37b400284b91bde1fc46fa85631bd21ac445c805d096e16746cd818f0016376c02a87f71bf2413c2bf821b0b621aa46f985271b0627b46f082f9090a092c7a683ee93db0a44853495d9bea37a46c783990af20dfc60145b1831e015410d825111ce24ac4ae863f0b61269617d9058931f37a40058ddb1bde1ac400284b91172017425b904f0afe2c8c7f18df71b361aac02a880920ce37d245cc00b1bb637a40028def1a8e22e40338d9b074e062c4c78df712ea013c7c988dd1366245c1f7880f20b5263e6a38def000a1ff44ba48b99a8e002c6ed8de91bde1ac400284b9096e15fc827898f1bea22e46fb8b2312e9263e6f780051a8e20244bac4c31bd922e6027908e801737a46f786b1000a12e410f8069096e15fc0058ded12ea0a04134826b073e1fac6fb898f1bea1e644d28d8f0732066c1bf8d8f1bea37b42b1857921462cc44d081631256366c45c908a934b01a4848498f85ea37bc35880050972200c3498df90dc21d2439b8df30d4e20c43ea8727135626444c74975801637b400284c31a8d1eae24283ee801737bc3588005097201a425b8de91fc6203c40485c50b76366c6fa800b1a8e0a0484e8d8f07320dfc0c085691661002e6f78069164637dc7f18d9b075637e43588005097212dc2c5862b0afe087c836804d0f5637cc6fa8df70f32) (ReplayFast.packedGroup 6 0x21c7658269073e11cc24f8df30646360c6cd8cc10a4607ec7af449f9686001208dc0051bd226946f68d9b031e01e408d86a30b0a0eac43f880107da24ac1b988c31336053c6c780ed007a04d42ae85b312b2256c4c8896712fe26b4791411b9bd226946f68d9b031e28846fb800500f226946f68de91bc2366c0c7805d19822ce43f78df52012425c76b808502361a846f98321064612a429181fb1eb9046e17a89a51bda158c0028683043e366c0c7807900ba27ec7a88d8f12f625e44bf89e7136a26cc4c889391152256480f849f0b66000c01984f1028e35cc06d8d8301d203847cd811b162d402600286830d7e01e402e839f0fca279c36486cd1e5e197c3a4875f1be637c43738f090e8e095404449e7934a37b46cd818f13cd2ce66f48de11bda37e42428651012618fc59c4ffd806e09b27ecc01d018126966cd89a500f23ebc6fb8d47000a3f64351894b20093f6603c81b709ae376c13e8090934b001403c8faf1bee1a8c26b8d471b3601746f489a50756376c10f86bf096e15fc2c78fd91bc209e484e8ecb04d2363c18a831106260604077852907ae360c0a784ef06da22f44618023136a24ac012803b110226bc6b987d70cc63fc27ecc07909ae017435f84b70afe3ebc6fb83ab000a1a8c6a386c910fe25e44d989a31f9b40246fa807909ae3ebc6fb83ab100a37e424283ef0302363c01e900e9f5f135c2c88ff49d4711cc75148cb9196107c493c971124d3de61b981349eef016c13e859c961707ac5854f2983d6025c0694d478d060012615c1d3015d0c3e403830f1bf1300e273850a9793086c17d87551ef12cc6373867a93f700dc7a889b904d926967c9894b9eee1b2244fc21f1f8207ca3e8d07512f11d7609d8cc11b0607ac5648c2b14ad170e10f825d04aa26921ddc2f501a909ae10f826b04d20eec77b459d843e1f4203ccd47000a131403c43c5902637e209fc9b7129501e66a380791bb6013c00280791bb61a943ae8ded1a8e00140cf8b3080f304fc1e2857f0eba37b403c8de11a8e09dc2e1426d8d06405209fc3c50afe1d746f680791bc2351c0028de9034604fc024804f009a012c6ed8d9b1b06087c35f859d062637dc136839f207a200209fcde90eba37b46a381a3000a0f1409f859d1e5104fe6f480050eba37b41e28d470d82366c09f8df7113e12bc0348ddb0536413c3f58bc8913f0f14002875d1bda37a46a38d9b027e37dc44f86bb034601e46f089fb0d421a946f98ddb062a1fac13649fb9662001244fcde9000a1b0410f8ddb0536413c3f589fa878b1d746f680791bc2351c002889f18060f146fb86a31f5e019c4ba90531bb60e7c10d804f204209427d7cc03113e01e46f08d4712ea376c02780051a8e1d746f68d8f03320f14794cdf70d462cc24bac2771ee90f16601889f078a25d46c7806720a525d644f8c030eba37b403c8de11a8e001435d80670fea3ca46fa8ddb0d021a9402786c912ea3f8a601c0051b36300c6ed86a51a8e1d746f6804d031a2cc2601c75d1bda351c0c6889f00f2378413b8fae913f1d746f68d47000a37a40d1889f1bb61a9402780051bda2cc60168ffd1ea12ca63ce85f301f6156a09fc585027d26967db8fc103ed227e00286c10eba01a435f84e3096d1d7603c8de11a8e00143ae857f0b22164c6fb8d9b027e37a44d2880112562284461889e934b0e7c1d98ddb04ee425a44fc185201504fe1d5818b100224ac09f48018d4626923aec0791bc2351c3ae8801009e2cc413b8dda90031d746a380051002366c5948fcd1bee1a8c6018067000a414c1cf83c11bb6086c44f82509f9b2ca44008d9b00ce1d746a383c51f9a3f62594c00511422ca44958ddb13061a947ff50598ad2129244fc8e71256260c3648681101a37d2400cd47100206147ec48018eba001444f896711ca2ca46ed9005100237da594c8a11256260c3ae80791bc2001410f80690d7e09dc25b8ecb07862ca23aecd471bd21d740ce80771a8d40064028df49fb341bc6a3475d80f237846a3800511421d744958049009e013402589831bb6366c6c186bf062612dc7d58b288ebb01e46f080051142227c4958967130623943ae80671fb237dc3518f932002376c82ac6bf096d3f6600286bb0336400435086a51be63f646ed504d843609423aec89f12ce2394450892b130600146cd90451bb601a435f875d096e2ca65948df6a08b086c35290728ebb1aec450892b130601e46f0800500d212dc80086550d421b346f98749062a3b5c3f287f90e8e37e4373875d1be10b4e37582d29fb30c547d54fcda0a641327d5c065043e0f447d549a5930626bc79145c3800a133410f8ecb1eea0e7c4d28d9b1256063409fc8a11186402a03cc5c31a8e04fc03c8fd91b3616740cf80051bee1a8c2668fcd207b24ac45080769f9b00144c18fcc934b26bc4c18005073e0f0c6fb86a31e45023e43f905080f300146a3813f0b8601e4598808f1b363dd46ed86a5134a4086473892b13063d427bac21f1ee9023e5988005099a06347d78ddb134a023c46e49a5800a1a9410d824f1e9a26927d7c21f1d960f0c6fb8585207901e62e180051a8e04fc26683310d820a640348fd91b360f047d7892b1142414c6c78029033201e27f1c029033201d27d7cfaf00093f6600284cd031a01dc450892b1f5f260c7d78df70d46))) (q (q (ReplayFast.packedGroup 6 0x37842938df30d421d5408d82f31bda351c7d78df70d8a25e44bf89b31322268c48d8fcc85e704346f48d9b011e01e407680511b061afc0a48de10a4e37cc08d80050982127a08dcd9b01da1afc03c805b023612dc002810d1bd20eac6fb85911bda0bcc2608a2085e700140868de91b3603b435f807900b6046c25b83ab1bee16446f684c1021a37a46cd808f01da1afc03c805b023612dc1d58df70b2201446c181490eba378208dc11b000a04346f480791b36023c25c80ed00a2360c35f81491bc2149c5e2414980b6087c13c831304d1046e0028d9b011e01e4341810d1bd2135c6f684b901da0e7c1d58149212e37dc75f808704f2158c4008b38811f04346f48079061a37b47d78df71b360eac07686bf00b6023c25c84b70afe0bcc84e82791bc2046c6c1815183d6120c0a883ef123a230208dc0ed00f2043404784b900b60c346f6909d04f2378401e80051bd23ebc6fb8d9b07561a8c35f84b71a8e15fc2938df320221d5408d42f3800a04346f48079061a37b47d78df71b360eac35180ed0d7e016c04784b9096e162c187857f043e33046c780ef006e053c45e88c3136a24ac44089af0fae1f543318799001a37d404a82f31b063fc46b9803b0046227c07e81eb06da2c3a179c0791f5e37dc2938df3106237ba176c2ed084a0bca188c5e30a51046e08d86c4861f03b435f807900b6043404784b9096e0c342e28dec861b043404784c10009075607f81bc821b01e40868ded036e03b413e84d7012104366cd8189000a366c08680511b0603b403c827d043e016c35f8269062637841918df30eaa3ddc6fb85850d46075404884b90d063afc361856312fe37d44c88959061d0756076807904fa087c6cd8ecb073e016c7bb8df70b0a06c46c78955011a001435184b9211104366cd81891b3601e40768f771bee161413e821f1d960e7c02d810d078a12e4842857d1b1d046e3e8814e821b03b403c827d043e3b2c1cf8f771bee366c2c2800503620c42076cd9b1bb60c340768ded0312366c6ed830d075a360c002805502361a0c25c86a5043604346f082f91296093a086c0791b36376c186810d1b1e00f40ea805d03ad0eb603c810d1b1e00f40ea800500aa046c34184b900ba1a940eb892684a7129480f855d205637d20ebc28d0111043602a811b097203b46f680050d4a086c6618cbf01de15947fe8037127e24dc49c893d12ce26cc4da899111ca21f445d8957116a0034845810d03ae360c04d8099075a094c067814a875b11041d683b1083e24a449a89650b6616dc2c185810bf617720ebc05500f2046c0768ded000a12e40ea868300ba1a944938079051a255404441d5800a015403c811b0d0612e40768ded0d4a086c6618cbf0362020c6c780ef0aca3ff401b893f126e24f44b389b31322260443e88bb116a0034840810d012a35cc0e881d703aa030445f8d830e9637c417189279bc2149c5e48df28e97001435280050d0612e42938df30e961b0a45fc05503d6053404d80990296160c2c083ad07620f262ee841f124e258a08dc0ed1bda01e402a80050d4a086c08d83c90362363c077895b1bc222fc02a821b05f205347eb824e92b703b46f68079079206c46c7895500ba0a34046495580f200ec43f8b2f1ae521fe002802504db130413643c980aa0014352821b0792378443f88bf9b06149c6f9875505f6093c473892b1306264c456c7231153195c362487f800a0154352821b05f2429412743c9a06e01e21e2c11b00f20174002898f0623363c34184c120ed03b603c805d000a1a9426b8faf1bee0ecc07683111bc23fbc473892b1306351c00286c50ed20f12188c079051a263c84140ed80f201547d78df7076606dc26b80050d4a40e46f08fef11ce238c4958991130626bc45f8311029e03b40778d8f007a40b48198df48623001403c84d71a8e0174352857f096e1adc6f987550d890c366cd8ddb00aa0014047830d098237b208dc11b00f10c366cd8ddb1bd20e9c0028fef11ba26cc48b80791f5e0f6480683ef061a06cc6c78487205e3c4a186cddb1bd20e9c50e408f934a37b46cd80051bd2023c6ed82e184361a941d390211fb5046e2bf85851fea37da047c9a500f2017410f86bf011e09e47658269062a0c4c08d84b70c5614a42f687eb0b3d046e08d808f043e1afc03c805d04f209a41898d8306220bd4765839f134a37b46cd8de9031e020c1708df707ae16141b68023012a07ac0a888bf132222b406d42e1800a1a0c10f86bf00f2017413c8269062a37cc35083131b060c3417a8ecb073e26946f68d9b031e33041e482e10d8625e44d981eb10fd0b8600287490e961d446f88df905c212341af487f915222ec004c00901b5046e047821f0d7e01e402e827904d20c4c6c18de902360222400c7ef1be9046e4d28ded1b36063c03c803d0236363c33185651e1227a43df8df4823701e40028025007a00ec6c78d7301de09b47f88f6b126d023e35f89a51bda366c6f4818f000a01e402e8de10236200425b857f0eba37dc35183ab011d1d7635f807900ba12dc2bf8de90fd6425c76b82f50eba406c6f9475d9bda37a40c7800500f20c8c6c1875d0fde37d42b185b312ae25644aa89b5132226cc49c88ad11763ff480b8d8e8ebb37a46fc84850eb9200608d8de91bc21afc10f89a51bda366c0c7807900ba) (ReplayFast.packedGroup 6 0x2f262ea8088978b0cec06a82b1012a03125a1c09f055d2ce6028908c965f249427d8970962f11bc24b4b098db229e20a6c0ef02992c0627c8f5893f73d644b8c9710a710c461888a5e89431594250477f891e1dfc1ae49f58c0e209a4f6ca2912be284a4f4c3bd02e9251e02a90448a6f24ec3ae863d0a6d20061c78572815f14dc0578801128d279e01d8088937711b424a497d92fa1d744dcc63d0a751b3649c876b1d261b324dbc055074e26ca4dac6351d1526ce3418250924b00cc49249b18ed61b2a4d7c68b094926b6341867e924f07ac49380d893570be404749a983d62c3a132c1f308ea11e413249a58402081c51e8ac913471124740499b88de07ca4c9c47503e526461b480fc931f159449f49838502016c04649778caa128a069c0d313ea3f9c2c0491584f2016c48a49718eba24ea4b7c3a71575259e20083d892cb0a0437046cd92f21b2e36686550d95258e3b58bdc92bf18a40fa495d80ba3c72275c4eb0149256e7ea800c92b318cc0fa49579b320ecc6f54955874e0ea46cf494b89f6128a4a2c01300b223724a1c9b9125524fe4958683006e3bca49cc0531e9924d6352824e92571a0c36349298ed61d6c70049279fd2092a492c4fb1eb1248e36b87fd10121e9c33d492195922b7443c8092923b18a4745491b8c12078206dc09701b50c467aa86250621245618a890d8d7209a2483c63308fa3a2a085c10b11cf3b3c00648dd82e205d423a86331d15233e067888282a301440a848cd830641da135c27704d5230e0298fea9183017c7f648bf809e3f7245ec1c91d3919fe3528bc8801719fc005489f8396227a45dc195210122d610f8ee89163012c7a648af8d5a27b237bc74f0ded22ae027903e8cb7015432d48a784323caa451c6131d6508a610c8228845b086411641d9838a0762450c3e11d35092e10d824a849f086c127424d8436093241ac821106920ee410883a906f208441b4833904220ca41cc8211071221e2608ffc81e324d40784885926a2452440c935119921fe4b8896e90fb25c44a148019256229a3f6c92b1141160e4d885828faf26c44834663936e198a2d9c9b70b651f564dd890c8fa326444d5475d935225123a5c9a9119d1d164da88a28afb26cc2be466592ee19922eec9650bb9198e4af85dc883f248c20f45b7924a107a2d9c921083d03c645880f08b0722bc078400d910e00322c0c885001915f643e800c8a4b072483d449f80ce3f921cec1b707390f1610f8f8084571a2411543b188da3ae21d6c0671df10dc63598f32861f072474140fd839a03f2157c221055d09a610f826884cf087c13341df8392077a0f0c1c903c1079e0e481e6848f08741234245843a0912120c21d0481090e10e824284cb087c132430d84460dc211fc21d047d07d60e581f483f7072c0fd41f3839607ca0cdc6bb03350b4e032904284a70884169411b80c2417a086c0691dad03b63088eac81b70c14047c21b2126093a03cc1530045001606d8079011e00141868de901da135c83e40ed80f2023c1868de90d7e036c02c84b70b2641f2002c00500f203b434184d71bda12e46ed86a501b605ec4fd8f511b1e25ec4da8939021a37a4129800102360942086c07909ae37b40d080da81db376c0768de9000a1a9410d80db02f601e40478059021a37b46a38593096e3fb435b9039073e37cc1878de0821b001435280db02f601e40478059075903b606d817b00f2023c02c907f0115036e00280ed011e036c35f819b1bee1a8c03c8059096e164c6f683ad000a023c35f819b1bee1a8c03c8059096e164c6f6830d02c6425c8098ed681b703b406d808f0b2637b40028ddb0d4a01e402c810d075b022c01e8d8f05e713044fd410d811e164c6f680050982043206dc0051bb61a9410d80ed00f2023c02c84b70d6e37cc1798ded1a8e06b406d8de920723fb46f0839f061f0bec3aa90030499036e03c808f05e637b40d680ed00b212dc35b8df31fea37dc0028ddb0d4a086c66083df0752036c6c185251fda0c3c12682f5133e022c6c78011007603ac6b9847503a60f54424842306ce077c5808b0906fe20c4789430f9a8e01e40478059000a239c46e892b1366260c48b86c507da1d446fc899f1b1e0dfc80040db80f2023c02c8053060a3e4c47089a91156022c009803b02e235cc0f4809701b50bce0028ddb098203b403c808f00b200143528d470d9225ec4da8939021a022c01e887f1b1d07e60d5828d1e7103b603c808f00b233040768ddb043e1afc179803d01e6069401184a91f7a3f0431980df03f10c3613e8f7485e701e426b8ded01da376c35f82f3000a12e46c785651ffa24e44da89570b6615fc4fd8ded1b1e15940478079000a1a8c3508df71be63ddc7d583d10e8a25743cd87ec84a7023c0798079007a0014341825281db12e403c84d71bda043400286a505e61a0c0478059198212a4076803d01e63ef40ba847504a2014c77a8d830aba037c7a481350046113c75842518d4a086c4a5825081db12e403c84d71bda001435280ec85e7046c6ed808f00f20e7c84b808700b23b5c35f821f095205cc7e08eda823701e426b8ded097212a400286a5073e01e40478059021a05d407980ec821b0014352808f00f20694076c9fb1b1d023e6cd810d1bd2061c0868de900f203b46cd8005011e01446c186bf0292)) (q (ReplayFast.packedGroup 6 0x21c7af41d58d661a548328269048a3a8c121413d8216025c6e98051014e13642698e751cca142401984fb124a276c52c8a23126e04f42be410b815e390c0538dd31cd6042c02e808b007e00f470282ed1b2a0ae40c18a168313286450f81118666285a085c0af1c8603340538dd31cd6042c6ca803d0362395c24181eb03aa295c52a809310960444223849108560bba088c0af1c86374c0f5848314aa062470280cd1a5634bc08882bd05660944742823f051622da128c45908da11ac2388a4f14a6298c17e83a303f33e9441a41d583e607d44af846f0c5e2b2456885a7159d062606680a7044a0ae417681119506266c526410b815e390c04b8dd300a203bc01781d503a6042c7028219057202b4452858082170a1c01f88ba815f04446c481891b2a07e4711805b04f202bc25c808d012200fc01d8e051b02086404b810b1cd6425c82a81630802374c72b805106f60e72085c1111b1202bc25c81f91c4609e402d808d0076360404b803f1c0a0864048817b004a06246ca9039035a395c6e9837b03a60144077810a81a72ce46e940af83f2388c48a8e7704f2016c0c48d95015e360401d808d09ae13642698e6b1cea39943508753131d02be0fc8e2304f2425c1cf805b031236540888d89012e00bc05784d320aa0234048857f007e05ec0b18e051ba6086402880ef12b6053a057c1111b1239940fc8e2303123654017809700b602bc31e8e6b09ae41542c989591ba6014407781eb01a502be0c48d9503a604446c48e65005e025c27d80ae83f3094473a84d9051a07e453741d789a6075a128c6a504a239ac0c48df8936f36046ca81df1ec50a360fc81891b2a0a4414682831cea395c70286a51ea63c046fb425189ae09424b7c4fb17a909460fc82490222362481c8e5704a202440d68dd307b207ac1d388e792b22e3a128d0391cae07e40c48d9505220a0c73a8e050d4a3d4c3428f0c83f304446c480530312365425c82511cca07e481c8e57006e239c702868f06f608b44688e9312de02441488e750d4a41141278dd3060a0eb435b8e7692df239c702868f097207e481c8e570312365401b837b045a234483a81111b12014c0d68dd303d60e9c6c148e7897200fc14188bb80ba02320fcce6b03f222de2608e748eff146473b41f99cd6094473284b902223624029821b03123654148878f0aca0174358808d0dc200fc01d86931c0a360473c85790702025c1ce8dd303f20e64557439d806e03bc473908a84a3094425d8e6a84a312e412481111b12094425e8e75101e39f41ce80911cae06b46e983d9090e07ac1d38ab91336294a128c291097a39d20c4c1891cd6017426b899e831300f40c48dd3034a01642d081110116022425c84d909a609e473a81d71c4506260c48e6502223624028803d00ba134c046829104f20a341418e751c46395c70283a70d0a13041284189807a062473a8291062301746f94189898e18f40888d890a5607ac0c4813b0b4200f44f681b11cae0c4413c808712de388a188c05d022202340eb8e23122a09941884149897622ca088c111052239d40a484bd1165052608882911cea05244db877f1167146c732411182223a6c012803f007a00ec7028d951b021a3c26b8091207205ec0d68e571ba60dec0e980ef116e08b2445cecf11ad04467358e9d1b2a3ab473a811b1c4600dc2b28e9b007e00ec7028d810d1e1364048817b1116395c1bd822d11ae3b3c0e9811091171a3c2b28037043607e46e980ef00aa22ec459888b1d9e15f446c893d16e602a42534e9b80ae3a6a756c1491cd637e474ec057007a3a6e04684b9136f015c4db8e75052237ce26c808c936f26dc0a4c69f0d4a052471149b79be636044db8e651d3637ba4dbc05709a602346f98d8104f2388c35289b71cca3a6e4928ecd12f637da741c571026926de13c828d050638147118e5700ae134c34286a5011626dc6ca8f0d1ea526de0d289b71ba525be1ec896e9be7146c7328df31d0609e41418e231c0a1a9425e8e009d073a0c70280570076023425c851b1cca37cc4a38e011c461a7c0a44e8380ae00ec04684b90a36399416d82430cce05244a38e229c0300e434286c712f63b3477e84a316e613c41588ff29bf30bcc6ca4df78506381434286c89beb134c6f98e64928f1a943bf808d0112251c6f9892a928f25ec4bc8ecd1d26135c73588871b2a06c40d28e57128e374a6f9c7531be3149c73b4def8a5637ba3bfc03f007a00ec7028d951b0224944a189410ea61d9c3b5888d1cee39f47218f530632395c146877e83af39940eb8085007637be6c089e78a1213ec53841d79cca39ac6c486cd1c86014c34186a503ae395c4d982f30d920e9c6ca897b1ba606947668efd01e624946c089e7050637b67028deb80721294116855d1ef1075e6c48e6b1cca0a340eb81ab0c7a374c53b81eb12be292a6f4c4b9099e37867328753125536661e0810d1b32425a287c90f076d142628485e30a1d128601b84a09bb7087c35f8d991b363b9a6cfc3230d723b9a486c3231219366e011816501d5366612a80e902e5250e4a189249b1f008c075836d08ea0f5a2b7c18f07dd15b62b7856c9b0703bc0c0814a9ae715741b981329a8f1ed433d4cc38ed61b0a16bc2d716871bac5a14cc1855a19ea06cc5e70bda14a206bc0d9000e035a65fc2fd0e45) (ReplayFast.packedGroup 6 0x25e47498939034a362402a85271ba639dc0d6859305f609341cf88c0834b1a9449c824f051a362203ec00d09ae09941398e0500fa0dec6ca800d00b6267a03ec1a51cea0994139807c84cb099402d800d213a36541ce86bf05c90e761bf837b1cf2381401f82ed8d360912172c05b20ca09a423980af1c86069473a826507be00341728ff707ae108c241849117810b9601f807d80fa38120d2c05b001a02bc7218d2d09c20a040d286b3213a381440490651b2a1a3c01c8e79073e0e04116880f11ae0b8673e8f11056712141f54265801a0acc13282bd901239d2132c00d06e60f7c03e82651c0901f634180af1c8600e41168efd012a25ec36586c5097a1a8403e42b380b60f7c00682b30732267c26b800c8567016c006803f04e62f24046426584e600fc02d84d70d7e425c7fb826906ce11cc1eb4251867a3dec36541d78bbe167a0d2c28b007e016c0ea414d8d2a090a0a4cefd12f61b1a09ec9810d9501462a88fb48013014484f90750011022601c868f202a0dec01ac941111a08b2017c4830342085a006c00d00b239ac0578e43005e009401f803d007638146ca8d8105da159415c8035011239d478e85970b360ae43478d2d02962dcc25d814911aa23647328d8911fa3bfc2888519094e17cc73b8a8909e20bf4301833d0e92152a044c4c1029500d625c814a805f003473580351b1201640578e430112388c01784b909b2134c73a8e650d061a943b586c7128625ec6c08ecd013a38044438e051b2a0874746402f8112388c02c80af1c86022c046817b034a06ac6ca8e57090604f473a828b0a363814732852706f639dc17d875b067e00bc47f413d815e390c02c808b0356395c24188b3098e18f44904089815e390c044851b1306399473a85270ed6131c3ca8ade8113087c02c80af1c8612e426c84d31cea39943b586cb12f63b3444389251b2a3ec46c04035801a016473580af1c86033401a84b909b2134c73a8e650d0605343b58e230d9625ec7668efd110e36540d280f3011209cc6f6403580b202bc721808b011a05ec0d281ab1b2a395c24180351cea025409e8e2304e638140a8c37b1ea63c641f8413d80a60be43529078812b1dac3aa807d8efe399201ac0af1c86016404581ab1cae120c0d28d95011a05ec69689831e3a0a2c71185970b36381402982f906f600d403e903f0caa1aa41168e7711a2235428f909f11fa17cc06a8095012e360204ac33b0562035404a8bc50c26030203ec8e3005f3c441f8400d815e390c6e9800d1b0200ec03e8d8900a201740178e7509b2260c78e808b011a388c2bf817b05260be472b83a70496421c471402f9cd602bc721802f0d4239dc28c8e650ed6131c0a886ca82170b9411f402f9ba601f46c480511cd602bc721802f027a388c08584b909a63994341876b0d8605460578e430ed625f209ec57f00ba36240578e4305f205341278f8711c23a4c73b898d12f21d54456402f80ba374c03e8d8900a200346c0803b015e390c0178e2305f2093c4718fd5029a022c0bd813d02f602bc72181b11cae0e9c0a8414d80ba12e40eb402f80ba374c03e8d8900a239ac08584b90d06053484b839f119a36540178f5e829b021c13e8e57031e12a4513410b80ba01f46c4800d1b0200ec6e98e6b011a09f472b8f5112f225fc84f8f1102160e7c08682f5167104f60a68d9480fb00346c0803b00ae01f4046813d1c4612e402b84d909a639d44a38e64827b015c0068d81007601f4044808d013a39ac0578e43043e243473b84d909a61afc84b80231cea1e54134847306da1d541eb81b11b2a03f42b2855515dd01f60068d811ba639ac03e8e05027a0944711827d050239d410f84b9013a015c01d8df51c021a8473b8d9f0646363a128c4b900fa381426c8e751bea1a94700413d9cd6374c0068d8100fa38140578e43027a395c13e82931c4639d402a868504a219fc6f84251898e22ca09ec03b1ba601f470280af1c8604f448b8f111d2625fc13282511cea0a04711805504960a3617d8df084a30f7c7028057015e390c69686c10d0a0a5c2e18d9f04a239da132c057015e390c1cf83a71c46260c6cf8e751cee1a14128c7550d421b1209ec10b073e04f41d38e750502388a09ec3df1c0a015c0578e430d820a5c6cf8e770eaa1a840a48e00821702bc1288e4280fb0a1c139828b1cae388c1708e74801b374c73580af1c8600346c4807d027a042c14382730516395c7118e7500aa41141d388e31e220946241856e8217029c057810b1c85052e3478b731d86129209ec057014e02bc721808d007e042e70282ed05720524542407d814e01f426989e71cc901f673580870972374c0578e4300fa388c0858e57050e0a4c7028e7500620ae434286a5114e3bf44bd86c709a61dac732410b87be063c1d383d9143901f605380af0296390a006c0a71ba639ac0578e43012e042c09e81e9001a0174017808700fa388c0a5c27d04e6395c70282ed031e0ae450b407d815e390c46186a509b239d2017c03d011203340578e4300fa06c413281f31cae120c711847908de3e42006c1e9015e390c04b8dd31b2a03bc0c1802f001a021c128400d80a2271c00685811faa3f9c0a580d1073e0bd417c810d1c4509466ca80af1c860334053807d04ca07cc0e98e23084211e417c81df146904f60858dd3027a)))) (q (q (q (ReplayFast.packedGroup 6 0x3b3425c84d109aa3994735875b203e14ec73c863b100639f2085c7250cba1c9a004c00d1ada01bc0d1818b0745000e73b856700063604004827b1c461aa4085810f01b63622087c00d1ada146c25f8e64821739dc004827b1c4600346b680031b02159c0878e65042a042a3abc4f1086f1a3c25142158d52009c21b410f80120a143ab8e048013000c10a8009021d22b6346822c91130dec5e1410f9cca36040068d6d0a1212fc4b74009821e38140068d6d000636040138567111239ac40a88091cae39e41be868d045a23647fc819d001122260068d6d098600346b680031b02009c2b3888912821fb4445c19f00e9222610a878f001a35b40018d81004e407c73c86930eff1ac43704757801a35b40018d81004e159c039866991323b34274c68f1295043e3588695021e39943c786e1042b043c2688e64829b39e44058e56821f000c6f740af89d21bc204dc36707ad00260068d6d004e01ba001c00d1ada08540018025005602bc70240038006085404d878f0ace39dc0068d6d021e388c354814d112e01d425c86b10a361b846c48695060a3814004824e829b39dc35480030ace3a4c0a6410f821e395c001821501361e3c2b3800d1ada1acc3348075113a3c44268909706e21b841cf8e050d260fb41be8e788cd31acc25c83710dc2381433e8693212e39e41cf837d045a170e78c83ec8acf00346b6804f0096388c08d8d88821f085400188151cd6158404d810f09a22c722b0c00d098635b2087c00d1ada15846ca8029042a000c3c788151cd6026c208835f05620b6c702810f1ba60b4c711804f0b85043e16d8e05056200346b68029102a39ac04d80ef101639e4346856707022dcc445810e8ac315840ed81dd0cd2123c41646698006085404d878f06be19a450a46c381e63d0a334c00d1ada0b6c702802b05622054735809b034e374c02685c3901639e43468b7311b23fe426180748ac3000c10a809b142a15842e184111eda3a5a2e1c4110b01158604d8a1508223e7c74b409b801a35b404d8e57102a0e160cf8e6a842b0a3c72b809b1cee09ec71186a9001a35b402782851c0a000c004814d849e0c14085c51b1b1100260068d6d005622e2001c00d1ada399425f8e77000609ec71186a9001a35b402782851c0a00ac1478e571cca13dc6c4809d0012026c03a8899112e226c77e8e930e961d7482681a51ba6017c07581e90b6239ac31e82150a7612041f087491e2a08a204dc00d033a35b2004c00d1ada0bd40ce88be800739940068d6d0012395c04d8e2302363624025823f021639ac0d180771132225c766909f00d2222417a80d50006053416fd01f1cf105360068d6d034601dc44d875d1cee26e440187571cf9042e03484d51e3a0e142e28b1c813739dc0068d6d009e1aa404d8d89060a093c4708fe701aa000c25f84f6813739dc3548e57001a35b40ce8a15013612e42648e6b00c6171478e409b942a273c04e800d1ada013c72b8f8514de01dc6e9889700be3a4c12782f509aa03ac0e081531e6100267328e77047e00242478e7d0eae2c2453740099cca08fc696800905be026c71186b30215026e0068d6d1cca08fc00482db1c0a00ac158804f00e600346b6802b11323bf45b9868d101639e2004c0090ac2170c0a6809b1c45170e0068d6d004a00ac1218e04813739dc354800d1ada013c1ab82f50135166e59988e48ac31b4c1af423f801a12fc6b64009801a35b4004823f1c0a00ac2b08e2302360b4c0348d891ba622241c2804b05ea01d45e68b388ac339dc0068d6d009e1aa427b8d89204a0d5c6ca82f5077e3f7227bc6a9009e10de182809b80e63e0c1274009886e00346b6800f004a010c0208e051b2a1a3c35883bf0012388c027807511323b3480a826680131a3c10c800d1ada34ac697811b111241941698d8905ea0e7c6e9804b01de01d444c88971d9a3bf444190750012128c252822d013602640a7861f03de13dc2b08377079116063c7835e8adf205428fc4c31cd513863ad83eb89f614e21dfc00d1ada05fc0cc83a39ba60e762d88e6a8713428444b4385801a35b415982e5801a35b416985b11cae068c73542d9a0b239e2159c1851ba50a3603281d484d70664133c8151cd508fe16c8389047d099635f8268829b1acc696810b80d209aa057c2db029901f603e82db04863f2c3338669070a09ac77b801704ce0abc1df843480fb0e24085400d801a02bc02e803b00fa395c0db84d7011502be6c0800d015e390c13284b909ba13847328e7509f624943b58970850f1d7429c42659b020034132807d1cae06dc048426580fa395c0578e43050e0a4c13e8e051cea388c34282b905c2234446a8e9311fa24e46c4851b1cca1dac146833c812b06b47b2407d801a02bc721807d1c46025473a82650d5239dc2d885271ba6362402a83a705f2249a132c26505650b8601882b916e5099633e82650d1e3812132c0951cea02bc721807d1c46003401f828b04ca09146e98373074e0694471880f05c10ace04a8e75015e390c03e8e23001a0b946e983a7034a237c4718efd1e220e74702803f05161a54122880f06e60acc73e439d812a39d40068039045a0df44048e7885cb025473a85b1001900de01b837b04590996270803f05163fda0d2c055074e413204ac0af1c8601f4711800d0d4a135c04a86830d8a) (ReplayFast.packedGroup 6 0x3c441698e5702f641423ecc0410fb10b6616c80371c090b6633e869b05b122ce022869b07220912456c0010a321c740068d6d1b12012c03e8e43005a01cc7fc8981136239923b3cadf09522bd2393c6170a9e253a18dc00d1ada3624025831b0ece1c9a38ec001001a1c746b648058d0a0b823b3c749001a35b4262802d027a01ca393c6db1ce91c9615c8a64827b3fe409e431b80021cdc18d46ef91fa0cf218dc0010d720c6a270c68509c10abe157843487771bbc157407d800201f473a8069207501f60008d89001a35b41dd871d001a35b402580991b0201f4702802b00e501f600083150d7200346b68d2d04de010c134807d00ca395c6e9818b20dd0eee00083150d720eec702826f06350eee000800d1ada0eec38ec4cb0cbb146473243eb8e921b2a1ddc00d1ada00ac44c8efd0776395c06b8e7900d2000428c8e651ff226041f588050d961d9c73e43eb800214647fc89810d8200346b68e6b03461b2c1f584e31f0d163e2f980f70ab50fae00085191cca227477888991d9a15fc2da85311eb10eee00083150d7209dc18dc06904d1052634286a10eaa05241704099804e012c0394001863639dc0008e750d4202641c2cff913023ffa0a6c2711ee902660a68dd3063602646c08e77000239d4350800d1ada0eec0278e2300ee0e14732875312850e1635f800d1ada0eb41c243bb863600346b680991b02009c039414d863600346b680991b02009c0269007063639dc0008e750d423fe44c08de11ff226040008e751cee0eec3aa814d1c850eee18d8e7700023cb473a414d912e427c74983eb1c0a00346b6804d063602646c08e770a36362404b82151c46053435f826f077609a21f5c00d1ada013418d80991b0239dc0008e750d0a14841f58e648a43009c350875309c32c6c03943eb801a35b4026831b013236040138073112e427c28d8f291b110c6e0068d6d00020b962628e74829b000473a8e7700d2018c711814d1b11034e2c7858b0be502660008e75001a35b42628e77000239d4350800d1ada034c702868505ca0fac026804f1ba6388c04c89751c861d5436389811ff201da04cc00d1ada0fac0278e230d7e012c6c4804d1ba601240008e7501a6381434280991cee1a846968e5709c2390c14f8755212e09a43638473078e0c6c4bd84351dfa229c7a982b11b2a010481144e1801a35b41f5804b1b1202740278e23043e01346e98049000239d40698e050d0a39dc3508313021a366c28d80411cca36543a9892b1e0200da1f5c2e5000239d40698e050d0a026473b86a1001a35b41f58074877f13c425142e5800239d40698e050d0a39dc35083bf05ca0fae7fc9030877f05ec0068d6d009a013c0258dd31c4636240cf819d1cd6395c2c98d9885cb026400680731ad9034e04c800d1ada0b946c4804b00e60b946c48e77000239d435088971ff2034c4c589811c861d543638657197d0b96021809d05ca365404c851b0a420efc72182db1f663f143098504877f39dc0008e750a3639943a980630d4200346b683310f2a29e456f84a9077e39ac6f489811ff201cc03b804d009e05ec6e98ddb1c450efe0cc80771ff2260479742e5801a35b4021821d05ca3624031809d004603cc6e9804d013201cc44d875d01ee000473a8e771a5a146c2ca8e6503ba1d4c29c84f11f350b9604c83bf05ca390a1dfc00d1ada012c73b80011cea1a843aa80731ff2260449542e5801a35b4025809900e6034e0068d6d0096010c0008e751cee225c7fc8e931302034c711814d860a24d2069ce77000239d435082db04de090c33e86c8813300340168d6c80071a3c80a40018132000c7218e77001a35b469680630a3639940698001009a013c6e98e230b620b9473584c900ee226444d8ecd1dfa1d740a68e0503aa010c2708d80829b146c732800d1ada16c473584c9043e018c274814d1b02365404e906881a7026428d8e65001a35b425f8e770006390c0068d6d01a6365401483bf00de225c74982b31c46226c3ae88991dfa026428d8e6500c634b42708d81029a08fe702804303a905360068d6d00521a3c116803707020532069c0990a3639940068d6d047e00b40018e431cee026428d8e650eb6018c0068d6d00e6225c44d8e9311fa1d741598e23043e0fac6c0809d0082034c01180f31ba5075613a81d481a704ec73b80031c860acc711821f0132146c732875b00c61ac404e804101a63b9c134802304ea03dc1b6827f0cba0f5c210842b05d614e427880c88cbb34b40ee85958a421652159c6a912c1034e0018e431cee026428d8e650eb60bd419f84830912395c4088e7c8133000c7218e77001a35b46c482fd0132395c1598e93213e0de471182d301a5159e29c83a38eba226a159c0991cae043c0068d6d0096225c039806f001a35b42618e6b0b620aca087c00d1ada009401580291c0a3654085c2890d2a0e2c1224099801a35b4016800d1ada000c7218e7705fa012c0048899112e3bf4749898b06f2388c087809902161d243ac83711cfa381440180d71cf10de635488aa81af0df445640998006390c73b8d2f1a560bf40068d6d0096002444c8897113623f484f80d701aa026481487590e92043c7498efd0c4211a438e8837207e26f471183711c0a1a3c116837906ea16ca087c00d1ada012c0018e43001239dc44d875d1132)) (q (ReplayFast.packedGroup 6 0x381434784a51ae608b211fc28d001a35b46c4804b005a01cc44e8f1111323bf4766807d0012388c15e837305b2374c0798f49047e157470284a507221a2c73c42d983160e9c1f442bd851a00346b68d89009600b403988971d262264766807d0012388c09989990aba374c32d84a4851b00040068d6d097e1972135c1451105099e342802b0d4a012c44c88971dfa3a4c453822d116224d48268363087e0bfc1818229923e23a416541d58052130c80a40ad907e11fa03ecd95001a35b403e8e57032e002471180291b12012c05684810452043c732806f1132225c7fc8ecd1d2626040ea903f049e390c17a826706b20a3473a829b124a09ac6c0428d801a35b4014804b032e01bc44e8f11050a0a3470241d59b1200346b6804b0012388c6ca802900fa395c0cb810f1cca01bc15e8dd311323b3432a86a503aa39d215ec89720ea3a4c44c821b074e03bc12588cf1b050a361bd83f084d7226477e8ecd001a35b4014826b0cfa1a5417282d884d7010c44e8f11090200346b68197048e0dcc1f84229856202b42408d95001a35b403e8e57032e002471180291b12012c037889b11fa08a4122ce4305f20cea114cd95001a35b4014807d1cae0ac46c4804b032e01bc44c8efd045238140568447069e0b6c4db40ad9b2a00346b6807d1cae065c0048e230052362402580ad0caa043c732806f1132225c7fc8efd1d26260481f824f1c860bd4133835b056209141148e0484cf00040068d6d0e921df473a84cb0d9509160068d6d1b2a00a403e8e571b12012c0cb806f11321d1415882db1b02025c27d80b084530dec11440ad815a089e732810f8a320002056cd95001a35b403e8e57032e002471180291b12012c000806f112e226c7fc8e9311fa26040568749021e390c3be8e750d4a132c363410f8e9200247118d89000224e417c8e75067e1dec2428e7c815b00346b68d9500520024711807d1cae3624025819700de225c74988991d9a02b473a810f1c860be412583a71ba607562d88e6b09924052087c0ad1cea00346b68d9500520024711807d1cae3624025819700de225c74988991dfa042c17a824b074e374c08784c90739043e03e8e570012388c0068d6d1b2a00a46c4804b032e01bc44b8e9311323bf40568e7502160bd412583a71ba63b342d890151cd5042e1ae835b050a0ac45b98e04815b00346b68d9500520024711807d1cae3624025819700de3fe44c086a509961b2203ecd9500fa39d40048e230d4a00346b680291b12012c38e838500e501f60068d6d04d600346b680291b12012c03e80ad00e901f603e80ad8ac2099a03ec8991d9a099c0068d6d0052202c16f4009801a35b46c4804b063622b473a80091cae043c169880b1ba639e403e8d9502fe02b47028371097220540388e6b11323b3480f40ad8d1a0e0403788d3045901f64568e750012395c056807d1c0902b6022810a80fb22b473a80091cae043c0068d6d1b12012c03e88d91ff215bc039407d915a39d40048e57101639e434682d31ba6043c0068d6d16e606144568e750012395c13f81d5063601f47218001164e0cd458c8321115a39d40048e5705a6374c13f81d51b1207cc585400983aa22b473a800d1ada362403e8e43009602b4702802b0012226444d8ecd1dfa1d2c06b8e79044e374c0c588bb06e60dec3478d950a3e0af40994227801a35b40ce8226847f1a3c6f54227815a38146c480010d7201f472188ad1cea22ec1bd8d9501e601940068d6d0056012c00488991dfa035c73c889d1e2207544018e7d0f560e7c7738ee502ea0c84080c62f1d1502b60068d6d00fa390c0ea88ad1cea0c6c6c480010d72012c6968275005a002444c889d0e8a3c441138065051a41940218045073e36046ca8097032e2c9c4f283ef07da220c19c81010159089e4568e7504ea00346b681d51ba6062c50a41d582f622b473a831b001a35b46c4804b000200b40ea8e790d16089c72b823f1c0a01bc44c8ecd1dfa08b41c08d95036a39ac261901e847f09fc35c86950802102c832800f0489089e0068d6d005a002444c8ecd1dfa035c70283710972407c2ea8e6a83ab089c0bd88ad1cea0c6c6c4807d1c86202c72b823f04ea381445d800d1ada00b46c4804b00fa390c0bd831b115a39d43ec807111323b341138efd047e09d4702868f094613c44058e5705c236045b982b111361d2c6e9837b1b2a0754020801701920af60e881eb0906084211fc00d0002202c35c86930dc217540df41d5915a39d469681d50d1e08fa0eac373001a35b40168d89009605ec4568e750fb201c444d874b11323bf47668d2d094a128c2ae84f1057a39ac80a8d95008207547028b7305620c7480e8136857b22b415e47d9801a35b426188091cd5147e0068d6d005a15742b8851f09490c7603e8e43115a39d41138dd302f60c6c6c480010d72074444f81eb0422120c19c8e5704fe2e02113c17b115a39d40068d6d1b1201f472180010d72012c696806505a6395c45b90651dce09d417a8321063a3814015806f1132226c7668efd11fa035c73c88bb06e60dec6ca81a901e639ac241833b044e0ae46c084c3094a15743ec84350f3f1e7c18648bb801a35b4015804b00de226477e80d71cf2227478888031cfa12141f848b7873e00346b6807d1c8622b473a817b1b12012c016806f113a) (ReplayFast.packedGroup 6 0xb2c1c187d711d92546763890512a1256e22b81e292a30b2c20e8382929f21ac385c7c110551bfe38586ff0cf5251e22f8836924f21d47e849218c12170e2e9886b0b85245e208889c861f0c3c52b4589862e162248ac86d088e227c3be490d888e21b444f48c188aa230247fc71f1071239e12d83d2861f0c3c1038add061e237c20f430f861e2b22471c45510d6181c41548df8ba61d2e435874a919f18242e148c18c0e2302466c5490c95230e2aa80fc918321bc2db48bb8822124245bc8730ef922ce2388627092a1fd442246038c12180a3bdc471088e216c44f8496861f111c3bd830f113a21b444f88ad95ba080451e489f932e1854171882c913b21b4049487b845e0e52187c411061d20fe258867a8fb30d4c3d5c8770efb1044049477b861e1dbe43c85d30e97181c2e1471d8c0e0e722e0c5c11ea91a3638f856e8cbb156c10b465b8c1221e4301c5d30b871894326430f861e2882243c609090d16de387882c8b6b21dc24b451f88e20fbe4308496861f05ec1f7820503fa080c51e8add15920c3c28f82e30c12160e43c882c8adf1dbc41c451f83fa28f41028add02f60fbc1018ac90c4a147a2b0c879092d147e30488790c9a024c406882a890f21ec7e8441f94ae080c51043ef888e114c5a583ef041207fc58943ef966a07f45cb438590421f3c1b1838487d311ac1fd8494874b04b4740439d8c4616fc32643859f4a20ea1b8c60913450cfe3e78836859b0e04166433b86c6247a190c43f0bfa02ac18ec10903b10c6e2e386030c990c5e4a889c286071a6c12042e584aa0c9216fc69504810b6e3048ec485b318240f242c18d1e0b8215ec4d912b90a3606b837d0b8509b6025806e848b065c01b88d300ed08fe07981a900823a0a10bc041026e07240ee85f28013017c74640018002149c00442138caa093a108c0f50619043e342802b1132225c77e8e93114e08b449a843f054601f2085c02b1efe2012056c1a300ed01f6352804f126a41341b18461061623dc2db402f8d4a1a14661402980523f8c7be826c801b15a44d74009851a00346b68d89009600b40398ff9130200240178fff1ce900be0068d6d1b12012c146802d00e600bc44c8ecd00f90026017828d001a35b46c4804b005a01cc44c8ecd0012388c3528e7500fb00346b6802d102a202c16f8e6a805f0a340068d6d1b12012c0168073112e3a4c44c8efd0012388c0008211005e0e7c826824b0caa1a9417a82f9021500be017821700fa09147458633048901f603e821702f606a4735828d001a35b46c4804b005a01cc44d874b11323b3480f8e7905b601f4079851f05b202b444e8ef1021e019c732863d042616d40f4857f02f1089e3528f508217390c73a877d0215085e72b828d001a35b46c4804b005a01cc44b8e930012388c6e983a7208a39d410b8e570012388c6e983a7001a35b40c5802f1b1207cc4d4402f9cae00346b68d890012388c017819d047e089c6e983a703d625645874227805e00346b68e57033a08fc03e80f3051a3624025802d00e62274778806702ea15fc2c982271cd508fe0068d6d1cae0674017828d1b12012c0168073113a3bc444b8e9300fa0024711839f07b211d482680f30d4a39d403385b102e239ac2bf8227844e16d2017ce57051a00346b68d89009600b403988971d260024711802f1ba60f641d390451cea085e0f581bf09aa239a017c17b0422395c146800d1ada3624025802d00e6226c3a588991d9a01f40048e2301e606a4735901f1cf20b6c16c851f044e02b410b8213090e07a473e802f073e26cc4018e74815b01f40e882e5026d00be0008217005e121c7218e7d062e02b2108ce57051a00346b68d89009600b4039889b0e9601f4240819d057a1164235846f047e0744108821703d6374c160824580fa03cc033816e847f00346b6819d09020a346c4804b005a01cc44e8f1111323b3403e80091c4608fc1228e79203e39ac0d48dd3074e0fba122c481051a00346b68d89009600b4039889b11fa01f40048e2305b20c0c70280450d3622cc12382b1069e0912181c2d9051a00346b68d89009600b403988991d9a0b6c25284a30bfa01f428f823f033a226c3a58efd1a5634bc5b9822d087e0dd41818211042e186c0f58dd301e606a409b8e6b0082157c6c084f5056a0f22181c2b105b200346b6802d051a3624025807311323b3416d84a309e201f428f82e5015604dc80e8d8085b30b6c146800d1ada3624025802d00e6226477e807d06e60b62172c00d1ada00b41468d89009601cc44c8ecd09463bf403e8045008238146c080ab16e50b060d482271cd50af60068d6d1cae0674146807d057a03cc1608a21095a12a446e42c180fa0af4079813b001a35b472b819d09020a346c4804b005a01cc44e8f1111361d2c44c8ecd035239ac80f8e7905b612941f782c103a2085c113c63d044d0b6e146800d1ada3624025802d00e6225c749807d0012388c32a868f0d0640fc7028e751c860a1445942c18012388c1d083a50abe1574146800d1ada3624025802d00e6227478888991dfa01f407f821b1a5634bc1f88373026e01140208e051b022dcc15a82c1012e107c2c1888285b308b41c88e04857b395c0048e231b12374c1ec81f3074e07ac529423f851a00346b68d89009600b403988991dfa3b3403e823f008a))) (q (q (ReplayFast.packedGroup 6 0x13f4543414d886610b4005832b05ea27fc012814d1bc226143448b7311aa23f419e874f0eca2f9a0a6c433085a002c193832b13fe109c17785f10bca143402282f5004a0534372874f0e8a1bdc5c1475f87823f823a2c74f00e6226444d8ecd11fa0cf415f8c5b0d0e075400684a318d231c427c8ddb101231aa372c2f518de0afc27e8bb504ea348c3af84c504a105360038dd3029a01dc44c889b1d9a1d1447e86e520c631ba372c04d0e9e1b9419e82bf18b61a1c0ea86bf094631a41d684f8829b01340e681cb02f637bc3728171009a1b940a68e050b26065c0d18c9a8dcb1d3c3728df918b938163a786e518ca37e615f84fd1d9137be0268ca11966065c0a68d029ba72e0c4c484bf17cf146c6884b83897e146c63349898e9e1bde15f86f6930b378462f8ccb0e9e1bde19e88fb130a1bda058c1cd039605ec0cb817f197a32941e0816e8017109c21982ef13fe002c0588de11312317c344874f004a2dcc46a88fd1be22e0c62c49898bca17c44ff850d084e10cc177800b016237844c4822b11aa261c37b4b8385fa0cf24c4c1cf039613f45f382fd01d631e2058cde1199602c463785f10bca14346e940b18d1231bc11588d511b2229477f80b0819f07244c440b198de00942f881c90bca072c28684fd17ce2d8c5c184a3094e02c4628803d010232840828b2a816317c42f585e50bde12fc0588d11019e146c781400b93fe109c21982ef0be207242f280450a1a002c6378ca109fa0afc4c4c1d316c5002e2f285f10a1a27fc01f842708660bbc372874f0016262461c8def04ca31826e9c4fd1769262615f8a648017011401f8025046a002c15f81c909fa1a1c37b8be716c62fa44c482fb1dfe128c2538109192630f413a84c51939002e3a786e5007e009461c86871bde318413a8c6b098a1a846e9800b18ce25ec7668b009bdf0bec354804f2132093a4ffcdf51bde109c21982ef039a10b40e789ff1bf237b41934df99bc237a46f881cd039e37b46fb4de19bf237846364e018be217942864df985720afc6644df79bee0bf417c8cde9bef17c42f585e50bde31ec17d8f029be3073c0e580ea93ff109c21982ef0be2179467789ff18c537be213843305de17c42f28def19de318c6fa89ff8a1a32ec16189fe9bdf37d4216842708660bbc6f78df7064a37c42f885e51bf20afc28689ff89fa27fa6fccc6118b2317c17c82bb1bd137de6f8842708660bbc2f885e50a3a142c28e8df9057e37da6fcc51d1bea317c15d8df789f227fa6fac1cd039e37ce10e802293ff07340e789ff004513e627c84fd18cd37c60e681cf0046109c21982ef043a332463682b90be2179428689ff09f614646874def839a073c6f6c21f004537ae77e897b0d8937a60e681cf13fa008a6f0c2bb18bd376e0e781cd0d42087c0118dd3804a00fc0228c3918b6131449f86c70ad226046388ff90d36374c0cb8c6504e209026e9c26d0a363162384c60d08a23d2a120c38d04811bf637e87090cf5367e43484570c2a35b441687b51b111bb637685f29b37265c020861e9b3308341078a1082d7059c0b580228cc7186441081c50bf6198a2dcc5510b7215d26cac3911791363e155832a9b131c1c37d867a9b0711d4317816d1e85308e30b86191845360623a815b03e517b6317815d03e9105e317815d1e850b3e2f685e90b3d0b261678417059135ce51d820114a935a63bb90569a5712fc25e8d68883f183c43587bf1ad9047e08f8d2b083d047e08f8ac89adb115c4154d2f8a9e16942b54d2b823e295c46f8ac9040e2b724aec61512b9187e30a861e998706fc3fc83d8970310ec1998b80997f185422b886910552f3630a845710d220b25e4c69b048d2f1630a8ea097870ff412d8294865b1f8c316884486530cb42158328978318ac0ab85c50b3d1496090852497030a8c1654ae184aa0f62493c6070c4e2164327461f88ae3a02187c607124d047e30f811f061e29ba555c40d12f90c3e206897d15bd03f62ac80fc823f187c52b830f1702047a4e3c46d06b1269620888ad90da125208fc8ad08922a1430a811f10da271a08fc8ad15ba18544d2811f1556265c0538449178223a47438a6f081a26545878a9915c2213458d4bc1887e258454c8a6f132b11b44ca48b390ce112c30388b310552e3e43c839c9673104459c49a9882226a25c0c76f0c3d2d2e225882c8b07181c2258582967321e424a4b3590e6181c3264b33866a0a8c37a80ab05952c9e0cd905507a92c6e38f8b1988d2188441c4b138c4e1932587c47110b61252585c4ef01492c26298856e95b719c48134abb854608a24f6c0f70f431e842ad49e78782019477249b3866a1a324d8c8672129187e43689b3089226c452b830f07d228841028a8515be29bc56e8abb081e182416d839d08c6024c24a80a7138e2b6c1988349085211c430f8a9915c20a8c38f87cf107626f47638961059210fc1128aab0f820e524f2c4050929271e379882c936726cc52b49b78fca21124d9ca2103fa28f24d8ca571362081451049b195ba21dc52b8a2103fa28f44d7c6091fa11766430817689ff13fc2ec86409353112424a499991e2224c0ec497d90e20d5404949758d361a64417496f8f7e20aa4b0c2a3066a0b2a4aec45710592546435864c91db182449347d789ce141220cc43b12a224bc245841b0832) (ReplayFast.packedGroup 6 0x1b22371cff9130222647668683124a33a436486a109fb146467843d1839a072c027804d19a632a435f83ad0b2605e41e88ce919ea13ec3518eba80db073c0e68ceb004613f42538c63043e334c1d685190a3632a46788c7d00aa01b2343c299139d19e60e584dd023d14f60e681cf0cf113f606d8ced000e10cc0e68427039e008c10e821f0cda19dc1748cd30d4a33a463185f10bca141c25e89430e921c62149c2010a79036e0e681cf0526008c21385e509fa036c67544fd8526087c669821d1976109c0e681c9085a179421884fd1056202c3f887bf0f82339c1ea8cf5026e0ea464a837b140d13f62d0821d1976109c2f284310bde200c4088cf30ae6339c1ca856306fa282226dcf670e31129e0e681cf20810a4e01280070d2217c421984270bca136c67584fd0ee61b9c3568687188a00fc01e82e91976325438c868f0aca13c428384a709be2504370888d052600dc673468789fa001c34886e70ee6136c28c806b19d6318c2f285ef19d23d9c27d86870e3232540238575046219962b28bde89fb136c6758c6309fa3114261866519d213ec3438c95033209042504687898600940e58045197613a44a087ed00ee01cc0bd81a3031a013c6738ca913ce334a332c4db19d613f462284c319e200940038c63039217ac2168665008a32ec347868711323b3477e904709462dcc67980ab104633e442387f119ea20c45b086df16f91a1e675819f833e01da332c4db19d613f462284c319e2009463185e50bde325402385750332159403b88991d9a075432a866504ea334c45f83050a3631f2332c1c903a62d7227ec4db19d6001c34885e50bde00f464a85750aca13f43c184df0cca1acc4b2466599e210cc2168cd3064e37c463e8305153913f626d8ceb007a32542b285ef0bca15d401f8c6319d23d9c27d84fd17bd136e3588025002a001c3488c630866109c21885ef0d0e00f40228c4505d232ec10c868f09b633c426a86e519d21e0c40486e10ffa20544918cf319ea339c37187990d4e035c44686648dcb12fc27489410b621fb4654804d00e5136e34885f10bca1dcc37384f90e32136c2834687800e143426a84f88a1b33c464a84270bd610b42f284310bde202440787fd102a33cc2bd8cf9108e33d467383970ad220c41bf8c0c89fb32ec64a842708620a4c673839306f62ab227cc0150d2210c42f7838d8ee61b9c49186e08587109c2f280db9012203c415406d8d52036a005c1cd085a10c40e5817102f206bc1ea40078016318c67789ff084e10cc17785f10bca1a1c27e850d00da0b0c65d803f008a311464a800719d6130c0cc81d5048340f44a04007807e311401280070482128c4a087ed008a325401f8c45039a072c03b817b02fe32a416fc59302e10906219842d0862131425f8ced19d20b7c28c8b230b62146c14482751dda33c467a83dd18fa339c669830507522fe2003c03f188a01142138431000e1314676881509f20e5a003c045192a00fc6228025094624ec4a088a50fda09040388007185509060228c95007e0644622406d8bca17c4286800b18c633bc27e89ff084e10cc177806d007e01146228c950482339c0cb8b2b071a2fa411a8bb489f3130c4048cea871b32540e48b630bca17bc3a2810917da2fc426285750b7a3c74676424189f21a6c64a838d04822fa4144874519da13145f644f9992a17942f78cf30af61b92036c5e50be214340058c6319de13f44ff8025084e10cc1778cbb00da31140238b0109f20e3c4174b01988a32ec27e8687086610b4218822b176a236414f82951dfe1acc25184bf098633a467583ad16463bb41eb8ee689f313f434384f902f606d40d38ceb1952130c026905d094513e627e8687039204cc2ae84a712822234115406d83922d8c01e81d31929002e4ff842708660bbc0058c6d00da313c01f8de109f1261627d8a8689f300f464f81c909f10e260e5811e829b146c643406d8016109c21982ef13fe31b4012806d199201141c48d21098a26142938d270eaa1a844a1814c930b002c213843305de27fc0128c6d00da332402283891a421314643809911323fe47668981124a343c79788fb8a32349a1c4cc9f11f612fc2618d0f1a361ac428c851b075a349c6438cb1012e0bf4025838912e123ee64f88fb11323b340068d291012327c0e485e50bde346c2ba84a10aca13ec68784d117de02ac5bd48fb91f61a264b88d1b0b6232c2036c9850582236477f8ff911a2427c036809909d21a22036c4bf00da343c28c851b1a4e321c4c4c09705fa03524c2c2c111b23fe403b826d097e1a224b8c04d02fe01ba47dc19900ee09b42648689990e053628d8d0e8017109c21982ef13fe002c344814c857f191c24b414d857e053227cc1d31465053601285f10bca30e401f803d0a1a378462f88fb18d6053428c84f91012316c2f285ef18d215d42b28bf0829b316c62f84270bca10c42f78c71073615ec0a648fb914e236477f8b010a32319a344c00b0d1227fc012851918ce1d9427c8687097e25c42514689884e10cc17782bf857e17c42f286888e8b07245b185e50bde04240818bf1165617342ba46f79efa01ca372c56917e105362b4838117d5002e00589ff029a109c21982ef05ea0094372874f131230e401f8de118be1a1c19e8b731dfa23ea372c5f10bca31bc15f86898a1a)) (q (ReplayFast.packedGroup 6 0x4f401940db8066036c09ec4c5097a312206dc033098a036c0188c3918a23104081c7550d421a146f5880481b700cc0188433085a131461c8c510eaa146c61d832b05fa2a8c0e781cd043a008c0e4854314ce28d454d8231015629f2019c149020600c401980db027a060c0e781cd043a008c0228433085a146c7768227112e3fe4749907513020bcc2678f2f1912012c4588cdf0d7e41541d6857f01df32246508cb3116203bc0bf8cdf029e0e7c77342f39e5e3472128c04b009a320c1d68c76844f009c03b809900e605ec641804d036e31da0a4c51901b504f606d8031020600cc0c1813d029233120c1cc69027b14640c140db827a00c40818033000e070c1798c3318d2319c3b5822718be1a1401582511132226c7fc8ecd0eba260436386a301b6164429d8539094a17dc279872715e90bce2f885e5039e07341798507000e1a6410e8103004e00c409e803300460f443738719046213341c888991d9a0fac53c876b0ed2345c00688231a2513363608d0b09c6258a1e8c5f10bca0bcc2838031020604f401986c107a21dac26684e309f630a2266c0310066040c17983d10ed613321e8cd0b1a221d5426642f38062040c01982f307a20522179c031000a1dac179869f19950bce0028033198a040c1c8819f91323b34492413d8206001c0188033033e0bcc36085f1039a07242f285ef039e04f46858149198a0874011850709c6011449284fb0aea326c4a08b79184e041481e4149821605240258d1d0a4e320a09ec007006200cc081819f05e61d241e8813d0d0e332c002869f8d42250a343c19f000e00c4081803305e604f43a484cd804e13344bd89811d9a3fe41f5892500ee25c40bd81b7195513367978b2f1a2104f63a4813d07210fae0e681cf043a008c022892519310e460138077013201cc0bd804d036e0e421e8c8050216052446c804b009a3fe403b817b036e32cc1c8c52718ed0bce3a48c69044e317c01582511ff226041f5425180ee01cc0bd804d04a1089e0e681cf043a1a640118025008a316c113807712e205ec128c1b718b9089e44c8ff91d9a26040068f2f125631c463786a30d4a1b9c6398c610f363e220cfc0070eee1d240188103006607340e7819f18d234743508149198a087401180451256326c4c08ff90363064403b419f800e1ddc0c1c51b099e00c42198427085a10c41958a6f153237dc35f8ee720aa0eb42c883d704e20fe41748ac906662a12081c183033e040c62880310eaa30e45978c488307040c62880310eaa00cc6258c390be217940d88c490a0e060a0d8c1cb099e047a0cfc1cb0a8e047a081c00702061dd461c80310be2179428c8c490a0e1dac0c1c4fb15d1040e61c803118ae040c3b48b2e81b731cc667810b0292012c6998527191900ce0188007006622647fc8ecd13021b2c06d8f508067067c0c18c39188e00cc34f86a30d4a315462183c30b3a3b9c13882f518820ae4402825111b23bfc06d403380661a0c0e681c90d920bcc4bd8c3d1d9a3bf4252901f058215746298c41071e011409b41838d0607340e481830d920bcc4bd89811d9a3bf47fc80ad187230f401982c1094a407c620855d18a601140d0c391026d060e35081a1113225ec0c180ad0d961dac08141a18d4a07340e78ecd1dfa221c06d86cb13023fe40568c39188630f4160821f188201140114183815a314206dc6a50d461a843b5876901b63144081c5191891036e82380db1a62146468940db81b6208c69b40db8d2e1e6c3f78d3519ca01b63738f888063001c63180db19da01b40818ce70062311401384cd034601dc44c8ff91d9a2604341901f044e3d443728cf319a61a7c3508cf50d2e1e6c10f8b3119e100c606d8ced00da040c6318433084e13040c1821d043e0ba465d8cd3052e00c434286a50d0e1b244fb897b01563b34251418380da040c0d0818319cd068606d8ced00da13041c44183834207340e781830046021450a4183839a073c0418022820701b406d8ced18c607340e781cb0306040c260811f07a206c40438c9503a6008c343c1c913dd0f4606d8103039a073c011821d043e1a1a0d5c5651929040e0c1806d0b42036c67685eb0bde1a0c1e88cd30dc633d40d58ca90b3e040c25c905482071a0c08186e4835733d40bd81ab188a13343a280768dc7104c2ce43d187a232a40d581a7188a3254266804f0051060e03680db19da07340e5818302e2072c26082df8952047a0c1c06d19520b7c2d081cd0bca17bc0e78679192a15d42b2818313d6008a33cc1cd039217942f78131100204ba16fcca900da036c67682df19a60f4626086a50d061b24081c97b13023b347fc8103188a063403b42df995233b416f803d1eee040c64a8cf5127a13042b281830b0a3c5a16fcced004a32a42d085eb0bde3114266818d05be33d42cf8585144d0b7e03b88991d9a407c3fa8cf2820700f44438c9480db036c676806d19d6318c08182df098a311216fc1c9007a325425e81d31dba31f416f808114610b7e0e481cb036e32a40be81eb15fd06de0e681cb05bd040e06d8ced00da1a0c0128ceb18c617c40e485e507a200fc01e8679197632546748507124a13ec4a0888d045a3d4c67381b70dc6040c5ad808516f11b8e58f8085167d0f4606d8ced00da00946758c63188a0f4437180728e8b3fe44c086e58d46) (q (ReplayFast.packedGroup 6 0x141c3c080228f333b4429447818e4e1d123b3c433084e1b8c17481490062001c2f885eb0bca318462c85290a0e1d9c76886cd18d51da642a882a8ecf17c42f285071da212f4635474595ae28f40558a848e4f0214372ca3114e202ac53246e3830600ca36ec21d0d9300fc0114149829214e6219842d039e072c0758527064d136e0e681cf13ee008a250c1d316a90cf63a4833d057200140c1c03f1be9052666b8c67006600c421981cd084e10b40e7832519020be44e98023007e0ba400282b914f9035621385e50dc2060c14a40719ece3b42019c03101aa00cc0388c4d1a1a31ac0e781cd0292087c01180250be207242f2850709f609c46638045193a074c51f43a38f6a20aa138c4bf04e101c60a480d5000e10cc213869100e21b9c3b982c104ea0ba426d42c18d221b9c7c484310bde425c3ef81b58f6a1e9a056c21f0d0d01c600381cf039a052410f8023004a035401885f10bd617942f78507015a09fc7ba9097102a16742cf8f1d036a01c46858cab1a2a16140c68401144d01c62f585ef0b3e01c463486dd1a3901c625c842d0bd621241608c731a6632d427d875b009a063429c83a300e10b0625c82c109f631bc62e875b0b0a1d9c57b8781106231d2160cae50b0a32cc3ad86c8836b17ac2f7859f0be217942838c39189230fc6258c5509f6161457240ad81aa02b40da880f0682312c25d8c48836b02b406a85eb0be214a416085e50a0e00c4213842d108e124c2508c4918a2311c62b84bb09f612146258c1f164606d2250c42d0bd6211c29d8341164612fc67d8d171a2a12144188ad48683130c25f8d0a85832e0c61c40ad87121b6401880d50dc60e2426a85f10bca141c0a484270bd610b405684930c9212841608cfb1a06341c67e84fb0eb618ec61742c18582067403b42c18392226c47e82c11a22345c3ac848506810b06160875b0eda34d2160c89b11fa226477e81c90682121427d82c117c209d4668434196ee30740558340894317942f5864918ce31bc6328c6918ea1d6c242863b184902b6371838909aa073c0e68149043e008c01284a118ca31a405688991d9a407c4018c7089431b8c1c484d5039e07340a4821f0046009406a84a119f6342c05688991d9a407c4018d1289430354371838909aa17c42f28507039e07340a4821f004600c4219842709f6128468e875b17c209d41748cc505722fca250c4fb004a00c4372875b1a0602b444c8ecd09d21284665804519411b9636f8be08dc70e242f880d50bca141c0188c391892314436ec75b09f61b2636c8ae88d3f1fac1eb46659936068c64b44cd885a10c459185b107ad06d64188c54829303540188433085a05240da8c430cca13341938c5105f6310c6248c390be210b42f284310a0e12ec27d8c4b164616c462a83dd187e0ecc5fc44cd8cca12e406a81490d623d9c266466581aa06d46248c3902921ac400386910be207342f285ef039e1a7c37387730d9208740118507008a133438c84fb187a13541188c4b0aea1992364c00702921a7c3b986e701aa1a442f88433084e179417485070e311a7e0da8c4301aa31240a48031086610b41938c5105f61d6c6248c390be2179428384fb177a2ffc36e8c008d0f1a4421885ef0dce19ec40587ff0f4d06d601880d502921ac400386910be210cc21385e5036a318402786870a0e00b40398899112e3b3474982b318de1b9c3b984cd0e3213541748c69043a407c33d87b518e11a1e0da80d5097e319a0dac1490d6206d425c80d50be210cc2f5842d0bca073c0e58507099a0c9c07585288b2312fc66b4567809e22e4159453b897e3442266c0070d2210cc0e68427039e1b9c3b987190dc20ba41188df2836b00c406a81490d62001c34885f10866109c2f284310bde141c0da86e70ee61c64174821d0cf61ed43d387f7105506d601381cd039e06d410e8023008a133402780731132225c7668e930566344465084fb001a128469888091a3913360da81cf039a08740118045004e335c66f8c930eb613ec2b3838b80ee25c40cc8ca70b6233620dac027036a335c65c827185823b0c27441b5804e013c0398899112e3bf474982b30582332a0a4c0d5006600c46358c4d1a1a336c0da8d23009e009c27d84bf00e6226444b8ecd1d26128c32a88ab029106d60278027056623947fc84bf00e5035601980310a3213346358d23189a03541388cdb009e0acc4708fe7036909c669181cd039e087c0118045198e0b04468909f036b06d428d8c84836b012c4c440d5806200cc2668c4d0a32146c6358c85012e348c17e804b193a009c0e681cf036a0e2c66d821f0046011c13880d519fe3f9c0cb889b04d90e2e04b804b0d5226aa0dac031006613342198519085a146c1958c851a460bf4533412f839a0724022838b036a04ba266c6b10866109c26682e9000e1e0c348821d039a073c268802304621b82266c519086610b426684f38a360caa241c4830912341a266c519006213cc6f88427085a1334213842d1f3a299a279c0070f0600c41f5c3eb09e62a0c19a8ad289e70ccc19b8a8e87d729f41f58aa2899b37dc359826904fe12421f5c339152d0f466238427085a315c2498759090a2ff21bfc37f17e90e460e681cf0045089e74a824e83072044405882a829f00ac0138c5e8293149c64240db808a3652019c0db0a32) (ReplayFast.packedGroup 6 0x41347f786ab1a4200043ff83d309d2332414284fb1795086e1d383b31a0200043ff89251a41051666e80270096086c04c8899112e3b3416f8e93209a0e7c0a242df8caa252a10dc4cb099234842d88d1a828b07340e5806705be05e2047c3050d52023a068c21b213e3a4c12580d1028a15f2160c4cb0d4a138215fc2f915350ae60e781cb00ae03aa140c1c903962f4c5af81ff16fd06560e481cb032a07240e582c084fb18ec53b427394be07f4522426599d234441598cd6846701a41324195832a28bc1038a44832b08340ff8a5e831307240e58a4b146206241008a7683131dd42f585e50c9d05262f885eb0a51040e17d88f905650216348801b086217bc356838c80e300c40388063187501c60188067187e31140348c4305f210b40668433064a072c0f58a4e80671a4437040318066040c0188087010a07340e481cf0396008c4e689cb03fa2722018c007020610cc213814900620ba411982310e0a0874253853d0cf500c601981cd039e1b740198071020600c421381c9085a072c139827d0572062401e80811922074c5178a11040a080c0ca8a4514760afc662418980620ae4140803300e2062408142818a3601c20c4c1cb023e10cc2168c79067a33142608cc705023bb43cc8188867b07240e5899f012a324465281d303d628ba13ec1cd0392073c0e589d1149a28cc01181fd0102285a139c27300e210cc21684f30a3201c2139c007006601c40818031084e10b46f88c5903120bf417c8c6f18c21ddc1e2849107d506260e681c9039e072c51a8a4f13a607f4011808114310526003803300e2040c0188433084e07240e58149007e00f404082e9031235a41398df104fa31bc62c82fd143228d40fe8a4e84fb07240e5833d0572293413e8a16867b07246658c7919220bf40e98a3484e701c40038427086600cc0a4803f05d206246b4842d09e50626038800704e61ddc3c38431084e00cc0a4803f007a1a5c1cd843305d2040c0408031085a125c28d8eed0312317c62d8c7118de31641c082fd152506260c482b919a2332c63c848905fa2a5a160cd7315a106260e481cb0312293413ec1fd146509ce0038697084e10cc0198149007e0ba403880310bca152c4158873086610b477683ea829307340e781490cda008a0a4c1cd039e008c003803300e200c42198427039217ac216821d043e19dc17487191ad21e0c3c38847064e37c46fb8de9140228144f88a03015631ac6378c75098220c46348faf18e5040e4e7803303920e4401f803d0206317c7b18c90820700cc1c88427086600fc1748a65007a00c408182b918b5040e213843300660e4401f82e9007a040c03880310392072c0a482730106047c2608c690a3606b462c8f5f18b909ce2f285ef012213742ba8c69032a1594590414985721282081c149020631ac0188433084e087400a82e9198e0ae426d4149820631ac01980310866073421381cf004600fc1748725198d040e0388033000e1a443c184df0efd033e436849680e300cc00380710206033c0a48d0d05020b020a4c03300e2087c0e681cf0d92033c633803100e2040c0a486b904d20bd401980070dce17c42f285070866109c0e485ef05d21a7c002880509b62ed446a803d0e4e23f45d9833d093a1c645db86970af505260198071043e033c0188433039a109c0e7827d04e60ba434f8023000a33ec2138431007a32641c9837b14fd033e2f885e5006601c410f8507006210cc0e684270392073c0a480cf050209cc1748766819f033c25e8031019e1dac5978148819f001c03885f10bca00cc10f850702060b0401881490866073421381cf09f6008c01f803d05d2331c64e82b9019d05260388103000e052437182c118d51b8e0188071029200cc10f81cd039e1b2410f84bd0ed607340e78023007a316c371859d18e61a8c49f85690aca31c44068c688dc700f462d8c5f084e10c4632839306f629a20a4c03300e2087c0e5828118d612f41c88085023d040e0198071006207340e481490dc609f413981031002317c6358c6f18ca00e434284bd1e5e25ec7668efd094a08b47a9855d06e6316c01e8136900300c4019807102921b8c1398103084e10cc17485f10bca141c139821f039a07240e78767804602143a288011309040e6338d111a1a040c00246e3829200cc038821f006207340e787670dc6319c6888d0d0eaa099401182f5007e001440286ef11a91b8e0198071043e07340e786c9006200cc03881490ece17c42f2821f0a0e10cc21382e90722009401e898518d612f4371476783061a7c3b384bd0f0331ac15c8cc68ecf087c0e681cf0046009401e86e3057213ec663892913f51b8e0e48c5f18d631bc62d868f0ed61a8449f8f2f0aca25ec6348efd09ae08b40848b58829300cc03882810d660524832469f98ce0ae40024149885a10c415e84d9012210040b1869e80e310cc21681cf039601c40a4832701d505262938071884e10cc37182e9029200c400387670f0237dc0388799114a201446c8eff1249229664282f919b51e6665c82f918f11e063b3842d08660c9421386e305d207243c089fd13e202ac7b38a028f0305240188767085a10cc19284270dc60ba400385f10bca141c3c0879914fa200615c84bd198d1e662f885eb0f311e063b38433084e1b8c17480330be207340e485e5039e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5320cfc03100c631f46768c6319d2132c0cf8098834300c40d08ced03da33a426581ee83db318c018806318fa01a46698049098a085427e41a18062018c03481a1114a07b40f7c4ad14dd07b66fb84cb0a32335c17c8c80834310b40188063086601a41928a6681e3010c07840ad99f210b42f5880b19ea0b4c65486b3086617942f780690466205408d80ad00620cac675859f1dda010476e81ab0b0a18ec3248573186106162688528821f07240e7810e829b061462e410f85c60302078c69905ce090a054c5031f3100fe7b08a10800f001c0878d0f04da00fc6648039000e12e40878d0f099e346c0a6888b029a068464f803f1992043c687800709a234842678d1b0d1e00e410c84b9186e17c40e681c3039217ac2f781cb11323b3477e84a5094608b4453855d0bfa157c1b9843f042e31b415a84f5015602a444183650a36321c51781ef01e207b42ee41ef83de07c41e4414d821e053468741a1821e343c00384d11a42133c68d84b900520536025814c807f001c25c810f1a1e068401f8045189e327c26784d11a3634840cc8241110d0686003810f1a1e06842688d208343001c0878d0f034209b62698c4e83431a0c10e80070972043c68781cd0392073c01684cf0046346c0248067005232c464f818d00ea226476684a5208e15740d08d288307009c04c8097011f034444b40078396047c003800f011e313c262802d0986348468d811b00ce33746588183199220544048d011a52062c113c3a70519060e00380671962003c08d8cdd00c6321c3588049021e343c0c18cef03a6205468041d385f2062c1d3826d1f06092a0c1c6950f1e0a14370408f80ba001e21381c90862023c690818318da001c1138389098a13046278d1b007a00fc81c8c9f199234041c981d306f628da113c10f1a1e146c0878d0f039a073c28c8023190e087c66e8433085a349c197830513a5060e0478d210396060c01d8c4f098a047a0c1c08f1a42043c68785191a4e1a8434181cd0392073c060811b0046146c1588cdd043a321c6648053060a00e411341458866109c0e481cf0186031c02182ea811f023c0c18c4f028a086a0c1c08f030609c466e810f1a1e10cc0e68427085a10c40e7851b0a32321c693832f060a2eec4fc84c30046346c02180411012332464f8d2907360e045dc42718306043c687808f0866109c21685e5086217bc35982691dda046c3c7804300821b846648c9f0d2634a41cd857b07022d020c1c10f1a1e023c0168271193e09ec664868f0306337413f8d01032e00dc46c8ff904da05320c1c08f030609c464f827b199233bc0878d0f009e0a2c14889371d260acc47d42918d1e00b40ea8688851f13c4063428b8d1e00b444c8ecd1dfa07541168d1b07022024694427b839a073c13bc21d0086008a138c1830866073421381cf008209c46f982ea84e307240e780c08307043c687802d04f60a141478cdd19923404027868f0306234446c8e931dfe3e4c6968277069e09c464f80411f3215040ca42778d1e07240e780c10082327c138c1d51646346a0c1c68f0392073c5b980370562327c02080c0811f043c6878c6d000e146c28c8c871a4e025c0c18c4f009609c413d808f19b909c60878d0f0306313c3588f1f000e1e3c0e68427039210c40e781cb0dc219b434986950046011c08f84c31a3620542e285bb072a04ca0c1c0070f1e10cc213842d028a02440c18e0105e2152c59c835e843700ec04641458866109c0e481cf05160a4401882eb0076030208dc1cd039e087c0348022821f14ac2f285f10a0a086c643811b1992043c63681451f320ac401d8c4f097e012c137c68f00723dfc5b9421b823633240878c6d0a5617c42f281cf0396086c67781450562018c075850505ea0c6418980390d1e3e646938cdd00761aa4627804f044f089c5b9421b8236043c636852b0866109c19882eb028b17c40e485e50a0a031a08dc10f18da010c29585e50be214147cc410f814e0514643810f0436046c66e8061000e09bc138421b857212fc627411b821e08740a28c870a5617c42f280a70a1607340e481cf023634840318007050a13ec5ad8023008a086a08dc2b9189e009c027819f00e5043e15c8c4f004e051461b81c31992046c69084cb0d0a09dc66e804f0a4201cc085810e84ef0ae4627811b1a42132c0a28c87014e0184003827104ee34040ce819f00ed09c618982328237332415c8c4f004e051464384bf04e213a4677894102361fb466e804f00e50ae60a28c870a5617c42f280a70a1610cc21381c900ae0ae400383190626349c66e818305e20b7c69082910dc90b7e3548753097a250a0a2c145189e033429585f10bca029c2858433039a109c2f581cf0a52017400384fb067a0b7c18a8023007e0bc219ec145189e13ec25c84d909ae348468d853712490c5629585f10bca029c2858145189e17ac06684fb00ba001c29481cd084e072421885ef039e0b7c011803d007e327c66483151a4222bc3498d29073615ec1c0856918150c5625e874485bf19b450688af097a348210dc1d3193d05160538145043601a4018421b819a14ac2f885eb0a52051401384bf043609bc04c86691991086e18a8232828b12fc04c8f83012e012c66e81451962009c29585f10bca029c285842d0862026444c88971d9a034417c8cef0436) (ReplayFast.packedGroup 6 0x1954347824f19960bd4037c01500531a4421385e50dce1dcc33d810b0e8d000e0138029000613441c44003804e003c0188043005201bc04c802502de04140c1819900ee22647668efd025e000c65e412f801e00c40208043025e17bc2f28575004a00dc2b2800d199a200c21385eb085a1794249864919a2121431d8c208307331467e868f048900de3478036820b17bc2f2800f006201042ba81c904fe425c5398a31020a042450a83f514d105be013800f006200a40378041013217ac2f28c99193605bc64b827f1022328c324827c82df003c0188043008232443478c99004a009c00381a300ee226444d8ecd1dfa1d7421b8b7309e20ac47688ca10eb626e2097cc99000a33ec0448d0a813313541c4406f8052009c00780310086010401281cb192632e4347838b11323b3480a8cd909aa047a019c6b1001e00c402181cd0bd617bc0e5878309a23c7c019829508261ffc1ff881502de167a014c0270d62003c018804300d6001c25c84c30052164466c8783006600be40a82948053130c013800f09723c7435880310086010401280070866109c216843100521e0c28c851b1dda00cc086827f0fd60e4c26683d71906331464d8d1d19fa058c17e837b032e2cb2014c4bf0682326400285b1102a1a3c6558cfb12e2234c01b4027805213140148027000e060c25f8d0d0152130c68c84bf1a1a00b425c8433085a003c0208519193a348c28d8c850656012c017806f0ace225c66d90750d7e415408683ad0afe0e7c8358cae805f05ec0bf81b7195d00a6014809919b6013c0138ced005a001c0e481cf025e003c031802f190a01cc6638899112e0b9c7668e93019240fc2788976825f00a401381cd039e04bc13b8cc6825f009c04c802919b6013c016807311323b340e4826f086e02c6158828e813300a401381cb023601040218c9d198e1a3c122809919fe0134657875f02f606bc03b8d1911323b340ea40998052009c08d8043198e1a3c0208c9d005a01cc122889919fe3b3400690151a4a203468c402f8d1e00b40e481cf00e609bc44c82b11d9a0efc0644029805a00bc0138007016200a4007804900c602a4674809919ad00a6058802f0052146466b804f01de146429380999902166c458402981621a0c017802700d610cc2168327025e334c6748cf1009e05340208043192a0a640148ceb099e146c04c8bba829b02a4003412f8a7237dc097804b00e6225c7fc8e93130224d40a6412f98f60624027867e8163009c08d804300821a0c01781a10162325464c8f2f0a323282058c11b004e01040218683034200bc0e481b11132225c7668efd1d2641d409784a5110e02c428c8005114e0ac406340ef8a3233a2058c0690236010c34180b1008201ac21981c9085a070c1958233021a0a7c1fe83c101de32ec6748ceb045a133c0848b0481df1afc0cf80691e5e0bcc68880ef099e15fc82a41c3819a06247978edc833f012c1288c80831317c42f585e50bde2f9c781402f804e00b40c48041008600bc0cf876b0d061b2c0d0c00f039625ec4c08ecd1dfa3fe4252807300ee01340bd80b1191e1d7c0db8664816302c4083822c833f06243418027008632ec0168041192a0914673852b00d6072c08f819109c601dc44c8ecd001a2034679407d8a7231f2017c02703120104007802d005e01cc03b804f009a05ec6498ca7036e066466c402f804e06240218041002a00b40538ff91302067c03e804f005d01f67fc898111323b340038cd3029a324c3b586e70d6e00344958ce10d461a5c671879b0cf500be34288991dfa08b4453843f1ff2260444b8e93038600bc1608935186a1d4c151826700f9067e65d8cb90d061dac35286c6831300b408d818909e2067c0f681a100e507b60e681cf0092013c011821d1971067e016818909e2046c0358225053207b40cf807283db13c40d0c8991d9a3d620cfc1cd0392073c0e58049009e008c66989ef13e61dac7ac893b0eba0a4a0c4cf99004d04be278812e829f0ac4064410b821617ac21684310bde1e9c4118844825f1a0c251410b82721b9c41e87750e8d009e018806b000e10cc216806900c60c940138f8b0532042c0cf814914ce0624532833514f1042e035803100d2009c14c842d00c610cc19280490a3204bc66d8cb919a6042c630412f806201240978cf11a46332c637810b898a042a097c14f1f1600c402480d111ca3fe4039812f060a2ec40c184c50f01060e2628cec81a31aa4159824f01330c1463e40278062018c0348067009201ac0d0829d004e146404c8cf119a631f46768c63098a085204cc0d10132322464289ad18f5026604c88971ff23a4c4c0814d11620de4691414d99b63cbc66f40d1898a04bc0168c6b195e336c452809709860342097c4c51909009e035803100d2068414e806300ce01240cf814d004e32142658c80804f01ac09e8c6b195e336c4528d0d004e025c26480d181a2346444b812f12e232720a6c06300ce01a4024814d18d632bc6428cdb114a060a0a6c04900d2019c031808f0be217ac0a68528811f32046558c6719ae0264013809705f2023a0a6c01b000e1b9c34c86b70cf6018c033806900921dac0a68c7b18ee3164352802700e6225c7fc8e93130240143638c8d0d021e6c645414d80ce01a404c8899112e3b347498939124a318204cc0770132)) (q (ReplayFast.packedGroup 6 0x1d6c08d80250082010c61e8c4109761594347814b094a0034158893b1d9a314c063875d12f613c47978535189a18ec4018c56804f012c0e681cf00ba37b402e853900ba00c40258007010a009c25c8035039e10cc0e6842d064a01243cc804f93a6008a024c0270972012c02e80490061009e013805d0061009e025802700ba129a024c1cf039203041588f9909e20122013c00700960214013805d011a022c08d8413052d01263478048804f012c7cc8007039e07240608705004e02a402589830be210cc2f5842d00ba12dc29c83250a521d1c3f1884510be21840ca402f805e012c02e84d7094e12dc2e2808a805f000c00381c900e2311401784b9099e13546248c4d0ed61a0c027811b004a01040218c3d18820034629869700d625ec79786c718a21a8c3738f890f363152035cecd1dfa3d640588036809f13546268683188a133c624876b0972310c35286cd125630ec4bc8e930a4e018c62186a5097231140e681cb18a219fc17d8055049a12a461f839f02f100be1c4800300e2001c62281c9005e313409e85030152031c01280430562146428d8c41114e314461d88d50eaa0bf4377402f80e21a44358804f0236009c042802f0dc1013e038800f0082010c5918c55188230f42d88c3f084e10c440a8c47099a0e4c1d5837b154d01366238071084e10c40208043187a0e4c620829f1111012e007803b0061012601c804c806b32ec01c8074801b00341c08034806f00e43478b72804f07240e780c10e22030a001c003004e001c2f884330bd610b408d804b0062018c19280290a52000c08d804b0062018c01b8007004e10b42198325005237dc03380730bd610c40248ca719be130c66c87fd101e205442483dd19c6339466a83ab10622fea024c027006e01cc001811b009600c40338063000e10b42198325005200b434886b109721e0c02786e11bee0124035808f015a0a2406a40ad898632b40e98cfc811f109c216880f102a124c2418a96809f31ec6448c770986159c0c58c83102a31fa025c003023601cc047804f0096164428d8c7a811f01cc001811b004e00dc0358433039a10b40e7808f0a36018c2938591068214ec011832705f6087401789f8811f01cc00380030236009c35884330bd610b4192808f0dce1dcc28c80290e8e0d044078b231089023e2f885eb0a5201cc25c80070006046c01386b1006e1a4403581c9039e1e0c28186e101920ac41738295102a20442618cd91a3a040c68e87591a3d01ce01381cb00e6134408f40738006046c07585390006046c039804f009631ea039c003023600dc0e781cd01d6008c10e808f004e001c0568773043a000c08d8037005a01cc44c88971d9a3a4c06880ef09e210dc2518799042503be001811b004e001c10e842d08660c9435880370d2201ac0e481cf01920ac406a826f0f321b7c4fc40d18392073c65c80d101de09ba075c08f004e001c001811b006e10cc0e4842d039e01240318325005237dc05682e7019213c401680731132225c7668e931316128c13280eb0caa200c1278ce519be195c3b6872281d700b425186550d16093c670402980361ac401440ad81d602b477d826481d707240e78ccb005609bc03982b1113203247668756815b07240e7875b015a0ac406484f101a20acc14388e081a332e401586f7086d02b6081826f1971023e00180370062023c7b38049004e10cc21686b10236019c0318325005a01cc44c80f1015a318462e8c5903a63192056c431085a0f4c0e580ad194e31ec27d809713b629641358abc815b03ac05680d118ed03c6018801b000e1a1c0a440eb98fe034627d82be815b10b421883df074e0f4c27d8abc811f012408d806700c6023a042c1c9039e0b9c060407d84ea03c203bc1cf03960c8c03080ea80eb001c0e481cf0186030427882b105ce32ec347804d89463b0c5b94037806e01dc2618cea806f00dc0318c7d0006046c6698027000e013467584d5010a33c401684f6809b00dc0338ca9031a10b4001811b0866018c192801b19a6013c01386b1000e1a442f5802d00ea226444b8ecd1d26407c0688cf319e21b9c3b987470cf61e6c4018844806f000c08d8cd3009e009c0e681c9039e00c4011802d043a32ec3478037029a0134675807d015a32a40c6807511323b3477e843716e603be278814e815b33ac674821d00d6109c2f5842d0bca02b414a84910c9618f414040ad99d633a42f585e50bde02b40d385750356192c31e8a0e815b33ac0e685e5039605c433c85b9192a06ac0cc89ea80fb009c01b8388809b334c2168431164616c426a8cf507ba32a41d98a0a806f130c1618cea8007009c00780310082000c01b84bf098603bc2868cea806f003c0188041000632540218cbb004a009c003807d015a339c044803719d601342d88ca880fb000c0078025004e001c669812f19e213dc03e412f8d6210cc216806f0a4e0c92056c27f102216740564037806e065c7fd88d8821708341038afe8133080458140778586009a001c00f0062009c03580070be217ac3588003049200cc03b84d509f214e42944077809e1ac40218041004a001c1a08077192201cc1378899112e0ac47668e93086e0acc2788ed1194101de1a0804f0086009400380731132225c7668e93056601dc0ea84a3198a3474278826f05623b4203bc043000e) (ReplayFast.packedGroup 6 0x1f3c7d080d489931ea440c44c78b9e2062260c46d068a124a25cc02908690bb617782eb00860bb2253c4510e15129622884051159128e3d986590f5d12862368194891310ec16341ef8e7607ba18cc3f506320312241c4a90a9504c60078130886f114410d882e88630e5c022839487eb005c00780c487bb11443e5860d105d0ca684b832e84b3096419441698e7a1d0c33d416582d2059401143bb88a21f043b4438d871a04ba051c0a307750e2e30a895d07161b9c06543d38f82215409743d18c22126c380838a879f15642f9429d889e04a414e42c38c660b0a1e4c52909da20fa1e2c61d0f9e03542d2854f028616221dac7c70c1e0ed21e1c477136d0f061c9869b072d0b4e31982d2862711d418941d586ce07521dfc7c1025d0ed609683a484370e5434c821a875f2d0c21a43ad84ca0b2a056c46711e602b214cc123053109be2308e870faa09bc48f438f88e20e3a1d5c86106010e962dd8e888743175436c881e8617119c38f830a872318cc74c438f90ca0a4a1c6c38f0c3d05660ac8958871701f406586b502710e263e080ec870f11bc24a42e785ce0e521c0c5e906ff02cc052437984ea25621b5c6cf103908962ab87dd0f7208921b4c6ff20c1017e7a1805f1d150d9622681290172077a1a0ce8701a907de0e581f703e50cfe13a81f280ef0e8403b42ff8076022a15fc9bd01a907e6318806f009e211a03bc46107520bfc0fc406182b6018403b42698c663d0c15f8e8a80c30f5c35e826900c207ca11dc44d047604a41c9433d86ce1f941ea43278dbe0a6a02cc05902e90c8e23584948633004c0ba405b80b6419218ac34f01250c4e0b488e686031f9403e42fd8de61dc217dc0b905d10be62d28ea484ff1cd413f42f585ea05d2121c63508fa090a17ac36901e60e4a179c7c1197d0b962ed883685c7114416fc86905210b4e2148369058709d474542c18e1e21a403a426f84de20d2145c5d505150afe0a9827485731bcc16542378f8a08dc1cc403381961ca401942b3896a008a14fc2ad20910a7611a8392853308d41cc42938e6a09c2148c70d09350a3e02b805f037506be0d78f4285171b7c40f428984460862143c15d01910a061548434847b113411e87c5072902b6056830880f3056403c427f90ba3c9a13ec153118509d60728fc284e318c4423426f883a0c041da426d81ce3d3a120c0e3048109ae11d81230731099e70b8dc1074e3932132c8ef119109460328268849f18d474c424d823204a4011424982b60322122c60b0a09090e45a8061136901fe12b807f0535090606e80228467175440f422586d61e9a10dc395072e0114121421986d2008a10aceb1198210d2109c1e51d0201047d9407190ba01c20fdc01d02e907c631a847d109107be3a0867a820b183c08241ed90ba05da0eac47508690536227814c83a719ec0db81c384c60f520dbc7df0fd219ea0d8c72b0e6219ea0d5c62b0a51068e39687330cf5068623389b2810b213c042419f88ce23fa047c617011d06662ac8bc0832b112c4d2418d80f62f0a0c4c455113d060e226887a82df03e44f441038c42040a06ac46501a9034631280d080eb114403a406f8c6201ba013c05d004d05b603381b6829f112c587414d8c1e0e920a5c46f123905260e488a2827b11240f140c98c660322017c699005d00a61c38028825f18546b6406980d24152093c1c908ae20bc38987010be6155c33d411b88de105a087c1e51b360312082ce8103ca0274770410388d220da078c45101df049c3e5839681d709547df40d58c3a0cfa068c4e70a8214a2064c47901d207ea061c7e507ad02c60b68992815b3a1c41c88350bb60ebc48f40a990e23b52047c5a31d49022623982e4810b117c38f83370add01f631a847d108901de0ad847507a501d63e0882880e7112c23789a480e31cd4065406f8e7e1f84420406b8fc62102029c7170935013e39c867a809b150c60140498db61e4a01ac7e1079d00ce23e86350196211439783ce805f010c1738246805303d43cf402789a6086a006c1fd040a2912005c0670b26002a003c003000e01040874003800e17c421981cd0bd610b40e78003005e009c6228c4b001a30ec0198c49006a12ec0248c43064a0be4026804f1402008c0148528809f000c0138035000e00340248c451876310c17c8033009a12b42168433064a07340e7804e809b17c42f5812f0a5101260178003004e312c0198c49006a01c400384bb023601f40208c41187a02240828c46806b00bc0018027189600cc6248c4d098e31140068c3b006a046c3668c42806b312c6248c4d098e31143b580710bca17bc007804109c630f42ba86cd009a15946218c2d127e1a8c3508c5518a21cdc1e18fac80670034219842d1dd600d4006802f0006009c0388007006601243c186b300fa014c03780a880a71acc134827f00e230ec6228c5105fa0f446238c4b084e179421885ef023601044018c3d0aea0e4c629856506fd01260198003004e00bc6258c4500e2313428c8c510eaa1a8408d8041187a13044c740338006009c003802f189600d40068c3b1886014c6218c450a3231440248c4d09a200ca024c683098219fa019c1cd039e1a4435887830066008c10e80d4806b009c0018071000e003c054400d80c614e428d8077004e000c628802f1896311403881c91892))) (q (q (ReplayFast.packedGroup 6 0x1ac634887f10fee1ac2388cd5b1aa6355c3a685191ab11c2e3a685191a991c166fd8dff0e9a37f2380c7631cbd1bde1c38093088e0d62377cadf0a5a2ba2364c6c91cf51b962998ad68dc70014733837d1c9904c600c81308dbb062c0cd8dc68d9b39ec72c8e0706fa00e406b88d703363c446ea86cb831e0fc2364c5631cd91b16222868709291afe7c684a28653109421086d70daa146c194832f0fd601a2358c44b10511a26435812e8cff21cc41544e986c613a22b0c44b0ac115162a28f548beb21b45a545d78f821a22003c5d70bf619fc2fb8a41000e1afc51d86c5149221443df80ed1466148c52386b10bea17ec2fb8a410d7e28ec1ee8a3707c20f9c51c8a11072218ea2fac5fb0cfe17dc5208523148e17ec35f8a3b0cfe17dc52087bf01da28cc21d86c51492117c42885d70672122c4968e87033e17d2363c33909151b162fd89cb0cfe122642a84888d7f17ec2fb86bd8af62902359c44b10e20a42358c6f3034217d651a85cb9f3e18ea2bec3e1091515ee436857c8ae711ec42145238e1a135e43484c8800f14ac2fd867f000e135c35884ab147a14cc523870d10d21e4226bc5fb0a5617dc520867f0bea148c51e853309ae291a291c9cb0fae1c4c380867b0f76154c2e58572800f19fc2fd84e70a5617dc52089cb0bea1adc2918f470fae1bcc38987010cf61eec2a9857b000e17ca057c701015d1aae38987c9105d17be41082a31f4a067a19ec3f706790a2e209828a880f11542f7415587fa055214cc407053109f62248386822f045c13e429f8e7a0a7a219c43300061bcc21382ee8d5300ac00241278c2a049a1c2c46507091a960338b268513113c126828907351a8e2328bf68b5f1a8c2d785ad17ad1a8e59085ab16391a8672e84bf1ac91a7e30c861b0c2e2eb234dc6190c36298a347c47f0869030600b800f01811a2e78586c486d30da45eb85a317b10da62d585a717c50aa633d82a906d11a26228882e8d0f10a421083948d0b007400980c48d0718544174681888a3e3a006c637001919fe2fd85f9147d07560e581d48cf317e42fb8ae28cef1854109466d88d611b4086400d801a284c334c20b145d003600682011421199653182051459195e564820d1479042e536820d14610266085809902162c441058b488217083c0854099840a026232ac1450061194e091811504e9192e6cc8a3b0416287a324c4b70ce2156a31dcd73041a081c51744df89be29b210cceb1043210d22feca6d040e292a2d9ce0d074e369a286c50d040a083c52a450d9426081c50f43e587ca29aa26fc4df14cd07ee00b81fa89bf0ccc53241378032003c09b43d188fa0f4226ac96111d6067a267c60d0c621264413882d0f76108439f88468993183426a437588ba18841ba448980de18c4264870109310dd64278821067210e4151819f137a2714763855f112a12241ba848a8993136426f842110890eb634b87188647173c76f81c085f729dc19186311e761cfc39c817715f22a845598471108a0bec4ef8a450a1a110454682a3066a112c09c86110c1a2b9c57680ab0dea0eb41904483881e053a191c40f0126103c57d84cf14be18840e3834f151a0d2455082a308ce2be438f8ab3087e2084198844b06462b0c1b1841d1f4616cc48f8af3138a23d4481883b06121f341d484d115da1324097861f0f52120a264ca45001a042451483830b8a1322191c44b0645133e20784ce8be30d8c2af45378d221a5c40b44098da220721e5c3cb08690bee22484710a6d08de2048236846308c417d438b88fa072422b8eb10715177605c811d03bd0f2e1e585dc8bdf1c542f5c7bd10510f460e58eb107a1177607c85dc846b101c11a8081052917763d1830c8473020411c829a883310641ba8228863b110418e45db882606fa172c61f02260b946c0440d9f3e0d6a18ec5ff06390c5620683148b7318342b945a5887e16761b182288ad303346c044cd8c2604742b4415582aa13322cdc93301a91076151841c8b23062429e4585938e1252249c46b092513de225846b09ed15f622584d08aeb10e41c1456981760782075c36d01d50b966cd824084df3a1c41082e504dd159e4cb8d9b021e3ecc6c745658fba1f9c37f415984ea05640114107820e34ba2afc2a3087e16ca29ec449162d14ee1aa8fa881d70ffc075448381fe0e0a0d5c4830355097e368807b04be0a6a29cc011003a04d21fcc61f1b3604d21d7c95d025e115c0e4846f070e265c30f849707f200a41a4834f075d14de2078494829318cc0e48eb10c2605242738eab0585014e22a8052874711541d1453588aa10d2290c85509a114362238652876f0f8c1db433b88c20cea285c36f07a9134e269808a8a0b240414a44fd869e103c44e44fb8f7e03b214bc21d043e0a5a27cc5c50fd6207227bc86d09270fec24944d18c1a25ba19fc46f117502de0e586330c22139c2f987170aaa02dc76040bd90ee134205bc0bd016e059419f44f588de3ada279c34f08de111c7ce44e98286132a270c70d104d137e01a84db8c22136a263c7bf098d137638d832e89b71c4c3de882689b3184424d882b0e021c4c6a344d78e1a1f5a18fc7bf063d13563df88268603215418044d1881e124a267c44b070d13361b680ea863f173c40f40a3863e028a20ec4610e3e18741c242c5883a0dd416244cb88ca) (ReplayFast.packedGroup 6 0x3a7c564408b811600f40f3472781ee3aac2108e80885f366c0b5427b885e10941c9417d9b1634ec0be8d4080db1a64036403184f600c2392c0131fbd1c8e29983f1033d1c5e3138840835f06bc1c347118c6a1be2385c86d0b211c1630c819e80af11bc02b470186a61df237cc85b1e751bbe43680748dcb0d2424846dd82de10d236bc8770db220722c2c585012517be23385ee8dab1bd40d046cd85e60fe219fc447067d15c609785710c3d0e9e1a283a68d9721b41f4449188921242358c4710d611b2623881948d7f1bbc29886e48d6321844d446af8e1a2572354c7c110da04ba350c12f0f1220ba34ac70f179919fe3868bcc8cbf185422b895d0522197a33ec4550e1e20a22dbc4550b6d197e387810e8b0321c4284c70f1695132623784a48987202c2bc44bb88fa105a1cbc7c108a20e5a061c36708ee030a251c25515c21ff414d448588de279219ec4770679016e30c805a87e33cd432043ed8a3a1942080c46f02010e9e2368f70873f18a41afc6090c990d762ef8e80865318c401b43118c22152a178c61110550b8631285f28577111424b42738076138a125c6670cde1c62116c6290c9908ae2e78578812f181c04b4227801a09cc51441a58a1a28a4568820314bd063e3258a2915a2082452240d78c76297c56881ff1489025e225867e80b721444a34057888e0d4c24b405588a2181c4a7403788e23d12016c62908de3d0a015c4e71e1d009e2fe8a76804b015c04540058da61b5c358800506be1fdc20340058d221a543ff87f10fee009c48c8efd000a009472c8e0701ae39ea012c6d70d621c5c01587f70fe21ffc36a86950d221324012802712323bf415e87eb0fc6063c00286af00b6066c25d8097044e1d640168e4b0a323952016c3a71bba035c71040058d5e1b5c01587f70fe21ffc33e86d50d2a1a4435887170992009401389191dfa0af43f5805b0fc6066c002876105e1001625d8004804f009401584c90e2e1ac436b86910d2a1b5433e87ff0fe21abc3fb819b057a1fac3f1805b097600b44d0888d004d00b635786d700560af43f5805b0fc61b540cd802509921c5c35886910d2a19f43ff87f10fee12ec02a88d1004f025c0168005031e1d343b18329074e0692002c027000a379c28c874f1c11009e01c8037045608b415d8d75004e1b8a016c4c9004a12ec35786d700560af43f5805b0daa066c38b86910d2a19f43ff87f10fee089c0168e070d9a0ce401b402d83361d6401680270a3235fc1708e02812f092c04b8db31ba2035c6ce424b9bb236d406b8da0812f1d8c125832880ab132401284bb0d5e1b5c01582bd0fd6016c3f186d503361c5c35886910d2a1ffc3f887f71d26025c02a82f18e9a1d8c194818f034a0e9c125cdab0d7e365a0d2ce110a32382a0c7cbc7109e2f3a02ac6af0dae00ac15e87eb00b61b540cd80250e2e1ac434886950ffe1fc43fb80551c2636b41948de71c8a063c1d3837d07d901560cd874f034a01546eb85191b81069670b85191c4d01560cd8055034a0e9c13385191cb506965e383370495025e84f8e930992009425d86af0dae00ac15e87eb00b61b540cd87170d221a5433e87ff0fe21ff43fb8227012e396470386c91c4a39ec6ea837d0f62197c0d24227865237947208da91c1e00e40c78226812f1abc36b802b057a1fac02d86d50336009438b86910d2a1ffc3f88759005a009c28c851b1c3e373c6bf8d8700aa025c7ca402d800a392c7318dbb06fa1214365402580561c5c36b86910d2a1b543ff87f10ffa1fdc012802d11ae3c4417883111cda1db471b43118ec21d9471f42f1873e0bc428c83111c7e1d3c73843118e9a1d8c71c42f18e0238ca012c6af0dae00ac15e87eb00b61b540cd84c90e2e1ac434886d30d2a1ffc3f887fd01220d741af831102f60bc4012803b0a12128c1f88e46894714bc53843f1800a39746db82271c290e7e6fd8e6d1c9e39a471b837d090a0fc40bd8090805b00b46fd8e4f1cd2035e01c80d6805b00b46f187631bfd00b601c803705760ca406b8e3a80571fdc3fe87ff0daa1a4438b84c909861c2c36b86950cfa1fc4015802d0d420e7c25f87611acd0e7e6ae80050d520df406b88d111ae066c749899d1b6e1eb40c5865f051a06941cf90971c2900ae6fd8d631cd200ac0cd8dc303160a341cf83a7212e3862016c7f70ffa1ffc34887170992130c38586b10dae1a5433e87f1005a35946a48d6706fa00e43b1822d09463542016c7f70ffa1ffc36a86910e2e130c38586d70d2a1fc401644a391aa235c4c3899d09461eb424e86610b021be2016c02d0336146438287110e9a1b74739828d073e1c8a388cdc51cde062c146839f074e425c70d470b9c9e394c3a687611ca2146472344c389921c5c34886950cfa1ffc3f887f70e4a130c25d87270e161afc388470b800a1c2c6a747279ae2357c3a685191add1afe01c856306fa1afc06b458185621602392c4c31aae35ac6a5856306fa00e42518f8d04590ca67188e2d06521d3428c8e2e865338c471687611c510bc615286d70d221a54013851906520bc2264c6b10dae1b545e887170dae1a4436a87f10ffa1fdc264840709b6209c5eb8bb317aa181c37a8bdb10a61b2238bc6d70d221b4c36a87f70e2d1c8e0cd90971b8e0e9c70e47178992136c5ee8be5093a2f82389c851181d)) (q (ReplayFast.packedGroup 6 0x175436b47839b361d823c0c46f04d11dfe23c824103e51dde30f89971b3602d43b0402b8eee00aa284c53d08de11240e4895d075e1644284825306b210d407a82408eef155413a41398c6a04e23b8c63102711db6406881310551dae81a89970c3e002448347698c8618244d181c91e7a144c2b6475f8c123f3a393c47d04d11a2630388cc8a2b218c4d7423f8c1218a42e385d30d12265c30f8d9b10d6015411f81350ebe257c28a87268ecf265c34286cc8ecb1ea4344404f809e0e942f9855b01ee187a3b1c1e9023d1d8608981588a3b241c42c851d124d1d7e31486090c9d0f06435864e85db0d9c1fb83c1036e026a14ec36707e60a74189802284ef0a94211836d05d609dc2944049854a0d1c0d1804905d91d76387885712b90056258860f039212cc02884ed09de00522b3c4570c2a159a3adc0631e3902261a180888d8f10ec363472783921c9c2f942e988920ba233bc4570ced1d66379884b12b904e6238844b0c2204e20f2c45303c91c5e2148eb48dd3217c38b422d8ba608b217ec2fd09f10e9634b86e9052d005600a83a48ea700543a940dd802a0372316c0150c5904e600a8138865b005419644e9802a13a2004c0150011091600a82448e5b005439646b5802a1ad21d6c0150759013e00a804e80db005403641d3802a074a2cfc0150b3d10be00a842e8513005414442a9802a0aa2329c0150ca50c8e00a8322849b00541264489802a1222267c015099d059600a816482b300540ac4079802a01e22b2c0150ac90de600a8378816f005405b44d9802a1362172c01505c905a600a816883df00540f743c9802a0f220d8c015036107e600a81f884d3005413442c3802a0b0a136c01504d909d600a8274848300541204033802a00ca082c015020900d600a80348dff005437f4127802a049a0d1c015034506de00a81b682d700540b5474d802a3b7a39fc0151b3d1bf600a8d888cf7005437e44e1802a1eea14bc0150cf5008e00a802283ff2b2c51f81ff14b107860ef81e10842177c7a140218c22138200fc4671d1d00564e78015052e007c01085530e7e104c3664015803e1d3400a89d88eaf1e343c2895c86170a8c18547439a5639842628d608a8b17442a2401f939e0a5c1aa89d9052e007c3a1886913be083432f89ca8eab11e429a43a58f76183c77083a48ea721b422584d88e0b184441740eb90d627d206ec0e301ba008c0b280ea879b0f341e384348df31a141fc435d86ba3d0a341c6750e3101660d680588ce71f7c1b783d68bff17fc084856a8aa71efc65f4529868e3aba27cc4570d0513a60b280c88983102c1cb448588da154a20ec44509090f8e1f184e8882b2134382417f90ae05fa16cc62f0a51088611082d8860b111c26040c387ee030a03bc30500ed09be230826e86eb071c1ba4319887e107205bc475016d07ee0fd8318879318ac1e443858c3a0e12154c1b105510b1620a82c4856719cc15940ef881603ba05ec35501790b4e20084f88447088c169403390ba00ca196c44b08e204e642d81390df10cae238886106590a5e14b89d906561d364e5820d0ea50a5e14b89cd0656272c3a1820113bd0cae4f0874d06561d4e3a189de86570a5c4e687550eae088423689d308e2278c4268705137a1c7c14b89cd0c4220840e3832b13ae116430a8bc513aa0d8c2af89d1017e277429887528eaf0a5c4e68331122e1d5610289c88e9b1d543a1874c8eab1d0c4f089d9044211f44f1884f08ea275c23c89d30c3e03fc4cb80a708ae18544ef8705137a24143aa86f3105e1ea43e0857513a91d564278705137a3b1c30c8b81010a274429880bf13b915d61f083630ae9142643886b308961854284810e8ea714142b746a188ae185435045c18b82146c2f6474f865e0d6a3a6c9cd13be081c4ec458b8b16156a1f6c5d307d902b641082a30e3e02b215ac2b5123d1d2e30a81e0802b245c4e7840f00291d161b185ee8d57232c19045058de617d21dbc84f09950a5e0e5846f076d087e30286aa843b064c69c401b88f20d6a00ac21f002a006c10e8505052d065e3e781968e871d2c2e8801b0ce616fc25b473f8db60a5a2b0c86b0e39088611182210392115c21a432b83920caa1dbc44b1d610c9e0438326865711ac2248eb0832f0d8c1db417f8df605fc42385df0bd220b421286f082ff1084215882d0bc61bc2036c473054a0cac0e48453086a0db41b7806d016602e4011414b8296350c6d781971b19052e0a58d3d031636420a5c18102fe354a016c46f0c52017c016814b0396112c2c188730ac2125412986dc855b0ab405746e586663da2311c62312a104e609c88448d5718942a0864e8c5b18cc2cfce8b00be04122a9c40f0dc914a62ac81670b3d016602c80130129091630886ab039618cc015855309ce14a4396824485d311bc0a4404f8fc61ed4027862c80db0a941928eaf00da0ba2070c2a501660384585451d8a3a032a39ec40b03791ce6313886708e22112316c62d10810eb630a895d025e1ad41d647378c122c4a027c73f009d179641585df0bca211475880348013027402080088e633a2c21081e483a719bc1fb83670ce2199c0e942d98c0e18a422b8e8105b2366c48e8f43013a002235ac4550746101c41687030cf504e635a882d0dce04e2396c6e70d6e19ea067c44b019d01ae316806a8e57) (ReplayFast.packedGroup 6 0x14cc79a8f4089d3105c214815d022e0de2271c15d0b8a104c0df80810db60d442f680df02b2066428d85650a4e1e52249c10b02361246518820b1429097e208861f02261854762875304be02ea20cc029042213e43358682881b0064007813484f7185413d43fd9b3618544d1886d0af61aa428483f901e6266a1f9c6330d860b0a1f7c86b043d0f5e22a84d082ff21a40bf404990d21154387867d080e1ed402442938d4204bc27c87750acd05fe3d18790806b1cd41498ed900de05fc21087db006a1bf42f543a3880e00d21cfc0ff0ae90e0601a857286bb154c3b3432f86621e4a05cc0b900450bf6360880305f90c4e30f811d0a0a265a147c6310f7109ee147847b08ae07241e9885504f604bc4ae87b50f7a092c0f782151e4e00a418686850e9509ee22b8855025e136c26c87b504f5013e22b8521009d0a3e42a84070d6a0e8c13dc1ef0fc215ca11dc8550f3508be22a847903920a9479080e101d2032427483cd01720cbc3a58169008a0a3c3de87150d39075638a8703052d04661f9822f06ce075413d831304760a9c08c802282a718d423e87b880f311e41528453067e054c3bf824100f20e04745415382a6044c1ae438388de21dc4d4437f888e0d3c27a433f88a61772176c41107610b4638f801e847309a429f808309c500de22681cb06ce056c23a8d810502194c1764005882211bc12788610c6a00dc12186f703f209a40028238847f1b6c40b41719fb205c2114c447092503d6229862c80b713bc1bf401b88e221844f240098452006c57b9035120e0024521851d15e6016c1068ace80b708a402d8073144d016e00d8af70452082c1078a430f622b3a00dc22900b608b4114805b005a2b3c00d833f144e0824521886b0311006e114805b045a08a40168acf067e289c1048a43047e006c110405b95e6016c07a853d159d03d620c805b15e608a40e5833f144e082c1078a43159e187c4cb8d9b08de0b4407a82c280b72bcc114833f07de1064567820d14862f14558805b07c22b046c082e50cee19fc1ad405b88322b3c1068a430c3e03fc5e28ab1151610ec22f839f04520cfc198848b125a24bc743890500b61f341c187a90d4210321c1c43b045215d41c18ac106c229d40ad847507fa0f5a20cc07304510fbe1148af3144e083c567820b0f5e290a1cfc33f109a214457a8acf06aa29d2114ca5d073e2b3c1038af30c0e170c114439f94ba0cfc1f7839f15e608044868a4287df2a2c225822914ba071c19f833110da10440ca83e9029e11642368ac115ee2a7c1cf882105462bcc1008a43178a265c4ae8ab1014e1bcc2d2439f8ede08a652e81c7067e289c10181fd040a2b3c5218af305b6112405383ef15ee2084234887303122a2c2c186f310e60cfc198805507d22ac45608363087e08a453a82a3073d0fbe1b886090392189c79e873910ce26c439b85130ed227b42f9439f86922a7a116c60710d608b219fc39f11be0cfa1cfc3ef159e10645588439067e289c101820907ce297452182210c3e116423a847901fe2b0454f839f047e2bd419b848b125e24143b28574847f18a411f8688873f0fbc567820314ba0cfc1048a4310960e7a20cc055067d0fbe19f83ef10e6024c04b880d119d0fbe19f8a43005a29740fe88b7144d0cfe579833f07de2b3c103820d14ba1dac52140098c3e00244cb43ef867e11c420c8a4308920fba20cc33f15e6082c51388610ef90cfe579833f153e1244567820708311bfe37f827689230cfc54f8af308da1eec2488411144e081420c47bb9486080420ccf9f14b90cfe579833f159e083c513820d1486081c52e8af710a2119c30c88210c3e265c5e280ff156210e429e8a8b05460ccc20c8997014e2bdc57a84d50dea1ddc57244198872029c5e68869197e1bcc0178cf71bce1ea420c453d841e289c1068a430c3e366c4cb820714ba14160598760867f2bcc57b833f14861414545886d0efa16443dd450595e62bdc19f8a43132e029c30a853d15ea213430c86a9156210fc28284d48a7b2bcc19f853d1485160630a85808a7b21dc3be853d0f77289c1028a5c867f18640e2820b0402289c52e846f1d0a2ac422087bb15ea21343e2833f15151f1638f82a3066a17bc00f8363019a360456047bb90ee082c3be8a2683f318c40fc47b990aa101c0fc47b38026156a0fcc8450fb607e21e3c86b073f08fc1cf41af90f2087a016c62908de112c439802d035e2cd2032c3c701f201923d8c85b07151ebe237863305d219dc74547ad8c3e044c4cb8d9b0efe02d403c406580ca05d23d1c6d91e391e6e03786b48f331f343d4881a8f1f21e41f4449386a621dc24943ed88fa247442f83ed019506d61b781b487770eec03a84510f8217842ef87070df6179401a84290f4e210439786fc8e5321b417d46b7884a4122349c72902fd1a4638a882e83b702040aa807b004504ae0ed812b0f1e018c08243ad9d5215d2035c85500d6257435b845710aa01ac26c873f0dce0eb205dc0b50176008a147c6930d2213e2027c6310c2a072442a812f12ba01bc3da87bd009d06ee04e81bb051e00ec011478f8c5e154430781c903ea1cc4792816a86d721a439f85c50fce0daa3c6c62f020211bc4cb861f00123d0a196c61506591e261b282748f0f15640b3811913211e163e6885500f90cb6318832c8daf)))) (q (q (q (ReplayFast.packedGroup 6 0xb142af40a981660d7405440b3826a01b400482050b52308c0548695016502260b080dd011102ce2fc8a5515a614c432089691d0e035420a8ab9045e2a5a018c347054a11d422981c90a520bac0598031086a0c94071827681eb11d407a423d88ea05fa054c64b00db01b411e80a90cca11bc1d3423d81521c2c332417f9b360fcc30f40a984162922036c0a9026a002410285a900da1ebc102835d0c32298452685310dea06842f18a4e80db04d400485811b36187c036846f07e501b622486190bf22984298864112d23a1c06a841514a6293c23582a500da1424136416f8f9e1622054c135001a072c23783b1047a112c10583fb0a5614c4523863310e202a402f8f431d1612540b7843504a6028c0bf43fb8416112c2d486190bf219044b48e8701aa1b2c51c435388961b2a11ec353047a14c41058a46847b0d4c1d885a90c3217e432089691d0e03541058a471472105411e85c286a70d4c223800d08de16d21d8c135001108f61fd83b082cb0fdc3e0823d086206dc0b2809a8d23366c7dc861e8d132e140838b9a8d0f1c1c37d81b68d0721b42534653841628fa318c60d15a518b63168853109a2cf2316cb4510a22cea2f2c43b087229fa09ac1351f3e1792313c3cf07f1183e531885114a90f26531884d14c10d2e22b8615132e366c30f84d1079109661a5873304b11836428885315f917c64288a3a8bd72a0c4288a908bcb020409a850d001a178e23683a78af612941d3432b840a0cac4288853175d0cae5cf884d17410516105820516a504d60a2832b026916b62d68b1504022c1a2d6c20b040a2d3227fc6f505b314c424888f112c104d609a814503ca288c105878d147d04d609a814505b228643c685c2892317e443f887d09fd04d624881350289124624881450b5a28b40a284910b5a178c4268a2a8bc718640408a170bba28aa2d6c20b040a16b408080cd0102291c5198a490e3e213415183350c32007a2eec5310da916b62fc8b5116a614c420a884d0c32270c43f86410b5a15ec5a745c3841628d2248c14510ee02041ae853b092116ee1058a308b7318641f888328b5f119c41085f084a31ae412845a58852086a2cbc7b5052d04d643681348aef14c451540a59f2e029208cc45302310ff603983fc8ae725544ab422595b608921d1c855074509ee0f6827a8acf104c769430b866a0c2a0cbc465032d01261608048806b215c01a43bb90aa0eea0dac7df0369006e222801a81130a9404441d388e6074a2b2c8550bc901de410807689470ffc25141978286065a2acc5530d9914fe35387208a7b1154387882e8a4f149c102864b0ed62e642988b9e8a4f2cdc2988b3a8a0b0a8c1da443388761b9209ac62b002a185430f8d9b12ba04bc25381350f6a0f3c25883a4828b02043258145002a18544cb861f1b360f26253868502690ed622181c506c61aaa18acc1d109a307a123cae915d61c7c54d42379d1610ac18a87308087091c02280430e950516254850d0102149c0a28958844b3eec396414590d2072c2cb81450b2a185432541458b26165c25884b3039610cc0a286370a961afc42a864b044a18ac04083b50c2a14142f983c909de093411b85af09be38ca293c6770c9510ce040864b002a0e9e37c8996828b0204434835a80630a94018400380060514219436f88ca119c54a43458dce1ab43b98746806309841b78031086901b61a283a704c201b20a2c6f302890dbe1b782630dfd014630680508a2719ac33886e08a13073446d4409881e1022282c6ed0e8d13d62598fb6814b008c05c80a480b70a9c02d410582ba17b4329810489a716ec2a884d289e70a943aa44e98e1e135a270c60d09da13bc270874d0aed134e3df85b8873718dc1cd43cf839a0f3a257c4550f7a1a420f3c453004602e408e81e68737152c35f8e5e846318543f382310d69075e2f081d687270e6c3fa839286db117c23386a286870d4417742318fba1fbc11843158bc602920b0c2a506860582118c1d509f10586229823082af05840ab40b9816602e216ec36d0a69090602e84d282cf18bc23c8e8b1e86059c120409d880612943e086ef122e0b743434081810218dc04e80d7044e033e43683151ee5027604084af013a14341a2846d019d12be04e82ed08a6078c05f833f010213a41038acd095e2b2a274c33f08a6078c05f808114b2296c257c61f132e044c0598023095e138e24e811e885f14b47a0415782ae008a16cca4f040a28620f2ca23040a296204ec09d10da185425886b4813b079404e8081040e21440358a62813b079404e806b15a9079603586950102143419f845303c602fc34d82d9040e296c52c8a63149e29842988415138621fc30f89971e82044c05981e514ad0b6634a80810a1a0cfc22981e30a0a2b2430f8997022602cc0f2c4af004504162e2873c813b213434a8ad28103027408280808257114c30781e502563a02082c1050c5e3a2c0fa842b00b610ba082c4530396039416c81050c2a0fe42ac859485b31e1c3c4409d81020cfc07e40638b8a0cfc2f682d91fa6018c2f08023013a079207ec417085217b40ae80df02b21d8407e4493882a14c41f840819f3e124c279864b02ba12ec24985c5082606fc04380810cae138c2748505041a28d45248a471482214430c84f48a0b2a5c56a8ad3159a186442684f5882a) (ReplayFast.packedGroup 6 0xdc434840b08a21f04148870907422b2c566849d159108960398bc51475059601b82251096107401b8165044a08cc58182f30c5908ce01b8225046604b2112c4c9143e2b540a2861105c60e242eb801f8de60fac30c8ad315061c7c15181a1003e14ac0668633044908ce425835c82cb0744264864a82a71ea4436882a822b214c38941058b463a9a07cc6190e3e1bd458440f1866603e201bc34b041a00dc5498bc5146900de106834b006e28dc3b5861f12b6366c55b8113155e21441c880fd06f22a9c004813b00eb1f3c06a8317011d00de22e820d178a001c03a8081006e0b041c48165001228e4523823f147e292430b87cf066e1c7c29885b90ade168c37983dd148101d65e28451041a120431b8a33066603c452483bb10aa0d6c52383d110a601d2078c105001221443e08bc50816083424086331d3228e43e780d5137e042c4478299044603c41cb8a41022a054a0c1c223030501d603a8531147d01d63e084510816215406583d100ea38d476882330a95048e091872687032bc406a8abe869712041c08853041e192c1a58a19132e18543b580a70bae28b43798619033e02144de85311d8e288c5c080bf142d0e06240820f0c960d2c1798a2a86bb1844253415382a6023a1a5c20f1435028e0e5847d019601f448380a320690d1e1b184610abe143a19ec1c101b6207a10dc013001e05e2051c0a3079501862008060832f18740cb87cf0286086a08cc44b094a1f0408c432b8b5e26f2192c44316650c5619a8aba85f30be414b42ad8c221a0a112c22520e107be23d885509b60c2426c8423062a07bc1568296862b21543da8f36861319bc3a083808087115c30a897500850b762ba82c585460ccc484890511de24bc1658759086507c643481f0851f100426b8687098d01de47b8077061109c622f859a83ab21540ea425181fe1302037c85500dd026e23b8f1b01360944424423b827606fa0f9c4cf0a420c7c2108ed104e107561e187e51e4e10042f385df0e821cec0da82970f7a14dc413406f880e1154037828f047610a40ea84990b2e20a20eac5e10e06075441283a30f4d00fe514803f10f21c740f942a78c122e3a0f9c30f0af607cc43986070896189459a876d01260d3c50a41f38b06092c2c180970f6a0e944398607089618942a28b350eda125421685f30ab6006425b40d385b6025c2c1869710e6181c225810f0e32028433a80d283cb0a8c1c2415382760de201fca29061e288c50f8a2903ca28ac01f8f9f143200fc7cf81f308ba054c303845510d615144168a2d073a0a9c379884f0e3e002430e856e807f288c01f8609083e15142718a2483cb28a416e8a2b1446287c16283c710d6031c0f2851d1f3e28b41ad884f1ae90b7651482dd007d0bae30382ea85f311cc12a83ff036e142a17ac4250556043a175c39d0059034e1b882db039218942f9835f0ada1a14069855a85bb21ac1a542c58672285a153c52f14410a06152847305b907ce50c8337143d079650880ab142d05be31a847d206a017c17a4145828a04b43b581e4825b015c57581f300ae04d430c8281054e0b14107820b183630445ba85a907c605bc30f8c050a9e04b460c42c580ae0a04107820b040a2dd411e8b98854f214418a428180ae0a04329817f88de05fa140c1f300ae04d41a982a7050221341028ba68503186402b8205050216b2153c20517490a065c880d507c6050c3e789bf170e223c0a682f9174505be06a814302dd07ce0a288690d2a0d2a0f2c05703c905d64df888f05f1051602b865280db01d43e0845105821014252853b0b49015e107806d1096015c0a2817503e60e2c13ecad304a7213456a41f38c9605d60a281cb00ae01b4425846f089605d413e859112ba04bc30f89971b361a5c7d9871903e61bac21a83bd005105d609a8253028a05d413bc46f051d094e02b806d041608fe524884d148d05160a2800d065a14320a2c66500da015c0a2832b00da04d411f85f9109a212c09787a908ae0814354857b17122ea408389490faa0fa40cb8252847f081411f414580da015c1028145109a082c5a84253972621345ca423f975621345d6422f888a0fa205ec14302822e3202bc05706ba02f210dc91305f102f6006864b08de112c05e85ba83e311443e0807507ee0d9c38386fb043606dc11f41198b4a1bba02bc06d1096046410580570d2a28ea08cc06d109618dc387895d044d030e3f2811901860cf412881f080db083c03640f9866e2d92059c69310ae16dc33e85df080e0e8c3da88410e5e0a5a04cc453016501b6036863701f20264117876b031d08be09a817500d90266036827701320f4c13b8099026a08145ce85a90c2e01b42fc822f0a4e19044b5813f04a509de036832d040a19a2136c1430282294a129c45710aa134409787a9040a1a22117c03500d905d631a847d00be40d448381cb08961c440a780a30db903e607c820500da08bc32540f980da04d4129877b088e11c4102820b145e072c31a903500be05d407c843510b63e9c518425380da1dec036820504160eac517422f8ed629520b2c47d089a21543e08075080e1c0c2b240b388fa18d42cf406d841e01b2018c70f006102a61b38475039614d4153844d05020592036c06d15aa02a4059813500da308c1028a8314aa2b4c29886f50342038e7cf8a9681bb)) (q (ReplayFast.packedGroup 6 0x3fcc13984c3038100ee01580c7000a007c35f8119002211f448380e501be1d342e682690ace020c01d40478f7e08aa00fc0111f3e0d6c1f5801e807715e41818046803f215406585191c6900460e5800500220024317815d20321aec25985510b7a13840284011803e0014078852507ea078c21181170842048409e80ef0c663e7c1618e8b002200ec191822b0826202c3db87c3100e0d5c0d8851b0f2d007e077801f146605940f2401f827204940e2801f01e2031c0778005023204ec03080ab0b9e21dc31e8d7c80c32ab423784110f5621dc1a68355070e06ec21180608277049400f80f1018e03bc002813b0b9e02ac31e88691af904ee1068aca827303bc09c816e824b007c0788005023229240d0846f147e28dc2968a3d0c660e443c085cd1e8628e4092808302760d8c0e083df09950686078801f149203bc0028119147e28dc296843f147a1b6451d88690f7e0c7c147828b07be3e7c51c84df04e1007e07781a102ca007c0d081e5841a2a0a0f0c57b00090686002857b034106ee55e82891535068600f80f1018e03bc002820d159602ac2e788691afa35e42d385470cad007e002857b01de2924003800510d21efc147801f0b4e28f4145810a82cb1eac1aa8a6482731eac1aa8a7a81e3001429180ef800a256c319802b0c2e00147cf8e99003605940e28441034206ec0778a8f15460a2456240ef9f3e006c3198e99000a03bc53e8a8101e215ec54140ef8a623e7c3198e9906de157407786f5041a04e454b41bb950e091c54d81e5157906862bd816e82cb29245238a33147e177451a41398c2e0684061411b841a2ae2086c0870dbe043414d402b800a139c319860b03961efc2f9811b0aaa00ac13481590272108412241399d1610842158f3f0a0613aa08dc125045503c621c8139041a03c207cc5a70e45023e21c8138800b00143b5808e81c71eb423c81cb0c3e185417284570226043c15584350f3e0a4c20c40d9802604740dd81e0811f001404786770bda265c22b8615021e02841fa861f0226366c7cf81cb023218cc1bc8b2903f2085c0d481a7197e092c7e387a101b23c7c40d408f8eee001203ec2a3066610e41f082c5086615d449787a91d8e0ae427c4005800a01f410680e280fb2904002c11b097601f47cf8005041a002403985a315062b2c54b807101f22b4a002cf9f0036046c047838f0009023e81a813b0976093c047411b823205945448a41038a08345578acd023600247cf829c82cb01f40b28073041a04640b78a8315522b2c41086331f3e3a6454b8ab906da14120b2c16500e628ea0b2c07d023212040b78a37147e28cc2f2882108be3e7c51a82a3066605941c88a3906c60f8409c8433001224b443485ed02ba23cc137891f196e03341d9830684730ccc09cc3e104e101f6003807c81c701cc566407d891204e4106807d0b420abc5448acd08de046c00485a715b2038c36c823881c72bc408c8aaf038a038a157c5a30b56002408d82d4853b2a741c88af1157e0cac1c0407d80fa0a66308870d0a861f5a03ec139041a071408c807d15122abc5788acd01c72bbc08d80091f3e0e4454e8319157d01f61c8813900fa08340e2811902de2a0c5548ad30c32110c07180091b060a1c55c8745152d038e30c8119155218442a78299033e038a09cca41053a12ec1278138849b291c5198a3514720cd42308fc8827340d409d8119027228dc047c009049a1e140478953110a228451d429d948201cc14e407d823611bc0e581190c22112c7cf86330f02139c75585f30022156c03e8675055d0a7614e800905820afc20b42c1853a002414383eb06b605746c182c10b560b562548656858309342e2810d1c7e16cc7068da71c560ecc3fd8e3c857f108416f429d8a9e168c0b786190c663a6412680d50f9e26fc4478586853326f44e188c70cc621fc18e84e50c82029c2958506851316bc15f4225944a081452d411986e60464112828885230dcc144c1f11f3e1432112cbc50449007e30b801f0499089608c8373044a18ea126cab9041a28e20b7ca49041a2b5208cc373023207c47cf811902dd08ce26e856e82330dcc11284030c6e245c3e0811910da0ab4362897d05060a2c142811f0a961d0a112cf9f003501d60a380748447021c0df42198c2e00220fdc577144507e630a8b2909f107c600d816f0a19077e7ae8075143905be354800c82cb08fc5238a3301de29220a4cae9109a2baa026c67b0099048e36d881e81f3110c37a80ab05b1030e2bd8a9c80bf2a5c4288aa4806f0b040f8401f87e2035200dc01f006e006c0398a968037007c549805f003e006c156812d1431006e00d805f803e00dc54b401f80be007c01b80731551026e603884d181101f63d2830c80bf00dc00f8aa900be15ec1fe801d07f1017e50d820b146d007e02f801f08fa102c22887c110aa07e4414869902460e6202fc01f0036007c31a847d0396192c483903500be113c0a480df026a09340ef809b01860d94111821905aa05bc1448393100e01f204dc63503f61a1414e83f70fca026a077c33501f1007e0b2807302ca00dc1198ad50522007c0408009089a186420582250bf62b4c20a89c310fe1f041c4826b159614c432085a3044603bc566401f803e0a464268ad2803f0fac2338a8315a603e4565801f08a21f04382423382ca) (ReplayFast.packedGroup 6 0x29c202fc0c7024a058c0b788210c9618ec31c863f109604e42f581c50882020402484550cfa1c3c2db84e90012017c3d485df026e3a64084854f025a15ac4a4894d0676220415081d90216029c1a140c782c6172c0928163027205bc4288299159602ac0e282b1018e10fc410864b0c7618e431f805f0546119c3198e99025a0ed419d8acd118a23a426b87bf0b9e076437982cd1af5058e09282990076212c0b1853b1429058e425853b00e63dca0a8c401036e070a0a2c61f0c66197c6cd89970226028407e865c81b317b407e815d01b104f606082fe803b00742ac413b880206dc40e41398be2292209bcacd10a22bc2096cac710a22ae2092c84b02ee00d4425812510a6081c1068a610716291a092c117006a212c5698a97009e1224037863b0c9628ec5658a83008e0044566404780de12240f98047034e40d208bc06f022d04860ca800c822f212c0bb8035021b112c28f848306b1040e5278207152d03fe1f08439132e187c05380ff05b9015e02b801b161903c6037800480e3225421c807081df07ec01f40c3839a0a02046c1cb09e501f643682ea80af0dcc0f8403b82f604b2015c4f100ad007e0bd8144800b007c2bd802b151201f400f80051556104406d836b06d200ea03ec01f000a00ac08c807d007616ac5424005805600141008a32800b0014526802b803e023435884490056001408c886d132e065448b86cb12ba029c22c846d06621bcc52d8aaf15e2030c55f81c7087e2084151859c811b00ac0028a5b0402290201cc4ef035500ae015801f011a00e406dc4110dae1aec39f403980720232065c32d156d0236015801f023201f6030886d0baa104422581950d96161423680871d7a1b7c73f833d053604dc7d6406190da1044225804313521b2c2c2846d021900ae002802b0b56047a015c02b0077007c002886d1b36265c48b895d007619fc55587570f160fd40468743023d00ee00f886d025e187c08c8043089210442c2825f073606cc40480ca805700ac01cc01f082200144be8f72805700ac00f886d07361d4c03e803a8057007c48b85c5003e00ac002803b00c2104406d83310b8a21b422585f70c6e047c00486cb029e185c2a780cb036609e40d681030c8225ac09f81170f521fcc2ff849d0072126c2a5826716e100e62fb864112d604fc31b8411089621b408b87a90bfe3b1c0ca84590d9610fc240817b0de600e407880ef0a95045e41583110dc5040e2998afd14c201d456240f19cc2364c0a88e4c81df1bcc21f85f70a56140c320896912d63b1c09f856b0bfe00e41bd83771a0a342415a8d768073377c1638573054600e2065c1950822032a06dc86d0c6e1b4440487530a961afc37140cb8cda0a6a030c01f000a046431b8285050621b42258411023e1b2c3a1806105e2152a041ca5100ff080451b402b8056007c436839b0ea601f408c8a6880fb1aec204402b823200142e2801f089610440a7802b14a1018614180db1792086c0dc403b803e21b422584110b0900ae365802a80732d5c4ca8b66805708045b78b6b16da01d45b4401f803e00e4541401f800a00ac01d803912b62b3424e811f095200ac4cb861508ae007c087809f07ea19dc30f811312b60464021803b00720724002800914aa2b3424e85a3023e17540308ad310d21b646c281eb14da371c209808705360f340bc4061800a00ac4cb80a70c3e03fc01d803912b6046452a8acd093a047c2ea854f0b462aa421f86170bf2007c37a853109fe12443208a97138625ac030813f15aa29b42b5810308261b7c3cc403b8072007c56540398072001401d4039840e00e403f80830b8a00ac002895b14b6127408f807d1496021c2ed407d932e029c30f80ff12b6296c21d8163034e294c1b5845b07c2298419c86f50a621b1c03e89310ac61242041c0050232294203fc207003e001452c407d875a01c2030c61510aa115c41587bd0f6a07240f681d508f60c2410a84190c3d00e6030803880e3116c2be4061809e00aa01cc061001200141038a5b0b46153c00f8a590cf21a7c015817b0232187c4cb80ff014e00e4530873f197e1ea42b5813f12d610bc255811e8073168c29880390c8101864ad802a80730ce44b9889512d604fc76389691d0e10ec2a785a30ad61ea427c86f305960b2420d80390d8e0df414680d51715014625980bb1d81007e002801f150600ee1038a4c803f007c33f802a803f00ec08c8071155210fc569861b038e00ac30f89970086044c05d805106b62a5c030818d15720d8c2f7801e80a300ac4cb861f022602ec01d807112b62b3408c84e700a2010c569861b000a17f403e811f0a66095c03d895b159a17dc30f80ff0b563d044b5896d027e22442b587a9025e104c14d829506620bf203ec6df082601fa038c00500762952030c0050bf901462a6854f042e18ac004403b840e001401d8a4f06b60464528802b0c6e187c4cb804301fe044c05380bb00fa294c0c68026807700141038a61023200ac266861f132e010c08980b5017600ec15985fd04ae0144299806080a3265c30f8113017601ec103895b14b601447a08061895a047a028c33912da224422b841309b20bf414d403b89660862015c0050c75007e2448ad480230c841328324800b078400880710056004423e8005003e14ac35f85cd00760484483852504d2))) (q (q (ReplayFast.packedGroup 6 0x1ca2015cec701b9007e437895d0df604bc34b84570392174c39f87b50d9e04ec00f40279242003200fc2110d1d006e00282fa801b0014568400795f60016002800d041e081c240864b1426001c004801b1432366c0b3401b801a083c00280270902192c0038009006a0a4450d82071426360c50e83e10102179450b802b145a0444219892d015a01345154007801a0014107820714263e7c006820f000a081c02b8439143200ac5168a130902192c0138007142e08e411e8a1c800f003424080050c96115c107802b145a186405f8695144628ac07785f9006202142d186f31e7e2892002c00d000a001c24085ca800b0034013800501020024103800700f23b8c52d85a30056298c05f8a590cf2185c01d8a610a6219044b48e8701aa031c5294007800e01b400d800d004e00140408009041a01cc029870f10d216dc203867d0bbe1ed474c8a39055206c404f808e800f01b400d800d004e00140408009041a12040398053000e28d45238337003e023c32b8a390baa056c20082230215014e029806c80e701b40138005001a08340158313149101b60068027000a02040048617040e1204015863701ae040c5318ee3017e19e452d8a590b4600c4530803b801a009c00284810c6e1a5406b4031804e124a00fc617004e03e2006c01f0062082c0e8864b001a11bc225886d092a103c50a4031803e009c00280310076009c00281d10c6e006c06b809d010500c60138005006200ee176801f03a2172a018c01f006201cc013800503a2033a018c01f004e001404080090bf60744015863702de035c54b803109d221a456685b70cfa04242a785a30bbe1ea42b58e9912920d0408d40318056007c0e8802702de001404080090bf62b4c20a89bd027e00c456584fb01da2b343d48109020900c6015801f03a2009c0b78ad30e3e10544e1887f137e2444233800508aa18dc06b84410102002430b85fb038a14c432085a10b46169c3198acd0cae3a6479f811b0de60d8c3e783850d1a042c17b8413010e08ec1dc40298c2a14f401880290119007e07e803b00da009c03a86b310e2007c5088701000901d607e803b147601b6013810d005601b403a809b00fe287a04dc02700f20012036c06d01360022036c0750036009c05b8ab907c601b450f40b7847a01d6013806d0a1900ee07e80db01ce01d40068f9f00ea00345088a47004e28d400d84150e3e270447b803b14720f8c004808102020334126403b948e28d420a89c111ee26f409f8075001a006c0158a110076184423780071b0600240788633016e3a2c51980cd061501d6013800500ea0dfc518407586a628e401380050102002451780750d79039e07e8a3b01b7036c0bf81070012039c01a4107820e009c08a80bf02320d4c08b8205143a01d42bd8224822f009c5288a1307c6294a08ac57f004e007c2bd835303be289206dc615005604542868a1f00760a4408b80090c5e036c2738626822f009c08a8a1f05222aa428683e3047a2ae208acad30c32009c0028ee3017e02045668679159600242d185310c8225a4743841501aa2a5c0638ab8821b16044388005003903f60158a4915aa041c51680fd0075041e0138915000903f610282e914c503c62258a111482054c08340e789621d4a06dc4d30011032e434801c818f18540138005018712bc0708615054a114c0e4847301863c8429a81e702d209840738716809b18cc0e584b30c26139c1e784b10be602ec2ab804c8147056c4b3409b8cfe00d203fc67f007501b634a80048057013c015864b004e03c2029c0270626001201ac027026a0204002402b8bb2216c1c7802b003e014c086402b805601bc0138119000a286a015c02b065a00d43648a10806b0dcc42d844b006a09dc051403583a211c4090402b8ee2007a013c84b004e00ac01a806d00fe0efc08a809a80ff00ac063806d806a01fc013884b0196214c036838b07a62e22065c07f0056009c425806d07160f4c5c2406d909605dc0158027003618ea01ac03500da0bcc01580c7804e01fc30785cb003501fe063807f0056183413e40c780fe07a401580c707a618ea063c02b004e2ad44298aa8813f1b3c197407f806a07a4015806d05e618ea036c02b004e2aa44288ab6805701fc08b802b00da212c20e83c880ff00ac03686a9022e080411f402b80fe01b40138ab514a2213400d8ab700e607bc015407f80fe009c0368ab5109a032a036c84b00da1acc0158027155629a203fc02700fd00ae0138a1b00562ab202fc113039618cc1bc878301fa02845944027824a017c013885304a50186368841304ba06dc09d83d9035a0a6a013c05f004e0494318405f818e212c02f8027024a018404f83af040a0f22063c05f004e049411f820b00c1027e013812514f2213453d4061804e0494515884d1459017e2258027024a0dcc42584110af601cc1e4805f04021df424a823f031211b4021835900c2097c08f849d0291017e013812515de213457840279096017c00e805f0e7e0dcc34a884b0d5e19dc0638637013e038c12c8026813f017c09280c712b604dc39f86cf132e187c425865f013e257437d812f0f7a1ed4357845703920dcc0a2884b0c1e081c56580db08fe12e206dc13b0baa138a063c05f1096031c00ec01d0cbd031e02f84491096078c29d83830d66036c08f8a73093a) (ReplayFast.packedGroup 6 0x1d241a98000803701e4019806b0156001c300807300f61bd401d84110036110c2348821038a0a8c19a8315014a0d8412840338fb2027401d4021844e1b2406b401d81ae1acc156803a803700d403686808003026c03d800100a6017a000c09b00be01ec03f800d10d202fc030843d038a116c06b801d004e0d8c00084550e1e19f405983d70f52001c03a8821021215d4481890b123e224c150831d014e0bbc1a8804c800321a400080750f7e173c027804c800301ac0068869017e0074013836300c210f40e2845b021200843d487bd0f6a15d401989031216001c4498821063a247c00d82b705420a8c3868035050e068c00480af0f9e0a5c35d8000804321a40108079009a0a2c02d401d90d21f04384835d0816007205fc3bf007100761d0801c813701ec0bd809b017e063a061c61d017502fe0bd80ca813701ec438809b00f6112c039846f092e0d54026409b82f601ec0f480bf0136089c043838d12fa013204dc17b013502fe434807a8177005400440b18c0a139c170401b80f202ac0304015802a0184061805f01aa006c104800c803721b42bd801b09521acc00ec07900b601d200ac01500ea007403c84a900b7127402b401d8186017c06a802702fe00341f3876b01b6032400e800708be10e42bf805b091624b44798035017e19fc035807b061602b406680b100fd016e01a800d066e016c34a80ba803b0034425801d013d036e06a80c3002a1a4206ccf9f0069035626480c3031e187c061862f0396063c3c3812906f209d40b584ef046e077478240cf829a063a061c22d0952015c2f680cf02ba17140df81bd007a037c0ac80e50e9a066403a80c3093a01e2067c15d0b8a104c06781d70b820132067c7fb0b8a17b4067851b0ca1033e209804c8187072c27386110b3102e60b68f5a80f701ec05c8a6101860f1c52340c380f602e453080bb0afe00b4569822d041228aa05dc0bb001102e605c807b01861dbc51540b983d23dbc56980c3145602e41b98038818f11243c740c38186080c56940c38176002405c857b00f621cc4598afd08962bbc0cb83e9158902ee2b0807a81732ad402a807a816f181c1e040b590d60e72051c61d02ea251a036c06d069a02d4051848d0035028e051846d115902d64368445014626ea052c44313320b2a051c34d091e101400d406d80da028c1a4803481470d24051807d149d028e439821f0c4a160c04b8697069e0d541a48719166a028c51a81fd0ba62862051c625166a13b433a860710e6072416d85710be61a142c540a182fa362c10e409f800e213c03d409b801a080c02f4087810e00d4242804c810f265c053861500fe009c1b1817f00e6118c0e3804d09fa01ac21f85f510da14ec20786f300f6053c18a8821000d0216430801a8107017c03f802707c6001a040c5110be500fe41886a7007e1f4c33086590d1614fa01fc6a7134e1f444c6897f115214fa002c005007d01fe0028ac280f7001457c4079800a2b9a03ac00515d901ce0028a5e80e3001460b406b800a2a32031c005164901860028a4480bf00145144057800a2b72028c86b063500ae303802a808706dc0514039800a012400485c500ae185422b80430c462acc0288005009200242e286150c4601ac57d8a8d00c22be4427833901b2297c310845715ce19dc08786f500720dd438d8aa11632017c4e2807115850186258873e80a312c426c86130c56139c25883cf024e208c028405b800a2b4454683331541015e0248009046201240048057067e03840cc84b30045015e024800904620124004806300ae13d44cb40578092002419f85c508a6016c0ab82cf03ae3a04259811d02260292024cbc5003e180c435801f800a2acc02484a1003d013e20981228093003402b801f009e0124071800514be2b0c03081470f9e32fc45087a9121e187c482839e8093013c0068057003e01e40248061800a297c5618af906c60f840a383b6809f015c006861d003e013c021805f080211cc30a81c90aa621a465f8bcd0e7e1ef43da86fb0e66098c36787e902a204ec38b83d90b1a165202fc005151a117c57c884f067229dc0028997080211cc0aa8255064e2b7402f80b50176076c0af84a31d21017e0028a8d0c2a2b9c33b82f50dea14bc119404f809e007a02bc005003e09ec57d404f8c2a030a015c86b0d69007e490801f178a009e0028ab2803f00ac00f86150c3e256c4cb8d9b004e007c2bf804f0eee265c22b8615021e02841098d8107ea187c0898d9b12b60724319805f06f217cc27c905303521e842ad824b10362b6c0c284b6809f0c4c00f402b8ed6007a013c05f197d007e002804f0056009c24083731542145443789970c3e257416b801e809f013c476802a809f0014015802706e6297c0e3804f15f6208465f8bcd10d21cfc34a87bd0df6010c54680571586051c3e783e1068d015e002806114ed013e002875d10ae2a3409787a904fe03fc561402b8056248401ac005154100ae4908005004e00d452f80050c3a208422e86150872071c57c884f066e067c04789bd138a265c30f8ac3112a029c08984011ed229dc0158a8d0172057c12d804f07b21fa435a404f8802057c12d807b198500d6002804f15f5009e0138057006901b60028bbe80af121c029caab009b001453b403b90da006a01ac0270cb6009c018c00506e6)) (q (ReplayFast.packedGroup 6 0x29a02ac005001a014e05480ac8017020c2c9819b093e01a4005858d014a020c02a403f8ea200fa010c0ab0042014a056c0ad1aa502a60c8819d1b2102160368067010a011c0bd80a8816b203c01c40b380c601e43eb408580da021c24f851100f217cc00280850b1902c62168427092a0052057c0b9000902b60c98d3c8157350c01d8d448063090417f8013006102a607d851b1e0e2372038c07f00ca01c2020c01f001900060208000814f02dc0004027804e0002018c031000100a60148000814b02c4000402b80560002051c6e90001027e0758000813b087c000409b86e2000204bc097000102660688000811f160c000408d91c60002045cfd1000102267778000810f190c00040858b920002041c5c7000102062df800080ff1894000407d90ea000203dc629000101e62a0800080ef21ac000407590f20002039c64f000101c6326800080df191c000406d8c8a0002035c60900010196303800080c7181400040618ba6000202fc5d1000101462a4800080733f3c00040338ebe0002006c00d006500de0c38d52803b0074000400d801a01ea019c05f000200cc459857b15d62b8c01c8abd0ac200240cb803680730d4c019c03314b22b2c01c8203000900e65658373006600e40ff4033800200cc03e8aca80670004028806108ea00cc55e4061800208841048a3e80a308b400240338002181c0198aeb0c52007c028886b073a01ec5718009109e0f1202fc035155900ce3b58a3f00020fb401940118022001202dc2ff0115015e1f28a6c80ab29cc0038a708083189416d835f008215043128501018a15b429c403d80aa00f401d8d5480ab354c0108e4880a700f46dc404f8f3a205a00dc01b0001013603183ef000901267d7806907b1011e28b808080871c94060817080431314010403d897e008201dc4bd004100d602a80008063182448d803d117900a62e386450c86163a013c17f054e031c0b9401d843e034a00dc1af000900560e481cb0023007452a81fd147500362978020800f12740104001802a00441e98027001a001c00d806b087600a400a800107ee0d9c008844f039218544cb87c1003e175c0538395086e01ec04f86f30d32135401a81d308e6412c17c401b802a00041fb83670022113c30a89970f820b9c2eb400180fe005400886150002006c0138ea10e92003404f800700be00ec3e78143014600c403a403b81760692018c0cf002900a63108030804f00443548014803700441e980158022006c0068039034a0054425801b001a00441c5803a802b005403d804f0092011c00d8011001a00e434883f90c3e265c0008029003211d40fb4015809e011c00d800d004e004401c805f07ce10e4029800708be00542458337009a00d40b08167001202240414015809e014c00380c30036003422f8047002200e44968e871072010c38d8035002a0324074808d00ca1c5a029c04f0ed60042027c01b0022013c006404980360034008803900be0124029804700360034008803900ae020c095800880af011c07a801080a7004404c8047803600340238011009f00e40d240479f3e01ac00d800d002200e402f8035003e011c024c20300e5011e008801b001a009c01c805f07ce10cc4968e8700f6010c3b580068087067c58d8031818601ca00dc3530035008601080430ec62e5c038822d004200c439540218042015a018c03100ad010e02b811f045a015c08f8481078e1caa01dc01f013d00de46f8004806708240024031878e047a016c17d030e028200fc01f0e920c3c000401f861e0d4c434801f0e7e1b3c065804905a6002200fc0d7003e063c20086fb0e0e11d40ad80430ce61bf412e804c803f2f3400f88c10021007e5e68869003e20b43038010803f00c4434803b005a1ef414b801f006e1e445e680330846108422580470a92063a023c1b7080205441ea825d06ad00c602386070061011e00f88690d6e20b201bc869007600cc36986cf0db60a5c1a9803680771ed40da85e1104d00de14f8356806721a400f87930db6013400f88690f261b3c369860701d620b43da8809084a0a5c37885e90c99007e187801f0db6013200fc01f061e00c65e68010803f00c43a4830f000200dc43482d30012007c00840318e920c3c000877909ee032c0c7402d979a03ac00840218c0e02d4016811e803b080c1048a2e8037021c008c01b0022008400e837f00990076010803300fe004400d800d00de001c00e807b013e00c401380150012023c19b80d88063102c02687c104d6060a010c18f003611bc01084a5004d00860108030806700cc0c78391003500ce00d8011045202a401d4011802200cc023806d09ed011e01980350022006c124818e8067006c0088301000e030c00e807b00d60a8c19a8353001a027c1688569031d004600e806100d6006c0e280330022009c03f807b002a0214004800706320362008c07f00c201ac00e8033004e006c0c7807b038a00547cf8009006a0c6400388550912011c03c801100e900ce03f801d00f601ac00d8061099200340c78033000e11f47cf826906b6090c11a804c806700cc22181c501860364427833905461c7c056819f05a224b44e080771ed100ce22c845b08c21194006806d000e218415d401d803a0086019818e803b006c3a483910001006e0308227003a008406b801b0067) (q (ReplayFast.packedGroup 5 0x1400380470ab619d43358051101a1c6404f4007839e07240e680af0262008a001c0510a2201e4009800f0c9212dc2f986670cde19540018718800b01b481c83db048219c4009804b0ab6011a000c00100f20004002880f01390016000805f00c2020c003800b00420014004400b82da127c2c680a48013017c040800700d2002414d8001011202cc01a802e80130184026400780ba018402f82ff0002018c7ab400180ca0002002c18700790006005800700c20014000805f0102020c0068009002a005c0084009800a00240a1814100ba0124018851b12b202f41048b4680230034005806100220012006c00d0ff200e2006c01d016a006c02f800b00c20014003803d0316003401b401b80be0204034800b07b2001c03080050106006c1ed867100fe072c0fa85950f66009200ec07d0115006e13680088017019402f807f0106127c2c6806102da16542f984ef0016017c0308081128a0252005c05f00c202142d8800b0102019c03480050536006c0208052803703cc0228022800f0184002805f0102020c00382bd1e3a006c00e81c90262028200dc05f010201a43fe83d91e3a0af403080050002020c035806d0262015400d817c803b001c407807f00e6005e02f80811e3a005c15e880900c20014041802d0a2201440238131081a00a43d2844f021e21ec289400780c2001402f800700420046037802d016201b4043806f0102020c2888047005203dc3d0804e800f000402f80610106017403f80070062146c0fa8010800f017c040805d1f0e01247d78069000e36bc01d8db0800f028c02f808300ee007400f803b1b4a372c6e483a9106230540038c12803f36e46d18dbd1b7e0ea401f401d9b8200ec6e6401b8db6015a000c01b0086009c000805f003a008200dc01f00ea010c013800100c2020400d805f01061ff43ad8f1d06520164019813080b3026c0a580590019007644e80750086009c00080610036017c0418097006a202401e8181031600740a5803b1a7d007600f81330312007202cc089013202cc06083050689010e44e805f00c20244041801f069e00d4021813d0112023a021c06b00b5009e03a80610102017c013804308de125421186a500b1010e3928094804f0184013800100ea017c0408083003e024c099805500c601cc03d817307d2111c02180888003112c00080750102018424a83e908de05ca049c07501020184264822f02e5000603a8093003e018402f809d000202441a7808f80be0204047824b07b5000603a80610036024c01680a903921aa40c480008153020c030801b005a00d4099405b81361124206805a810b05b404240a780fe) (ReplayFast.packedGroup 2 0x3b8071014e0004406808d0006014428c851b00be0204034806d000220343b68097084210943a7400380a201e4000880d00be02040018019096e0234125809e8007017c036808300c20204000800500f2021c0018007008e192425a802b0106020402f808700da000c03c80610002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32619 : (runProg 6 (evenMask 217) (s32619,get4 s32619 0) p32619).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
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
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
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
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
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
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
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
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h34 h72 h80 h98 h99 h103 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s32619 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3088 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u16 Z781 16),Z4382,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u124 Z1449 124),Z5555,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2338 45),Z7553,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z181,Z3319,Z181,Z181⟩,⟨Z1025,(R (R Z4801 u8 8) u72 72),Z1025,Z1025⟩,⟨Z1606,Z6138,Z1606,Z1606⟩,(R u49 Z2524 49)⟩,⟨⟨Z465,Z3550,Z465,Z465⟩,⟨Z1161,Z4908,Z1161,Z1161⟩,⟨Z1954,Z6514,Z1954,Z1954⟩,(R u126 Z2768 126)⟩,⟨⟨Z568,Z3799,Z568,Z568⟩,⟨Z1327,(R Z5204 u20 20),Z1327,Z1327⟩,⟨Z2193,Z7029,Z2193,Z2193⟩,Z2877⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u45 (R u29 Z3121 29) 45),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4741 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1484 93),Z5733,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2398 45),Z7624,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3359,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1042,(R (R Z4821 u8 8) u72 72),Z1042,Z1042⟩,⟨(R u34 (R Z1734 u33 33) 34),Z6218,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,(R u49 Z2576 49)⟩,⟨⟨Z498,Z3591,Z498,Z498⟩,⟨Z1192,(R Z4945 u20 20),Z1192,Z1192⟩,⟨(R u103 (R u99 Z2016 99) 103),Z6654,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,(R Z2808 u39 39)⟩,⟨⟨(R u16 Z584 16),Z3849,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1362,Z5267,Z1362,Z1362⟩,⟨Z2242,Z7319,Z2242,Z2242⟩,(R u113 Z2933 113)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3258 u125 125),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z931,(R (R Z4761 u8 8) u72 72),Z931,Z931⟩,⟨(R u29 Z1506 29),Z5974,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2456,Z7679,Z2456,Z2456⟩⟩,⟨⟨(R Z294 u72 72),Z3428,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1112,(R (R Z4843 u8 8) u72 72),Z1112,Z1112⟩,⟨(R u34 Z1832 34),Z6370,(R u34 Z1832 34),(R u34 Z1832 34)⟩,Z2628⟩,⟨⟨Z519,Z3641,Z519,Z519⟩,⟨(R (R Z1227 u8 8) u20 20),Z5014,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R u103 Z2058 103),Z6768,(R u103 Z2058 103),(R u103 Z2058 103)⟩,Z2831⟩,⟨⟨(R Z617 u80 80),Z3884,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1394,(R Z5341 u20 20),Z1394,Z1394⟩,⟨Z2275,Z7376,Z2275,Z2275⟩,(R u126 (R u124 Z2985 124) 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u124 Z3297 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z979,(R (R Z4780 u8 8) u72 72),Z979,Z979⟩,⟨(R u29 Z1564 29),Z6050,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2499 49),Z7807,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3501,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1136,(R (R Z4867 u8 8) u72 72),Z1136,Z1136⟩,⟨Z1864,Z6438,Z1864,Z1864⟩,Z2677⟩,⟨⟨Z547,Z3737,Z547,Z547⟩,⟨Z1254,(R Z5087 u20 20),Z1254,Z1254⟩,⟨(R u34 Z2145 34),Z6862,(R u34 Z2145 34),(R u34 Z2145 34)⟩,Z2854⟩,⟨⟨(R Z719 u80 80),(R (R Z4034 u8 8) u72 72),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1414,(R Z5386 u20 20),Z1414,Z1414⟩,⟨(R u109 Z2314 109),Z7504,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u124 Z3092 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u16 Z789 16),Z4442,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u124 Z1454 124),Z5607,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u109 Z2359 109),Z7563,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z188 u72 72),Z3324,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1030,(R (R Z4806 u8 8) u72 72),Z1030,Z1030⟩,⟨(R u16 Z1626 16),Z6154,(R u16 Z1626 16),(R u16 Z1626 16)⟩,(R u49 Z2529 49)⟩,⟨⟨Z478,Z3568,Z478,Z478⟩,⟨Z1170,Z4920,Z1170,Z1170⟩,⟨(R Z1973 u98 98),Z6531,(R Z1973 u98 98),(R Z1973 u98 98)⟩,Z2772⟩,⟨⟨(R u16 Z572 16),Z3816,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨Z1344,Z5243,Z1344,Z1344⟩,⟨Z2212,Z7165,Z2212,Z2212⟩,Z2881⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u126 (R Z3206 u125 125) 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z904 u20 20),(R (R Z4746 u8 8) u72 72),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1489 93),Z5757,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2412 109),Z7635,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z257,Z3382,Z257,Z257⟩,⟨(R u93 Z1077 93),(R (R Z4827 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 (R u99 Z1796 99) 103),Z6246,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,(R u49 Z2588 49)⟩,⟨⟨Z502,Z3596,Z502,Z502⟩,⟨Z1197,(R Z4951 u20 20),Z1197,Z1197⟩,⟨(R u103 Z2027 103),Z6678,(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z2815⟩,⟨⟨Z595,Z3854,Z595,Z595⟩,⟨Z1369,Z5294,Z1369,Z1369⟩,⟨Z2249,Z7338,Z2249,Z2249⟩,Z2946⟩⟩,⟨⟨⟨Z88,(R Z3263 u125 125),Z88,Z88⟩,⟨Z936,(R (R Z4767 u8 8) u72 72),Z936,Z936⟩,⟨(R u93 Z1529 93),Z5998,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2482,Z7706,Z2482,Z2482⟩⟩,⟨⟨Z298,Z3455,Z298,Z298⟩,⟨Z1118,(R (R Z4849 u8 8) u72 72),Z1118,Z1118⟩,⟨Z1836,Z6382,Z1836,Z1836⟩,(R (R Z2652 u20 20) u60 60)⟩,⟨⟨Z532,Z3707,Z532,Z532⟩,⟨Z1232,Z5062,Z1232,Z1232⟩,⟨(R u103 Z2064 103),Z6799,(R u103 Z2064 103),(R u103 Z2064 103)⟩,Z2840⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z3974 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1401,(R Z5353 u20 20),Z1401,Z1401⟩,⟨Z2281,Z7384,Z2281,Z2281⟩,(R u126 Z2989 126)⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R u126 (R u124 Z3301 124) 126),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z985,(R (R (R Z4786 u8 8) u20 20) u72 72),Z985,Z985⟩,⟨(R u29 Z1569 29),Z6074,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2507 113),Z7824,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3527,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1142,(R (R Z4872 u8 8) u72 72),Z1142,Z1142⟩,⟨(R u109 Z1905 109),Z6462,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 Z2713 113)⟩,⟨⟨Z555,Z3758,Z555,Z555⟩,⟨(R u93 Z1286 93),Z5115,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u34 Z2156 34),Z6873,(R u34 Z2156 34),(R u34 Z2156 34)⟩,Z2858⟩,⟨⟨Z724,Z4093,Z724,Z724⟩,⟨(R Z1434 u20 20),Z5434,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u109 Z2319 109),Z7514,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 Z3096 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u16 (R Z798 u8 8) 16),(R (R Z4733 u8 8) u72 72),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u124 Z1458 124),Z5654,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z7574,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R Z192 u72 72),Z3335,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1034,(R (R Z4812 u8 8) u72 72),Z1034,Z1034⟩,⟨(R Z1653 u80 80),Z6178,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u113 Z2549 113)⟩,⟨⟨Z485,Z3575,Z485,Z485⟩,⟨Z1179,Z4926,Z1179,Z1179⟩,⟨(R u103 (R u99 Z2004 99) 103),Z6614,(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,Z2776⟩,⟨⟨(R u16 Z576 16),Z3823,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1353,Z5249,Z1353,Z1353⟩,⟨(R u99 Z2223 99),Z7240,(R u99 Z2223 99),(R u99 Z2223 99)⟩,Z2887⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3216,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z921,(R (R (R Z4752 u8 8) u20 20) u72 72),Z921,Z921⟩,⟨(R u93 Z1494 93),Z5838,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7642,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R Z270 u8 8),Z3410,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1095,(R (R Z4832 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u103 (R u99 Z1808 99) 103),Z6274,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,(R u113 (R u99 Z2604 99) 113)⟩,⟨⟨Z507,Z3618,Z507,Z507⟩,⟨Z1201,Z4984,Z1201,Z1201⟩,⟨Z2044,Z6690,Z2044,Z2044⟩,(R u103 Z2819 103)⟩,⟨⟨Z605,Z3861,Z605,Z605⟩,⟨Z1377,(R Z5313 u20 20),Z1377,Z1377⟩,⟨(R Z2265 u60 60),Z7347,(R Z2265 u60 60),(R Z2265 u60 60)⟩,(R Z2970 u60 60)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3274,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z960 u20 20),(R (R Z4771 u8 8) u72 72),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z6014,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R Z2486 u80 80),Z7714,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R Z321 u8 8),Z3488,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1124,(R (R Z4854 u8 8) u72 72),Z1124,Z1124⟩,⟨(R u99 Z1850 99),Z6398,(R u99 Z1850 99),(R u99 Z1850 99)⟩,(R u124 Z2663 124)⟩,⟨⟨Z537,Z3722,Z537,Z537⟩,⟨Z1240,Z5069,Z1240,Z1240⟩,⟨(R u109 Z2110 109),Z6822,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2845⟩,⟨⟨Z671,(R (R Z3990 u8 8) u72 72),Z671,Z671⟩,⟨Z1406,(R Z5363 u20 20),Z1406,Z1406⟩,⟨(R u124 Z2285 124),Z7389,(R u124 Z2285 124),(R u124 Z2285 124)⟩,(R Z3020 u60 60)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R u126 Z3305 126),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1017,(R (R (R Z4790 u8 8) u20 20) u72 72),Z1017,Z1017⟩,⟨(R u93 Z1583 93),Z6090,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2512 113),Z7829,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z429,Z3533,Z429,Z429⟩,⟨Z1146,(R (R Z4888 u8 8) u72 72),Z1146,Z1146⟩,⟨Z1924,Z6478,Z1924,Z1924⟩,(R Z2731 u125 125)⟩,⟨⟨Z560,Z3763,Z560,Z560⟩,⟨Z1304,Z5129,Z1304,Z1304⟩,⟨Z2178,Z6882,Z2178,Z2178⟩,Z2866⟩,⟨⟨Z742,Z4134,Z742,Z742⟩,⟨(R (R Z1439 u20 20) u60 60),Z5474,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2326 109),Z7541,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u124 Z3101 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4737 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1473 29),Z5718,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2385 45),Z7613,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3352,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1038,(R (R Z4816 u8 8) u72 72),Z1038,Z1038⟩,⟨(R Z1657 u80 80),Z6202,(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u113 Z2555 113)⟩,⟨⟨Z491,Z3582,Z491,Z491⟩,⟨Z1184,(R Z4938 u20 20),Z1184,Z1184⟩,⟨(R u103 (R u99 Z2009 99) 103),Z6630,(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,Z2783⟩,⟨⟨Z580,Z3830,Z580,Z580⟩,⟨Z1357,Z5259,Z1357,Z1357⟩,⟨(R u99 Z2232 99),Z7309,(R u99 Z2232 99),(R u99 Z2232 99)⟩,(R u49 Z2895 49)⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3235,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z925,(R (R Z4756 u8 8) u72 72),Z925,Z925⟩,⟨(R u29 Z1501 29),Z5954,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u16 Z2451 16),Z7669,(R u16 Z2451 16),(R u16 Z2451 16)⟩⟩,⟨⟨Z290,Z3420,Z290,Z290⟩,⟨Z1107,(R (R Z4838 u8 8) u72 72),Z1107,Z1107⟩,⟨Z1818,Z6350,Z1818,Z1818⟩,(R u113 Z2614 113)⟩,⟨⟨Z511,Z3633,Z511,Z511⟩,⟨Z1216,Z5007,Z1216,Z1216⟩,⟨(R (R Z2053 u8 8) u39 39),Z6748,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,(R u103 Z2827 103)⟩,⟨⟨(R Z612 u80 80),Z3880,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1386,(R Z5327 u20 20),Z1386,Z1386⟩,⟨Z2270,Z7371,Z2270,Z2270⟩,(R u124 Z2976 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u126 Z3293 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z969,(R (R Z4775 u8 8) u72 72),Z969,Z969⟩,⟨Z1553,Z6030,Z1553,Z1553⟩,⟨(R u49 Z2492 49),Z7726,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3495,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1132,(R (R Z4861 u8 8) u72 72),Z1132,Z1132⟩,⟨(R u99 Z1854 99),Z6422,(R u99 Z1854 99),(R u99 Z1854 99)⟩,(R u124 Z2671 124)⟩,⟨⟨Z543,Z3729,Z543,Z543⟩,⟨(R Z1250 u72 72),(R Z5078 u20 20),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u109 Z2122 109),Z6835,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2849⟩,⟨⟨Z696,(R (R Z4006 u8 8) u72 72),Z696,Z696⟩,⟨Z1410,(R Z5376 u20 20),Z1410,Z1410⟩,⟨(R u45 Z2303 45),Z7396,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R Z3024 u60 60)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),(R u124 Z3309 124),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1021,(R (R (R Z4795 u8 8) u20 20) u72 72),Z1021,Z1021⟩,⟨(R u93 Z1593 93),Z6114,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2519 113),Z7846,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3545,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1154,(R (R Z4894 u8 8) u72 72),Z1154,Z1154⟩,⟨(R u34 Z1936 34),Z6490,(R u34 Z1936 34),(R u34 Z1936 34)⟩,(R Z2759 u62 62)⟩,⟨⟨Z564,Z3793,Z564,Z564⟩,⟨Z1318,Z5148,Z1318,Z1318⟩,⟨(R Z2186 u98 98),Z7015,(R Z2186 u98 98),(R Z2186 u98 98)⟩,Z2870⟩,⟨⟨(R Z774 u80 80),(R Z4258 u20 20),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1444,Z5523,Z1444,Z1444⟩,⟨(R u45 Z2331 45),Z7545,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u124 Z3084 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u124 Z3089 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u16 Z783 16),Z4386,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1451,Z5591,Z1451,Z1451⟩,⟨(R u109 Z2356 109),Z7557,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z182,Z3320,Z182,Z182⟩,⟨Z1027,(R (R Z4802 u8 8) u72 72),Z1027,Z1027⟩,⟨(R u16 Z1623 16),Z6142,(R u16 Z1623 16),(R u16 Z1623 16)⟩,(R u49 (R u34 Z2525 34) 49)⟩,⟨⟨Z471,Z3563,Z471,Z471⟩,⟨Z1165,Z4910,Z1165,Z1165⟩,⟨Z1966,Z6518,Z1966,Z1966⟩,(R u126 Z2769 126)⟩,⟨⟨Z569,Z3800,Z569,Z569⟩,⟨Z1330,Z5213,Z1330,Z1330⟩,⟨Z2196,Z7087,Z2196,Z2196⟩,Z2878⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R u126 Z3195 126),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4742 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1485 93),Z5742,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2409 109),Z7625,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3373,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1044 29),(R (R Z4822 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u34 (R Z1735 u33 33) 34),Z6230,(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,(R u49 Z2577 49)⟩,⟨⟨Z499,Z3593,Z499,Z499⟩,⟨Z1193,(R Z4946 u20 20),Z1193,Z1193⟩,⟨(R u103 (R u99 Z2020 99) 103),Z6658,(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,(R Z2810 u39 39)⟩,⟨⟨Z585,Z3850,Z585,Z585⟩,⟨Z1363,Z5278,Z1363,Z1363⟩,⟨Z2243,Z7324,Z2243,Z2243⟩,(R u113 Z2934 113)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3259 u125 125),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z932,(R (R Z4762 u8 8) u72 72),Z932,Z932⟩,⟨(R u29 Z1508 29),Z5978,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2466,Z7680,Z2466,Z2466⟩⟩,⟨⟨(R Z295 u72 72),Z3430,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1114,(R (R Z4844 u8 8) u72 72),Z1114,Z1114⟩,⟨(R u34 Z1833 34),Z6371,(R u34 Z1833 34),(R u34 Z1833 34)⟩,(R Z2649 u60 60)⟩,⟨⟨Z522,Z3677,Z522,Z522⟩,⟨Z1228,Z5037,Z1228,Z1228⟩,⟨(R u103 Z2059 103),Z6771,(R u103 Z2059 103),(R u103 Z2059 103)⟩,(R u103 Z2832 103)⟩,⟨⟨Z618,Z3885,Z618,Z618⟩,⟨Z1395,(R Z5342 u20 20),Z1395,Z1395⟩,⟨(R u124 Z2276 124),Z7378,(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R u124 Z2986 124)⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3298,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z980,(R (R Z4783 u8 8) u72 72),Z980,Z980⟩,⟨(R u29 Z1565 29),Z6054,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2503 49),Z7809,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨Z343,Z3503,Z343,Z343⟩,⟨Z1137,(R (R Z4869 u8 8) u72 72),Z1137,Z1137⟩,⟨(R Z1870 u98 98),Z6442,(R Z1870 u98 98),(R Z1870 u98 98)⟩,Z2681⟩,⟨⟨Z548,Z3739,Z548,Z548⟩,⟨(R u29 Z1255 29),Z5093,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u34 Z2150 34),Z6864,(R u34 Z2150 34),(R u34 Z2150 34)⟩,Z2855⟩,⟨⟨(R Z720 u80 80),(R (R Z4046 u8 8) u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1416,(R Z5397 u20 20),Z1416,Z1416⟩,⟨(R u109 Z2315 109),Z7505,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u124 Z3093 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u16 Z790 16),Z4474,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u124 Z1455 124),Z5618,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2360 109),Z7570,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z189 u72 72),Z3326,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1031,(R (R Z4807 u8 8) u72 72),Z1031,Z1031⟩,⟨Z1628,Z6158,Z1628,Z1628⟩,(R u49 (R u34 Z2530 34) 49)⟩,⟨⟨Z480,Z3569,Z480,Z480⟩,⟨Z1172,(R Z4921 u20 20),Z1172,Z1172⟩,⟨Z1974,Z6602,Z1974,Z1974⟩,Z2773⟩,⟨⟨Z573,Z3818,Z573,Z573⟩,⟨Z1347,Z5246,Z1347,Z1347⟩,⟨(R u99 Z2217 99),Z7177,(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z2882⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u126 (R Z3207 u125 125) 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z906 u20 20),(R (R Z4747 u8 8) u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1490 93),Z5769,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7636,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z267,Z3385,Z267,Z267⟩,⟨(R u93 Z1082 93),(R (R Z4828 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 (R u99 Z1797 99) 103),Z6262,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,(R u49 Z2590 49)⟩,⟨⟨Z503,Z3613,Z503,Z503⟩,⟨Z1198,Z4957,Z1198,Z1198⟩,⟨Z2030,Z6681,Z2030,Z2030⟩,(R u103 Z2816 103)⟩,⟨⟨Z599,Z3855,Z599,Z599⟩,⟨Z1370,Z5299,Z1370,Z1370⟩,⟨Z2253,Z7340,Z2253,Z2253⟩,(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3264,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z957 u20 20),(R (R (R Z4768 u8 8) u20 20) u72 72),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6002,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R Z2483 u80 80),Z7707,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R Z299 u72 72),Z3456,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1119,(R (R Z4850 u8 8) u72 72),Z1119,Z1119⟩,⟨Z1837,Z6386,Z1837,Z1837⟩,(R (R Z2653 u20 20) u60 60)⟩,⟨⟨Z533,Z3708,Z533,Z533⟩,⟨Z1234,Z5063,Z1234,Z1234⟩,⟨(R Z2082 u72 72),Z6801,(R Z2082 u72 72),(R Z2082 u72 72)⟩,Z2841⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z3978 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1402,(R Z5354 u20 20),Z1402,Z1402⟩,⟨(R u124 Z2282 124),Z7386,(R u124 Z2282 124),(R u124 Z2282 124)⟩,(R u126 Z2991 126)⟩⟩,⟨⟨⟨Z141,(R u126 (R u124 Z3302 124) 126),Z141,Z141⟩,⟨Z986,(R (R (R Z4787 u8 8) u20 20) u72 72),Z986,Z986⟩,⟨(R u93 Z1580 93),Z6078,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2508 113),Z7825,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3528,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1143,(R (R Z4875 u8 8) u72 72),Z1143,Z1143⟩,⟨(R u109 Z1906 109),Z6466,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2714 113)⟩,⟨⟨Z556,Z3759,Z556,Z556⟩,⟨(R u93 Z1287 93),Z5120,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2159,Z6875,Z2159,Z2159⟩,Z2859⟩,⟨⟨(R u16 Z729 16),Z4094,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R (R Z1435 u20 20) u60 60),Z5436,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u109 Z2321 109),Z7520,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 Z3097 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u16 (R Z799 u8 8) 16),(R (R Z4734 u8 8) u72 72),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u124 Z1459 124),Z5679,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 Z2364 109),Z7577,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R Z193 u72 72),Z3337,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1035,(R (R Z4813 u8 8) u72 72),Z1035,Z1035⟩,⟨Z1654,Z6182,Z1654,Z1654⟩,(R u113 Z2550 113)⟩,⟨⟨Z486,Z3578,Z486,Z486⟩,⟨Z1180,Z4927,Z1180,Z1180⟩,⟨(R u103 Z2006 103),Z6618,(R u103 Z2006 103),(R u103 Z2006 103)⟩,(R u126 Z2777 126)⟩,⟨⟨(R u16 Z577 16),Z3825,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1354,Z5254,Z1354,Z1354⟩,⟨(R u99 Z2224 99),Z7271,(R u99 Z2224 99),(R u99 Z2224 99)⟩,Z2888⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3232,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z922,(R (R Z4753 u8 8) u72 72),Z922,Z922⟩,⟨(R u93 Z1496 93),Z5879,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7660,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z281,Z3412,Z281,Z281⟩,⟨Z1098,(R (R Z4833 u8 8) u72 72),Z1098,Z1098⟩,⟨(R u103 (R u99 Z1809 99) 103),Z6278,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,(R u113 Z2605 113)⟩,⟨⟨Z508,Z3619,Z508,Z508⟩,⟨Z1203,Z5001,Z1203,Z1203⟩,⟨Z2047,Z6694,Z2047,Z2047⟩,Z2820⟩,⟨⟨Z606,Z3866,Z606,Z606⟩,⟨Z1380,(R Z5317 u20 20),Z1380,Z1380⟩,⟨(R Z2266 u60 60),Z7348,(R Z2266 u60 60),(R Z2266 u60 60)⟩,(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3284,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z962,(R (R Z4772 u8 8) u72 72),Z962,Z962⟩,⟨(R u93 Z1534 93),Z6018,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2487 u80 80),Z7717,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3489,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1125,(R (R Z4855 u8 8) u72 72),Z1125,Z1125⟩,⟨(R u99 Z1851 99),Z6402,(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R u124 Z2665 124)⟩,⟨⟨Z539,Z3724,Z539,Z539⟩,⟨Z1242,Z5072,Z1242,Z1242⟩,⟨(R u109 Z2115 109),Z6831,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2846⟩,⟨⟨(R u16 Z682 16),(R (R Z3994 u8 8) u72 72),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1407,(R Z5368 u20 20),Z1407,Z1407⟩,⟨(R u124 Z2287 124),Z7390,(R u124 Z2287 124),(R u124 Z2287 124)⟩,(R Z3021 u60 60)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R u126 Z3306 126),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1018,(R (R (R Z4792 u8 8) u20 20) u72 72),Z1018,Z1018⟩,⟨(R u93 Z1590 93),Z6094,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2514 113),Z7831,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3536,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1147,(R (R Z4889 u8 8) u72 72),Z1147,Z1147⟩,⟨(R u34 Z1925 34),Z6482,(R u34 Z1925 34),(R u34 Z1925 34)⟩,Z2734⟩,⟨⟨Z561,Z3764,Z561,Z561⟩,⟨Z1307,Z5138,Z1307,Z1307⟩,⟨(R Z2183 u98 98),Z6951,(R Z2183 u98 98),(R Z2183 u98 98)⟩,Z2867⟩,⟨⟨(R Z771 u80 80),(R Z4190 u20 20),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1441,Z5477,Z1441,Z1441⟩,⟨(R (R u109 Z2328 109) u125 125),Z7542,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,(R u124 Z3081 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u124 Z3102 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4738 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1474 29),Z5719,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2386 45),Z7614,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u1 Z207 1),Z3353,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1039,(R (R Z4817 u8 8) u72 72),Z1039,Z1039⟩,⟨(R Z1658 u80 80),Z6206,(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u113 Z2557 113)⟩,⟨⟨Z492,Z3585,Z492,Z492⟩,⟨Z1186,(R Z4941 u20 20),Z1186,Z1186⟩,⟨(R u103 (R u99 Z2010 99) 103),Z6634,(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,Z2787⟩,⟨⟨Z581,Z3842,Z581,Z581⟩,⟨Z1358,Z5261,Z1358,Z1358⟩,⟨(R u99 Z2233 99),Z7312,(R u99 Z2233 99),(R u99 Z2233 99)⟩,(R u113 Z2921 113)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3237,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z926,(R (R Z4757 u8 8) u72 72),Z926,Z926⟩,⟨(R u29 Z1502 29),Z5958,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2452,Z7670,Z2452,Z2452⟩⟩,⟨⟨Z291,Z3422,Z291,Z291⟩,⟨Z1108,(R (R Z4839 u8 8) u72 72),Z1108,Z1108⟩,⟨(R u34 Z1829 34),Z6354,(R u34 Z1829 34),(R u34 Z1829 34)⟩,(R u113 (R u99 Z2615 99) 113)⟩,⟨⟨Z512,Z3635,Z512,Z512⟩,⟨(R (R Z1222 u8 8) u20 20),Z5008,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R (R Z2055 u8 8) u39 39),Z6753,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,Z2828⟩,⟨⟨(R Z613 u80 80),Z3881,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1388,(R Z5330 u20 20),Z1388,Z1388⟩,⟨(R u124 Z2271 124),Z7372,(R u124 Z2271 124),(R u124 Z2271 124)⟩,(R u126 Z2978 126)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u126 Z3294 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z970,(R (R Z4777 u8 8) u72 72),Z970,Z970⟩,⟨(R u29 Z1554 29),Z6034,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2494 49),Z7729,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z326 u39 39),Z3496,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1133,(R (R Z4862 u8 8) u72 72),Z1133,Z1133⟩,⟨Z1861,Z6426,Z1861,Z1861⟩,(R u124 Z2672 124)⟩,⟨⟨Z544,Z3730,Z544,Z544⟩,⟨(R Z1251 u72 72),(R Z5079 u20 20),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2133 u97 97),Z6838,(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z2850⟩,⟨⟨Z714,(R (R Z4013 u8 8) u72 72),Z714,Z714⟩,⟨Z1411,(R Z5377 u20 20),Z1411,Z1411⟩,⟨(R u45 Z2305 45),Z7493,(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R u124 Z3026 124)⟩⟩,⟨⟨⟨Z175,Z3310,Z175,Z175⟩,⟨Z1022,(R (R (R Z4798 u8 8) u20 20) u72 72),Z1022,Z1022⟩,⟨(R u93 Z1594 93),Z6118,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z7847,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3546,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1155,(R (R Z4897 u8 8) u72 72),Z1155,Z1155⟩,⟨(R u34 Z1937 34),Z6502,(R u34 Z1937 34),(R u34 Z1937 34)⟩,(R u126 Z2762 126)⟩,⟨⟨Z565,Z3794,Z565,Z565⟩,⟨Z1321,Z5150,Z1321,Z1321⟩,⟨(R Z2187 u98 98),Z7019,(R Z2187 u98 98),(R Z2187 u98 98)⟩,Z2871⟩,⟨⟨Z776,(R Z4266 u20 20),Z776,Z776⟩,⟨(R u124 Z1446 124),Z5531,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2333 45),Z7547,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u124 Z3085 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 Z3090 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u16 Z784 16),Z4418,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u124 Z1452 124),Z5599,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2357 109),Z7559,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z183,Z3321,Z183,Z183⟩,⟨Z1028,(R (R Z4803 u8 8) u72 72),Z1028,Z1028⟩,⟨Z1624,Z6146,Z1624,Z1624⟩,(R u49 Z2526 49)⟩,⟨⟨Z472,Z3564,Z472,Z472⟩,⟨Z1167,Z4911,Z1167,Z1167⟩,⟨(R Z1971 u98 98),Z6529,(R Z1971 u98 98),(R Z1971 u98 98)⟩,Z2770⟩,⟨⟨(R u16 Z570 16),Z3811,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1335,Z5236,Z1335,Z1335⟩,⟨Z2199,Z7157,Z2199,Z2199⟩,Z2879⟩⟩,⟨⟨⟨Z35,(R u126 Z3201 126),Z35,Z35⟩,⟨Z883,(R (R Z4744 u8 8) u72 72),Z883,Z883⟩,⟨(R u93 Z1486 93),Z5743,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7626,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z244,Z3375,Z244,Z244⟩,⟨(R u93 Z1070 93),(R (R Z4825 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u34 (R Z1736 u33 33) 34),Z6238,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,(R u49 Z2579 49)⟩,⟨⟨Z500,Z3594,Z500,Z500⟩,⟨Z1195,(R Z4947 u20 20),Z1195,Z1195⟩,⟨(R u103 (R u99 Z2021 99) 103),Z6662,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,(R Z2811 u39 39)⟩,⟨⟨Z593,Z3852,Z593,Z593⟩,⟨Z1365,Z5279,Z1365,Z1365⟩,⟨Z2246,Z7326,Z2246,Z2246⟩,(R u113 Z2939 113)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3260 u125 125),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z933,(R (R Z4763 u8 8) u72 72),Z933,Z933⟩,⟨(R u93 Z1527 93),Z5982,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2472,Z7686,Z2472,Z2472⟩⟩,⟨⟨(R Z296 u72 72),Z3451,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1116,(R (R Z4845 u8 8) u72 72),Z1116,Z1116⟩,⟨(R u34 Z1834 34),Z6374,(R u34 Z1834 34),(R u34 Z1834 34)⟩,(R (R Z2650 u20 20) u60 60)⟩,⟨⟨Z524,Z3691,Z524,Z524⟩,⟨Z1229,Z5053,Z1229,Z1229⟩,⟨(R u103 Z2061 103),Z6773,(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u103 Z2833 103)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3886,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1396,(R Z5345 u20 20),Z1396,Z1396⟩,⟨(R u124 Z2278 124),Z7379,(R u124 Z2278 124),(R u124 Z2278 124)⟩,(R u124 Z2987 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3299,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z983,(R (R (R Z4784 u8 8) u20 20) u72 72),Z983,Z983⟩,⟨(R u29 Z1566 29),Z6058,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 (R Z2505 u33 33) 49),Z7810,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3505,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1138,(R (R Z4870 u8 8) u72 72),Z1138,Z1138⟩,⟨Z1871,Z6446,Z1871,Z1871⟩,(R u49 Z2682 49)⟩,⟨⟨Z550,Z3741,Z550,Z550⟩,⟨(R u29 Z1260 29),Z5098,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u34 Z2151 34),Z6866,(R u34 Z2151 34),(R u34 Z2151 34)⟩,Z2856⟩,⟨⟨(R Z721 u80 80),(R Z4057 u20 20),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1419,(R Z5399 u20 20),Z1419,Z1419⟩,⟨(R u109 Z2317 109),Z7507,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R u124 Z3094 124),(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R u16 Z793 16),Z4554,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1456,Z5637,Z1456,Z1456⟩,⟨(R u126 (R u109 Z2361 109) 126),Z7571,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R Z190 u72 72),Z3328,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1032,(R (R Z4808 u8 8) u72 72),Z1032,Z1032⟩,⟨Z1647,Z6162,Z1647,Z1647⟩,(R u49 Z2531 49)⟩,⟨⟨Z481,Z3572,Z481,Z481⟩,⟨Z1175,Z4924,Z1175,Z1175⟩,⟨(R Z1975 u98 98),Z6606,(R Z1975 u98 98),(R Z1975 u98 98)⟩,(R u126 Z2774 126)⟩,⟨⟨Z574,Z3821,Z574,Z574⟩,⟨Z1348,Z5247,Z1348,Z1348⟩,⟨Z2219,Z7180,Z2219,Z2219⟩,Z2884⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R u126 (R Z3208 u125 125) 126),(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R Z907 u20 20),(R (R Z4750 u8 8) u72 72),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1491 93),Z5770,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2420 109),Z7638,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R Z268 u8 8),Z3386,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u93 Z1083 93),(R (R Z4829 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 (R u99 Z1798 99) 103),Z6266,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,(R u113 Z2602 113)⟩,⟨⟨Z504,Z3614,Z504,Z504⟩,⟨Z1199,Z4966,Z1199,Z1199⟩,⟨Z2041,Z6682,Z2041,Z2041⟩,Z2817⟩,⟨⟨Z600,Z3856,Z600,Z600⟩,⟨Z1374,Z5302,Z1374,Z1374⟩,⟨Z2255,Z7342,Z2255,Z2255⟩,(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3272,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z958 u20 20),(R (R Z4769 u8 8) u72 72),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 Z1531 93),Z6006,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2484 u80 80),Z7711,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z300,Z3458,Z300,Z300⟩,⟨Z1120,(R (R Z4852 u8 8) u72 72),Z1120,Z1120⟩,⟨Z1838,Z6390,Z1838,Z1838⟩,(R (R Z2654 u20 20) u60 60)⟩,⟨⟨Z534,Z3715,Z534,Z534⟩,⟨Z1236,Z5064,Z1236,Z1236⟩,⟨Z2083,Z6802,Z2083,Z2083⟩,Z2842⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z3982 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1403,(R Z5356 u20 20),Z1403,Z1403⟩,⟨Z2283,Z7387,Z2283,Z2283⟩,Z2999⟩⟩,⟨⟨⟨Z150,(R u126 (R u124 Z3303 124) 126),Z150,Z150⟩,⟨Z988,(R (R (R Z4788 u8 8) u20 20) u72 72),Z988,Z988⟩,⟨(R u93 Z1581 93),Z6082,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2510 113),Z7826,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z406,Z3530,Z406,Z406⟩,⟨Z1144,(R (R Z4884 u8 8) u72 72),Z1144,Z1144⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6470,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u113 Z2719 113)⟩,⟨⟨Z557,Z3761,Z557,Z557⟩,⟨(R u93 Z1292 93),Z5121,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2166,Z6876,Z2166,Z2166⟩,Z2860⟩,⟨⟨(R u16 Z733 16),Z4117,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R (R Z1437 u20 20) u60 60),Z5464,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2322 109),Z7539,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u124 Z3098 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u16 (R Z802 u8 8) 16),(R (R (R Z4735 u8 8) u20 20) u72 72),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u29 Z1469 29),Z5692,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z7605,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z194,Z3339,Z194,Z194⟩,⟨Z1036,(R (R Z4814 u8 8) u72 72),Z1036,Z1036⟩,⟨(R Z1655 u80 80),Z6186,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u113 Z2552 113)⟩,⟨⟨Z488,Z3579,Z488,Z488⟩,⟨Z1181,Z4928,Z1181,Z1181⟩,⟨(R u103 Z2007 103),Z6622,(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u126 Z2778 126)⟩,⟨⟨(R u16 Z578 16),Z3826,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1355,Z5257,Z1355,Z1355⟩,⟨(R u99 Z2229 99),Z7285,(R u99 Z2229 99),(R u99 Z2229 99)⟩,Z2889⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3233,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z923,(R (R Z4754 u8 8) u72 72),Z923,Z923⟩,⟨(R (R u93 Z1499 93) u125 125),Z5907,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2424 109),Z7666,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z282,Z3417,Z282,Z282⟩,⟨Z1101,(R (R Z4834 u8 8) u72 72),Z1101,Z1101⟩,⟨(R u103 (R u99 Z1810 99) 103),Z6286,(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,(R u113 Z2612 113)⟩,⟨⟨Z509,Z3620,Z509,Z509⟩,⟨Z1205,Z5002,Z1205,Z1205⟩,⟨(R Z2051 u39 39),Z6698,(R Z2051 u39 39),(R Z2051 u39 39)⟩,(R u103 Z2821 103)⟩,⟨⟨Z607,Z3868,Z607,Z607⟩,⟨Z1382,(R Z5318 u20 20),Z1382,Z1382⟩,⟨(R Z2267 u60 60),Z7352,(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u126 (R u124 Z3291 124) 126),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z967,(R (R Z4773 u8 8) u72 72),Z967,Z967⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6022,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u49 Z2490 49),Z7723,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3491,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1127,(R (R Z4858 u8 8) u72 72),Z1127,Z1127⟩,⟨(R u99 Z1852 99),Z6406,(R u99 Z1852 99),(R u99 Z1852 99)⟩,(R u124 Z2668 124)⟩,⟨⟨Z541,Z3725,Z541,Z541⟩,⟨Z1245,(R Z5073 u20 20),Z1245,Z1245⟩,⟨(R u109 Z2116 109),Z6833,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2847⟩,⟨⟨(R u16 Z683 16),(R (R Z3998 u8 8) u72 72),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1408,(R Z5373 u20 20),Z1408,Z1408⟩,⟨(R u124 Z2288 124),Z7391,(R u124 Z2288 124),(R u124 Z2288 124)⟩,(R Z3022 u60 60)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R u124 Z3307 124),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1019,(R (R (R Z4793 u8 8) u20 20) u72 72),Z1019,Z1019⟩,⟨(R u93 Z1591 93),Z6098,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2515 113),Z7835,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3538,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1148,(R (R Z4890 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u34 Z1931 34),Z6486,(R u34 Z1931 34),(R u34 Z1931 34)⟩,Z2750⟩,⟨⟨Z562,Z3767,Z562,Z562⟩,⟨Z1309,Z5139,Z1309,Z1309⟩,⟨(R Z2184 u98 98),Z6981,(R Z2184 u98 98),(R Z2184 u98 98)⟩,Z2868⟩,⟨⟨(R Z772 u80 80),Z4213,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1442,Z5514,Z1442,Z1442⟩,⟨Z2329,Z7543,Z2329,Z2329⟩,(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u124 Z3103 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4739 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1477 29),Z5721,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2394 45),Z7617,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3355,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1040,(R (R Z4819 u8 8) u72 72),Z1040,Z1040⟩,⟨(R u34 Z1723 34),Z6210,(R u34 Z1723 34),(R u34 Z1723 34)⟩,(R Z2574 u98 98)⟩,⟨⟨Z496,Z3586,Z496,Z496⟩,⟨Z1187,(R Z4942 u20 20),Z1187,Z1187⟩,⟨(R u103 Z2013 103),Z6638,(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z2792⟩,⟨⟨(R u16 Z582 16),Z3847,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1359,Z5262,Z1359,Z1359⟩,⟨(R u99 Z2235 99),Z7315,(R u99 Z2235 99),(R u99 Z2235 99)⟩,(R u113 Z2927 113)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3242,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z927,(R (R Z4758 u8 8) u72 72),Z927,Z927⟩,⟨(R u29 Z1503 29),Z5962,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u16 Z2453 16),Z7671,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨Z292,Z3424,Z292,Z292⟩,⟨Z1109,(R (R Z4840 u8 8) u72 72),Z1109,Z1109⟩,⟨(R u34 Z1830 34),Z6358,(R u34 Z1830 34),(R u34 Z1830 34)⟩,(R u113 Z2616 113)⟩,⟨⟨Z513,Z3637,Z513,Z513⟩,⟨(R (R Z1224 u8 8) u20 20),Z5011,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R Z2056 u8 8),Z6756,(R Z2056 u8 8),(R Z2056 u8 8)⟩,(R u103 Z2829 103)⟩,⟨⟨(R Z614 u80 80),Z3882,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1389,(R Z5331 u20 20),Z1389,Z1389⟩,⟨Z2272,Z7373,Z2272,Z2272⟩,(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R u124 Z3295 124),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z971,(R (R Z4778 u8 8) u72 72),Z971,Z971⟩,⟨(R u29 Z1555 29),Z6038,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2495 49),Z7800,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z340,Z3498,Z340,Z340⟩,⟨Z1134,(R (R Z4863 u8 8) u72 72),Z1134,Z1134⟩,⟨Z1862,Z6430,Z1862,Z1862⟩,Z2673⟩,⟨⟨Z545,Z3732,Z545,Z545⟩,⟨(R Z1252 u72 72),(R Z5081 u20 20),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2136,Z6856,Z2136,Z2136⟩,Z2851⟩,⟨⟨Z715,(R (R Z4014 u8 8) u72 72),Z715,Z715⟩,⟨Z1412,(R Z5378 u20 20),Z1412,Z1412⟩,⟨(R u45 Z2312 45),Z7496,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u124 Z3028 124)⟩⟩,⟨⟨⟨Z176,Z3317,Z176,Z176⟩,⟨Z1023,(R (R Z4799 u8 8) u72 72),Z1023,Z1023⟩,⟨(R u93 Z1595 93),Z6122,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2522,Z7848,Z2522,Z2522⟩⟩,⟨⟨Z455,Z3547,Z455,Z455⟩,⟨Z1158,(R (R Z4900 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u34 Z1943 34),Z6506,(R u34 Z1943 34),(R u34 Z1943 34)⟩,Z2763⟩,⟨⟨(R u16 Z566 16),Z3795,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1322,Z5156,Z1322,Z1322⟩,⟨(R Z2188 u98 98),Z7021,(R Z2188 u98 98),(R Z2188 u98 98)⟩,Z2873⟩,⟨⟨(R u16 Z778 16),Z4314,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1447,Z5538,Z1447,Z1447⟩,⟨(R u45 Z2334 45),Z7548,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u124 Z3086 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u124 Z3091 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u16 Z787 16),Z4422,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1453,Z5604,Z1453,Z1453⟩,⟨(R u126 (R u109 Z2358 109) 126),Z7560,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z187,Z3323,Z187,Z187⟩,⟨Z1029,(R (R Z4804 u8 8) u72 72),Z1029,Z1029⟩,⟨(R u16 Z1625 16),Z6150,(R u16 Z1625 16),(R u16 Z1625 16)⟩,(R u49 (R u34 Z2528 34) 49)⟩,⟨⟨Z475,Z3566,Z475,Z475⟩,⟨Z1169,Z4912,Z1169,Z1169⟩,⟨(R Z1972 u98 98),Z6530,(R Z1972 u98 98),(R Z1972 u98 98)⟩,(R u126 Z2771 126)⟩,⟨⟨(R u16 Z571 16),Z3813,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1343,Z5238,Z1343,Z1343⟩,⟨(R Z2210 u35 35),Z7163,(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z2880⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u126 (R Z3205 u125 125) 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z901,(R (R Z4745 u8 8) u72 72),Z901,Z901⟩,⟨(R u93 Z1487 93),Z5754,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2411 109),Z7629,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z247,Z3380,Z247,Z247⟩,⟨(R u93 Z1076 93),(R (R Z4826 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u34 (R Z1737 u33 33) 34),Z6242,(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,(R u49 Z2586 49)⟩,⟨⟨Z501,Z3595,Z501,Z501⟩,⟨Z1196,(R Z4948 u20 20),Z1196,Z1196⟩,⟨(R u103 (R u99 Z2022 99) 103),Z6674,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,(R Z2812 u39 39)⟩,⟨⟨Z594,Z3853,Z594,Z594⟩,⟨Z1368,Z5281,Z1368,Z1368⟩,⟨Z2247,Z7336,Z2247,Z2247⟩,(R Z2942 u125 125)⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z3261 u125 125),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z934,(R (R Z4764 u8 8) u72 72),Z934,Z934⟩,⟨(R u93 Z1528 93),Z5986,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2478,Z7705,Z2478,Z2478⟩⟩,⟨⟨(R Z297 u72 72),Z3452,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1117,(R (R Z4848 u8 8) u72 72),Z1117,Z1117⟩,⟨Z1835,Z6378,Z1835,Z1835⟩,(R Z2651 u20 20)⟩,⟨⟨Z531,Z3696,Z531,Z531⟩,⟨Z1231,Z5061,Z1231,Z1231⟩,⟨(R u103 Z2062 103),Z6798,(R u103 Z2062 103),(R u103 Z2062 103)⟩,Z2835⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z3973 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1400,(R Z5352 u20 20),Z1400,Z1400⟩,⟨(R u124 Z2280 124),Z7382,(R u124 Z2280 124),(R u124 Z2280 124)⟩,(R u124 Z2988 124)⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3300,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z984,(R (R (R Z4785 u8 8) u20 20) u72 72),Z984,Z984⟩,⟨(R u29 Z1568 29),Z6070,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2506 113),Z7816,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3506,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1140,(R (R Z4871 u8 8) u72 72),Z1140,Z1140⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6450,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u113 Z2708 113)⟩,⟨⟨Z551,Z3756,Z551,Z551⟩,⟨(R u93 Z1281 93),Z5103,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2152,Z6868,Z2152,Z2152⟩,Z2857⟩,⟨⟨Z722,(R Z4058 u20 20),Z722,Z722⟩,⟨Z1425,Z5422,Z1425,Z1425⟩,⟨(R u109 Z2318 109),Z7511,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 Z3095 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u16 Z796 16),Z4654,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u124 Z1457 124),Z5649,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2362 109),Z7573,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z191,Z3333,Z191,Z191⟩,⟨Z1033,(R (R Z4809 u8 8) u72 72),Z1033,Z1033⟩,⟨Z1650,Z6170,Z1650,Z1650⟩,(R u49 (R u34 Z2532 34) 49)⟩,⟨⟨Z483,Z3574,Z483,Z483⟩,⟨Z1177,Z4925,Z1177,Z1177⟩,⟨(R Z1976 u98 98),Z6610,(R Z1976 u98 98),(R Z1976 u98 98)⟩,(R u126 Z2775 126)⟩,⟨⟨Z575,Z3822,Z575,Z575⟩,⟨Z1349,Z5248,Z1349,Z1349⟩,⟨(R u99 Z2220 99),Z7207,(R u99 Z2220 99),(R u99 Z2220 99)⟩,Z2885⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u126 (R Z3209 u125 125) 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z920,(R (R Z4751 u8 8) u72 72),Z920,Z920⟩,⟨(R u93 Z1493 93),Z5807,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2421 109),Z7639,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z269 u8 8),Z3405,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1091,(R (R Z4831 u8 8) u72 72),Z1091,Z1091⟩,⟨(R u99 Z1800 99),Z6270,(R u99 Z1800 99),(R u99 Z1800 99)⟩,(R u113 Z2603 113)⟩,⟨⟨Z506,Z3615,Z506,Z506⟩,⟨Z1200,Z4981,Z1200,Z1200⟩,⟨Z2042,Z6683,Z2042,Z2042⟩,Z2818⟩,⟨⟨Z601,Z3857,Z601,Z601⟩,⟨Z1375,Z5309,Z1375,Z1375⟩,⟨Z2260,Z7345,Z2260,Z2260⟩,(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3273,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z959 u20 20),(R (R Z4770 u8 8) u72 72),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1532 93),Z6010,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2485 u80 80),Z7713,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z314,Z3471,Z314,Z314⟩,⟨Z1121,(R (R Z4853 u8 8) u72 72),Z1121,Z1121⟩,⟨(R u99 Z1849 99),Z6394,(R u99 Z1849 99),(R u99 Z1849 99)⟩,(R u124 Z2659 124)⟩,⟨⟨Z536,Z3719,Z536,Z536⟩,⟨Z1238,Z5066,Z1238,Z1238⟩,⟨(R u45 Z2084 45),Z6805,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2844⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z3986 u8 8) u20 20) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1404,(R Z5362 u20 20),Z1404,Z1404⟩,⟨(R u124 Z2284 124),Z7388,(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3018⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R u126 Z3304 126),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1016,(R (R (R Z4789 u8 8) u20 20) u72 72),Z1016,Z1016⟩,⟨(R u93 Z1582 93),Z6086,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2511 113),Z7827,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3531,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1145,(R (R Z4885 u8 8) u72 72),Z1145,Z1145⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6474,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u113 Z2720 113)⟩,⟨⟨Z559,Z3762,Z559,Z559⟩,⟨(R u93 Z1293 93),Z5126,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2175,Z6878,Z2175,Z2175⟩,Z2864⟩,⟨⟨Z741,(R Z4126 u20 20),Z741,Z741⟩,⟨(R (R Z1438 u20 20) u60 60),Z5466,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u109 Z2324 109),Z7540,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 Z3100 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u16 (R Z803 u8 8) 16),(R (R Z4736 u8 8) u72 72),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u29 Z1470 29),Z5712,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2383 45),Z7611,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3351,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1037,(R (R Z4815 u8 8) u72 72),Z1037,Z1037⟩,⟨(R Z1656 u80 80),Z6190,(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u113 Z2553 113)⟩,⟨⟨Z489,Z3581,Z489,Z489⟩,⟨Z1183,Z4930,Z1183,Z1183⟩,⟨(R u103 (R u99 Z2008 99) 103),Z6626,(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,(R u126 Z2780 126)⟩,⟨⟨Z579,Z3829,Z579,Z579⟩,⟨Z1356,Z5258,Z1356,Z1356⟩,⟨(R u99 Z2230 99),Z7308,(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z2891⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3234,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z924,(R (R Z4755 u8 8) u72 72),Z924,Z924⟩,⟨Z1500,Z5935,Z1500,Z1500⟩,⟨Z2435,Z7668,Z2435,Z2435⟩⟩,⟨⟨Z283,Z3418,Z283,Z283⟩,⟨Z1105,(R (R Z4837 u8 8) u72 72),Z1105,Z1105⟩,⟨(R u99 (R Z1815 u97 97) 99),Z6289,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,(R u113 (R u99 Z2613 99) 113)⟩,⟨⟨Z510,Z3632,Z510,Z510⟩,⟨Z1210,Z5003,Z1210,Z1210⟩,⟨(R (R Z2052 u8 8) u39 39),Z6710,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,(R u103 Z2823 103)⟩,⟨⟨Z611,Z3875,Z611,Z611⟩,⟨Z1383,(R Z5320 u20 20),Z1383,Z1383⟩,⟨(R Z2268 u60 60),Z7370,(R Z2268 u60 60),(R Z2268 u60 60)⟩,(R u124 Z2975 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u126 Z3292 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z968,(R (R Z4774 u8 8) u72 72),Z968,Z968⟩,⟨(R u126 (R u93 Z1536 93) 126),Z6026,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u49 Z2491 49),Z7725,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z3493,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨Z1131,(R (R Z4859 u8 8) u72 72),Z1131,Z1131⟩,⟨(R u99 Z1853 99),Z6418,(R u99 Z1853 99),(R u99 Z1853 99)⟩,(R u124 Z2669 124)⟩,⟨⟨Z542,Z3726,Z542,Z542⟩,⟨(R Z1248 u72 72),(R Z5076 u20 20),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u109 Z2121 109),Z6834,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2848⟩,⟨⟨(R u16 Z684 16),(R (R Z4002 u8 8) u72 72),(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1409,(R Z5375 u20 20),Z1409,Z1409⟩,⟨(R u45 Z2297 45),Z7394,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R Z3023 u60 60)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(R u124 Z3308 124),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1020,(R (R (R Z4794 u8 8) u20 20) u72 72),Z1020,Z1020⟩,⟨(R u93 Z1592 93),Z6106,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2517 113),Z7844,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3540,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1149,(R (R Z4893 u8 8) u72 72),Z1149,Z1149⟩,⟨(R u34 Z1935 34),Z6489,(R u34 Z1935 34),(R u34 Z1935 34)⟩,Z2757⟩,⟨⟨Z563,Z3774,Z563,Z563⟩,⟨Z1315,Z5144,Z1315,Z1315⟩,⟨Z2185,Z6991,Z2185,Z2185⟩,Z2869⟩,⟨⟨(R Z773 u80 80),(R Z4254 u20 20),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u124 Z1443 124),Z5521,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2330 45),Z7544,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u124 Z3104 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4740 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1483 29),Z5724,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2395 45),Z7623,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3357,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1041,(R (R Z4820 u8 8) u72 72),Z1041,Z1041⟩,⟨(R u34 (R Z1733 u33 33) 34),Z6214,(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,Z2575⟩,⟨⟨Z497,Z3589,Z497,Z497⟩,⟨Z1190,(R Z4943 u20 20),Z1190,Z1190⟩,⟨(R u103 (R u99 Z2015 99) 103),Z6650,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,Z2796⟩,⟨⟨(R u16 Z583 16),Z3848,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1360,Z5264,Z1360,Z1360⟩,⟨Z2238,Z7318,Z2238,Z2238⟩,(R u113 Z2928 113)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3246,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z930,(R (R Z4759 u8 8) u72 72),Z930,Z930⟩,⟨(R u29 Z1505 29),Z5966,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u16 Z2454 16),Z7672,(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨Z293,Z3427,Z293,Z293⟩,⟨Z1111,(R (R Z4842 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u34 Z1831 34),Z6369,(R u34 Z1831 34),(R u34 Z1831 34)⟩,(R u113 (R u99 Z2617 99) 113)⟩,⟨⟨Z518,Z3639,Z518,Z518⟩,⟨(R (R Z1226 u8 8) u20 20),Z5012,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u103 Z2057 103),Z6758,(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u103 Z2830 103)⟩,⟨⟨(R Z616 u80 80),Z3883,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1391,(R Z5335 u20 20),Z1391,Z1391⟩,⟨(R u124 Z2274 124),Z7375,(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u126 (R u124 Z2984 124) 126)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u124 Z3296 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z972,(R (R Z4779 u8 8) u72 72),Z972,Z972⟩,⟨(R u29 Z1557 29),Z6046,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2496 49),Z7802,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3500,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1135,(R (R Z4864 u8 8) u72 72),Z1135,Z1135⟩,⟨Z1863,Z6434,Z1863,Z1863⟩,(R u124 Z2674 124)⟩,⟨⟨Z546,Z3735,Z546,Z546⟩,⟨(R Z1253 u72 72),(R Z5083 u20 20),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u34 Z2138 34),Z6860,(R u34 Z2138 34),(R u34 Z2138 34)⟩,Z2853⟩,⟨⟨(R Z718 u80 80),(R (R Z4030 u8 8) u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1413,(R Z5383 u20 20),Z1413,Z1413⟩,⟨(R u109 Z2313 109),Z7500,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u124 Z3029 124)⟩⟩,⟨⟨⟨Z177,Z3318,Z177,Z177⟩,⟨Z1024,(R (R Z4800 u8 8) u72 72),Z1024,Z1024⟩,⟨Z1604,Z6126,Z1604,Z1604⟩,(R u49 Z2523 49)⟩,⟨⟨Z459,Z3548,Z459,Z459⟩,⟨Z1160,Z4904,Z1160,Z1160⟩,⟨Z1948,Z6510,Z1948,Z1948⟩,Z2764⟩,⟨⟨Z567,Z3797,Z567,Z567⟩,⟨Z1323,(R Z5203 u20 20),Z1323,Z1323⟩,⟨Z2189,Z7027,Z2189,Z2189⟩,Z2875⟩,⟨⟨(R u16 Z780 16),Z4334,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u124 Z1448 124),Z5542,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u45 Z2336 45),Z7551,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u124 Z3087 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32619 ok32619)
