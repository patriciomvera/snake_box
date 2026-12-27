import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1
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
private def s34813 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178765) (lf 7231871356900223533078) (lf 57349)) (node (lf 1297089471254331416) (lf 6346382606463792283672) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 4362592311) (lf 8265006131814288850990) (lf 4362592311) (lf 4362592311)) (node (lf 8657838161) (lf 1153012774474874918) (lf 8657838161) (lf 8657838161))) (node (node (lf 7305658333200028598407) (lf 3211591) (lf 8560172045895129923620) (lf 7305658333200028598407)) (node (lf 59926403915789) (lf 9371810764144247308312) (lf 59926403915789) (lf 59926403915789)) (node (lf 98531217821732469624815622) (lf 8855337980866691924032) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 138005084799056) (lf 16577781959) (lf 16577781959))) (node (node (lf 11879424137) (lf 3187075) (lf 9445561724836340236336) (lf 11879424137)) (node (lf 11879702701) (lf 7896026204447548293148) (lf 11879702701) (lf 11879702701)) (node (lf 16040648847) (lf 85221278613512) (lf 16040648847) (lf 16040648847)) (node (lf 62129722499121) (lf 7231952413996934955016) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 118208171532423) (lf 918823944785068062) (lf 1153051255569743952) (lf 118208171532423)) (node (lf 9076653869361651925142) (lf 105563719991326) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761433) (lf 1130537656821645332) (lf 1761433) (lf 1761433)) (node (lf 17248985321) (lf 8707601871202370748430) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 1597575) (lf 3490077) (lf 9445561710542689075222) (lf 1597575)) (node (lf 810742502000967812) (lf 6715326495137909162008) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 17114325175) (lf 123156980039726) (lf 17114325175) (lf 17114325175)) (node (lf 1876163) (lf 1098975076504469552) (lf 1876163) (lf 1876163))) (node (node (lf 11476770955) (lf 3424597) (lf 1153011673150914596) (lf 11476770955)) (node (lf 130303739076749) (lf 117657945423896) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535120437257) (lf 8855446067257749012544) (lf 44535120437257) (lf 44535120437257)) (node (lf 9224444023324234301610) (lf 6051162634893771505672) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 29139004497941) (lf 878288798956634136) (lf 9076861030542101807152) (lf 29139004497941)) (node (lf 16308920467) (lf 8265060165114212745244) (lf 16308920467) (lf 16308920467)) (node (lf 12396716473473078755400) (lf 698140415009931276) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 141303419347121) (lf 9076689871766028861448) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1677893641) (lf 954870335063883822) (lf 1677893641) (lf 1677893641)) (node (lf 106115288719541) (lf 9371909846634584522782) (lf 106115288719541) (lf 106115288719541)) (node (lf 1007691) (lf 747687700647411739) (lf 1007691) (lf 1007691)) (node (lf 115457138711704186634747998) (lf 6493992585651732906004) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 9463472261) (lf 3359023) (lf 9076861016248450646038) (lf 9463472261)) (node (lf 2617548809) (lf 94568200896536) (lf 2617548809) (lf 2617548809)) (node (lf 141300197728441) (lf 7527172400960118521908) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315693637) (lf 1098979474550980664) (lf 7315693637) (lf 7315693637))) (node (node (lf 10537246853) (lf 3195235) (lf 9076590809066900946982) (lf 10537246853)) (node (lf 91277957880799342247591950) (lf 8855148809891132719132) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1044945627757707400) (lf 123158993305676) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1080994218401956012) (lf 6124994647185017716744) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 117110136348821) (lf 13087473688) (lf 1153022668267192376) (lf 117110136348821)) (node (lf 134702591025301) (lf 7084324430306089467934) (lf 134702591025301) (lf 134702591025301)) (node (lf 16443416773) (lf 1130533258238197772) (lf 16443416773) (lf 16443416773)) (node (lf 16443662517) (lf 6789077436038792790028) (lf 16443662517) (lf 16443662517))) (node (node (lf 253979) (lf 918841539252813888) (lf 253979) (lf 253979)) (node (lf 94905178124558540946620442) (lf 7822284272944942678060) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 9224371956932425629850) (lf 1044925283906158628) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 70927023611969) (lf 7231952420594004721684) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1543626759) (lf 3473723) (lf 8560081973902582349860) (lf 1543626759)) (node (lf 7046832137) (lf 8855247886883911794712) (lf 7046832137) (lf 7046832137)) (node (lf 46734412161093) (lf 105565330604086) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449944167) (lf 1153059506470518852) (lf 7449944167) (lf 7449944167))) (node (node (lf 1215997190170861574) (lf 3375473) (lf 1153012772662542374) (lf 1215997190170861574)) (node (lf 8781442908838841073806) (lf 7822203199355556839452) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827939109294114947084) (lf 698136016694919176) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114718383) (lf 8781388844198808289288) (lf 17114718383) (lf 17114718383))) (node (node (lf 84022336846697872777953286) (lf 1008895937198424092) (lf 8707908145663846449220) (lf 84022336846697872777953286)) (node (lf 93696104730989123407855638) (lf 8264952079822667284510) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14967038151) (lf 698140415546802196) (lf 14967038151) (lf 14967038151)) (node (lf 17114783927) (lf 6789194529629104635916) (lf 17114783927) (lf 17114783927))) (node (node (lf 86441664369572064459407374) (lf 13691805772) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9224227824150015983770) (lf 123156845821996) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510338135) (lf 1130504672680280102) (lf 6510338135) (lf 6510338135)) (node (lf 3195139) (lf 9076861015148939018260) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 286727) (lf 3162383) (lf 6789194535126662774806) (lf 286727)) (node (lf 319523) (lf 7084252369413516525592) (lf 319523) (lf 319523)) (node (lf 4228309039) (lf 7896107279136445759534) (lf 4228309039) (lf 4228309039)) (node (lf 140752589668572) (lf 882802294390292528) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 10268778631) (lf 3342663) (lf 9445615761434799013924) (lf 10268778631)) (node (lf 90673421238059478307651596) (lf 8265042148516679974936) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15503909063) (lf 8265060184905422045248) (lf 15503909063) (lf 15503909063)) (node (lf 7584161865) (lf 1130533264412213352) (lf 7584161865) (lf 7584161865))) (node (node (lf 11812323468) (lf 3383707) (lf 9445615768031868780592) (lf 11812323468)) (node (lf 12953460909) (lf 7379562406379015110684) (lf 12953460909) (lf 12953460909)) (node (lf 130856783528078) (lf 1062934733338279944) (lf 130856783528078) (lf 130856783528078)) (node (lf 111225898279995991999184944) (lf 8707691939896383438856) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 7895918115861830975622) (lf 1080971123556745246) (lf 9445795942803289505896) (lf 7895918115861830975622)) (node (lf 1515577) (lf 8265042151815214858270) (lf 1515577) (lf 1515577)) (node (lf 1745049) (lf 792716001010737174) (lf 1745049) (lf 1745049)) (node (lf 2007225) (lf 6789194530728616263694) (lf 2007225) (lf 2007225)))) (node (node (node (lf 1335443) (lf 3178785) (lf 8707745990788493377558) (lf 1335443)) (node (lf 8412526040113556504708) (lf 7895918115857467949080) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9371810785588483047582) (lf 7084369478396991160372) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1892547) (lf 1153059505128341552) (lf 1892547) (lf 1892547))) (node (node (lf 1155085) (lf 3424599) (lf 9076843009546522525732) (lf 1155085)) (node (lf 8707655931444491223180) (lf 9372026936926361485336) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12101532526851584983048) (lf 139650862661696) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 13429734148749317144620) (lf 8559928836122088685576) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 86321931657363) (lf 810737553325326360) (lf 9445840948013237714992) (lf 86321931657363)) (node (lf 64324987412517) (lf 7896161312436369653788) (lf 64324987412517) (lf 64324987412517)) (node (lf 14295916691) (lf 1130494775330652172) (lf 14295916691) (lf 14295916691)) (node (lf 1085498367919587504) (lf 1107960283043332104) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 84122774184073) (lf 864790095440904244) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526455) (lf 131951999451166) (lf 12953526455) (lf 12953526455)) (node (lf 1810635) (lf 792723697592205339) (lf 1810635) (lf 1810635)) (node (lf 115457101795695841518534718) (lf 738671708118220820) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 10000375941) (lf 3375413) (lf 7231871364596804927524) (lf 10000375941)) (node (lf 7046832167) (lf 7084333434206809341976) (lf 7046832167) (lf 7046832167)) (node (lf 9445602264933595545776) (lf 8855355988668131672116) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15906709733) (lf 891820488761327684) (lf 15906709733) (lf 15906709733))) (node (node (lf 13758603405) (lf 3228009) (lf 8707691956389057855526) (lf 13758603405)) (node (lf 131403519221931) (lf 6715389547731715719196) (lf 131403519221931) (lf 131403519221931)) (node (lf 13758980235) (lf 131955623329876) (lf 13758980235) (lf 13758980235)) (node (lf 69826572574767) (lf 675614716265152520) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7822230218758660702340) (lf 774708756574732316) (lf 8781713129760258621496) (lf 7822230218758660702340)) (node (lf 9002839869819446395028) (lf 94568603549726) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470204565) (lf 698140415144149006) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 6125057699778824273932) (lf 2023543) (lf 2023543))) (node (node (lf 1269899) (lf 1080969474624847936) (lf 1269899) (lf 1269899)) (node (lf 1548443) (lf 7527172396562072010796) (lf 1548443) (lf 1548443)) (node (lf 6510321693) (lf 1130533259848810532) (lf 6510321693) (lf 6510321693)) (node (lf 17249067249) (lf 8707691946493453205524) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 4764917767) (lf 3375425) (lf 9076590807967389319204) (lf 4764917767)) (node (lf 1400875) (lf 7379517368183718068248) (lf 1400875) (lf 1400875)) (node (lf 112713432342661) (lf 109963377180726) (lf 112713432342661) (lf 112713432342661)) (node (lf 7986864231) (lf 1062958374113345606) (lf 7986864231) (lf 7986864231))) (node (node (lf 10671480967) (lf 3195253) (lf 9445777892120896274470) (lf 10671480967)) (node (lf 1450033) (lf 95667980976156) (lf 1450033) (lf 1450033)) (node (lf 121509793800333) (lf 738675560167014408) (lf 121509793800333) (lf 121509793800333)) (node (lf 70926084202605) (lf 8560036922513145774088) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 87421443301523) (lf 13087506460) (lf 1062958370958999622) (lf 87421443301523)) (node (lf 101717107957927) (lf 7084369466302363254814) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804653068487) (lf 792718756500865044) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204310323383) (lf 9445777877827245113356) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 999903581552459918) (lf 14228676692) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362575901) (lf 8264952088618760306734) (lf 4362575901) (lf 4362575901)) (node (lf 6376054815) (lf 1130512369261789222) (lf 6376054815) (lf 6376054815)) (node (lf 3318163) (lf 6789140491931134230550) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3326223) (lf 9076590800270807924758) (lf 1106053)) (node (lf 1466531) (lf 7895909108658213191704) (lf 1466531) (lf 1466531)) (node (lf 8523341871) (lf 9371846805035894243374) (lf 8523341871) (lf 8523341871)) (node (lf 843811) (lf 96767425773616) (lf 843811) (lf 843811))) (node (node (lf 13490004101) (lf 3490125) (lf 9002902910864219226148) (lf 13490004101)) (node (lf 130304007577771) (lf 7822338305145354944536) (lf 130304007577771) (lf 130304007577771)) (node (lf 1646665) (lf 7896161332227578953792) (lf 1646665) (lf 1646665)) (node (lf 16175145189) (lf 1130538761970434152) (lf 16175145189) (lf 16175145189))) (node (node (lf 1543675923) (lf 3506559) (lf 1044931877553176624) (lf 1543675923)) (node (lf 1080969475564880044) (lf 8265006121918684200988) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 62127843418185) (lf 1098963530357309448) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192107241) (lf 882780299124572168) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7896026205551422750854) (lf 783720904101576748) (lf 9076897092324469669996) (lf 7896026205551422750854)) (node (lf 4362543159) (lf 7896125284738862252062) (lf 4362543159) (lf 4362543159)) (node (lf 1646745) (lf 1130511268676403222) (lf 1646745) (lf 1646745)) (node (lf 1908921) (lf 9445795893325266255886) (lf 1908921) (lf 1908921)))) (node (node (node (lf 872488965) (lf 3260711) (lf 9445624760937472376854) (lf 872488965)) (node (lf 100617059360903) (lf 6420241640352802766872) (lf 100617059360903) (lf 100617059360903)) (node (lf 70922862534705) (lf 100067638165556) (lf 70922862534705) (lf 70922862534705)) (node (lf 1925283) (lf 1130512370469748792) (lf 1925283) (lf 1925283))) (node (node (lf 9887797112474035109892) (lf 3318163) (lf 9445795905419894161444) (lf 9887797112474035109892)) (node (lf 1433647) (lf 6641539521041959993372) (lf 1433647) (lf 1433647)) (node (lf 110514274869385) (lf 8855446071655795523656) (lf 110514274869385) (lf 110514274869385)) (node (lf 130307900154029) (lf 6124985639985762959368) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 117108525670547) (lf 918823944382414872) (lf 8707746009480191049784) (lf 117108525670547)) (node (lf 64324987297813) (lf 9371900838335818137628) (lf 64324987297813) (lf 64324987297813)) (node (lf 8929188018558074372242) (lf 1130511268005314572) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986913395) (lf 9076842994153359736840) (lf 7986913395) (lf 7986913395))) (node (node (lf 10268893321) (lf 12080930868) (lf 10268893321) (lf 10268893321)) (node (lf 12416622745) (lf 7822203208151649861676) (lf 12416622745) (lf 12416622745)) (node (lf 1827019) (lf 828752495148040219) (lf 1827019) (lf 1827019)) (node (lf 9445881521099734106334) (lf 6789149498030877360148) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 13221666949) (lf 3424567) (lf 8707610890496253411364) (lf 13221666949)) (node (lf 3825606693) (lf 95667712540696) (lf 3825606693) (lf 3825606693)) (node (lf 1153027620096901296) (lf 9371954894725486215220) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16443613413) (lf 1044942876092203076) (lf 16443613413) (lf 16443613413))) (node (node (lf 112711552835717) (lf 3244397) (lf 882796791798988838) (lf 112711552835717)) (node (lf 131404458762415) (lf 7895981168451274506268) (lf 131404458762415) (lf 131404458762415)) (node (lf 44535388921925) (lf 131955757547606) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203907735783) (lf 9076473698983914684424) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 47830433718291) (lf 819744752848519196) (lf 8560181070686570725444) (lf 47830433718291)) (node (lf 65424767508531) (lf 7895990176750040891422) (lf 65424767508531) (lf 65424767508531)) (node (lf 52232641372183) (lf 1130511268139532302) (lf 52232641372183) (lf 52232641372183)) (node (lf 13798732086116386258998) (lf 7305649320498383061004) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 103914386137229) (lf 918844286085726280) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564827) (lf 9371846803936382615596) (lf 1564827) (lf 1564827)) (node (lf 15101305045) (lf 1107975676205760539) (lf 15101305045) (lf 15101305045)) (node (lf 141304358772929) (lf 882786896194338836) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 11208302727) (lf 3522881) (lf 828752496758816804) (lf 11208302727)) (node (lf 15772000427) (lf 100065759117336) (lf 15772000427) (lf 15772000427)) (node (lf 8412634141899923931268) (lf 8265105215404137693238) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6912794663) (lf 1130538759688732742) (lf 6912794663) (lf 6912794663))) (node (node (lf 1302671) (lf 3162487) (lf 9445831935316424818726) (lf 1302671)) (node (lf 4362477615) (lf 7527082315773431414812) (lf 4362477615) (lf 4362477615)) (node (lf 990904631520952460) (lf 792718755695558664) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856913489) (lf 9445480638052814864392) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 100615985504407) (lf 878297595452440606) (lf 9445777909713082318918) (lf 100615985504407)) (node (lf 135802102669479) (lf 8855256897381701435422) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430150857) (lf 1130511268542185492) (lf 14430150857) (lf 14430150857)) (node (lf 16577896681) (lf 6789077437138304417806) (lf 16577896681) (lf 16577896681))) (node (node (lf 6509813789) (lf 1080987068958376032) (lf 6509813789) (lf 6509813789)) (node (lf 12953559221) (lf 7822239238048180518958) (lf 12953559221) (lf 12953559221)) (node (lf 15101321375) (lf 1130531060959739942) (lf 15101321375) (lf 15101321375)) (node (lf 3482023) (lf 8560027923010472411158) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597573) (lf 3326231) (lf 828744800177422358) (lf 1597573)) (node (lf 99517413499013) (lf 9371648634557661675544) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575583) (lf 9371900848231422787630) (lf 12953575583) (lf 12953575583)) (node (lf 106994141370981130044981282) (lf 1062946279485440048) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1138699) (lf 3293521) (lf 1062939679261327396) (lf 1138699)) (node (lf 103915728511117) (lf 116558433779736) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729796874311) (lf 8265105220901695832128) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449976939) (lf 1099008061853302892) (lf 7449976939) (lf 7449976939))) (node (node (lf 12013723795) (lf 131954482479139) (lf 8707908134668730171440) (lf 12013723795)) (node (lf 12148170899) (lf 7527172387765978988572) (lf 12148170899) (lf 12148170899)) (node (lf 1513262256791060552) (lf 1153006725885853704) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 132507192074417) (lf 9445615746041636225032) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 31337759301653) (lf 1008900885470511148) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953542169) (lf 116558836432926) (lf 35737953542169) (lf 35737953542169)) (node (lf 778315) (lf 1130531059885998102) (lf 778315) (lf 778315)) (node (lf 2056435) (lf 675621313334919188) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1409392645) (lf 3375405) (lf 8707908120375079010326) (lf 1409392645)) (node (lf 1035927981061849222) (lf 7379472332187444281368) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 106115691389105) (lf 8265006135112823734324) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876069) (lf 1130531062167699512) (lf 1876069) (lf 1876069))) (node (node (lf 11610988683) (lf 3490145) (lf 792724799251415078) (lf 11610988683)) (node (lf 61026049810447) (lf 7526983236581629083676) (lf 61026049810447) (lf 61026049810447)) (node (lf 15638012101) (lf 139651399532616) (lf 15638012101) (lf 15638012101)) (node (lf 130307497500845) (lf 666607517010395144) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 99516071190661) (lf 1008895936929988632) (lf 9445624779629170049080) (lf 99516071190661)) (node (lf 103916265447589) (lf 9371954881531346681884) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308438262509879364) (lf 137998105182220) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2007157) (lf 9445795890026731372552) (lf 2007157) (lf 2007157))) (node (node (lf 12416393365) (lf 12215148598) (lf 12416393365) (lf 12416393365)) (node (lf 499755) (lf 98967589650476) (lf 499755) (lf 499755)) (node (lf 2056403) (lf 891802896575283236) (lf 2056403) (lf 2056403)) (node (lf 9408965512754617893054) (lf 7231916391796985692180) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1006706695) (lf 3277113) (lf 6789194542823244169252) (lf 1006706695)) (node (lf 7046897701) (lf 7379508360984463310872) (lf 7046897701) (lf 7046897701)) (node (lf 1630403) (lf 7527136373262611120182) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 1071964473856475204) (lf 16443547813) (lf 16443547813))) (node (node (lf 25840603750411) (lf 3244399) (lf 8560181054193896308774) (lf 25840603750411)) (node (lf 131404458746023) (lf 9371720694350722990108) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928820162573) (lf 139653010145376) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175194287) (lf 6789140484234552836104) (lf 16175194287) (lf 16175194287))) (node (node (lf 47832447000599) (lf 918841536836894748) (lf 1044942872669454404) (lf 47832447000599)) (node (lf 65424633258023) (lf 7379508364282998194206) (lf 65424633258023) (lf 65424633258023)) (node (lf 12618104422856248573974) (lf 1044920335231418382) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577880279) (lf 9076536751577721241612) (lf 16577880279) (lf 16577880279))) (node (node (lf 990895282651873420) (lf 1008918477656555596) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 2056371) (lf 116559775957036) (lf 2056371) (lf 2056371)) (node (lf 14832803997) (lf 792724804284579878) (lf 14832803997) (lf 14832803997)) (node (lf 141303419248833) (lf 8560181044298291658772) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 13355835527) (lf 3227973) (lf 9076626836764408348708) (lf 13355835527)) (node (lf 1417261) (lf 7896071238244798824472) (lf 1417261) (lf 1417261)) (node (lf 47833655336967) (lf 9371954895824997842998) (lf 47833655336967) (lf 47833655336967)) (node (lf 15638257831) (lf 129752774836304) (lf 15638257831) (lf 15638257831))) (node (node (lf 11745353871) (lf 3277175) (lf 8707691961886615994416) (lf 11745353871)) (node (lf 7583703085) (lf 7084369465202851627036) (lf 7583703085) (lf 7583703085)) (node (lf 1062970472097415308) (lf 882790748243132424) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 70926084186217) (lf 792708306576998408) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 100615985488019) (lf 878307491057238046) (lf 1108013059601662032) (lf 100615985488019)) (node (lf 105015642742935) (lf 7527136360068471586846) (lf 105015642742935) (lf 105015642742935)) (node (lf 1843415) (lf 1044920335634071572) (lf 1843415) (lf 1843415)) (node (lf 17249001657) (lf 7231862345302922264590) (lf 17249001657) (lf 17249001657))) (node (node (lf 4362313753) (lf 16107724912) (lf 4362313753) (lf 4362313753)) (node (lf 12685058205) (lf 7379562416274619760686) (lf 12685058205) (lf 12685058205)) (node (lf 2089183) (lf 1130534359494672422) (lf 2089183) (lf 2089183)) (node (lf 3211529) (lf 9076536757075279380502) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 90117) (lf 3195149) (lf 747680006884605974) (lf 90117)) (node (lf 1297089473536049176) (lf 6420169582758764707864) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 4362592303) (lf 105564793733166) (lf 4362592303) (lf 4362592303)) (node (lf 12987084341976450695248) (lf 1153059504457252902) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 1122313) (lf 3227975) (lf 8781532974780047196196) (lf 1122313)) (node (lf 90671650296583557193433100) (lf 7527172385566955733016) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12027736550504384708614) (lf 109964048269376) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781927) (lf 138005219033168) (lf 16577781927) (lf 16577781927))) (node (node (lf 96766553849992) (lf 3219847) (lf 7305793455477668479024) (lf 96766553849992)) (node (lf 12953460911) (lf 8264961085922410414108) (lf 12953460911) (lf 12953460911)) (node (lf 130856783528134) (lf 137997836746760) (lf 130856783528134) (lf 130856783528134)) (node (lf 70926084153425) (lf 7305739390291907379208) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 118209782210711) (lf 918841536971112478) (lf 1153052355081388112) (lf 118209782210711)) (node (lf 9076626847213796245654) (lf 9371810767442782191646) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843413) (lf 738675561106538518) (lf 1843413) (lf 1843413)) (node (lf 2105589) (lf 9002749776382260445198) (lf 2105589) (lf 2105589)))) (node (node (node (lf 1204363) (lf 3359007) (lf 7305793441184017317910) (lf 1204363)) (node (lf 1026919682631049378) (lf 7084261376612771282968) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12819226783) (lf 9371954891426951331886) (lf 12819226783) (lf 12819226783)) (node (lf 1876131) (lf 1107982275759226928) (lf 1876131) (lf 1876131))) (node (node (lf 13624254603) (lf 3473749) (lf 8707908128071660404772) (lf 13624254603)) (node (lf 130304812884109) (lf 9371909843336049639448) (lf 130304812884109) (lf 130304812884109)) (node (lf 57729259970569) (lf 123158187999296) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 9445363544462503018504) (lf 1941613) (lf 1941613))) (node (node (lf 46731190542357) (lf 774708756306296856) (lf 9445795912016963928112) (lf 46731190542357)) (node (lf 8929043885775664726162) (lf 8855355975473992138780) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5839167571) (lf 738675560435449868) (lf 5839167571) (lf 5839167571)) (node (lf 141303419314353) (lf 9445624753240890982408) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 3825410069) (lf 1008901984982138926) (lf 3825410069) (lf 3825410069)) (node (lf 101717107974297) (lf 8855446048566051340318) (lf 101717107974297) (lf 101717107974297)) (node (lf 104576584825608356753915930) (lf 747687708499165220) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 115457138711704186634747966) (lf 6789140490831622602772) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 10000343173) (lf 3408175) (lf 9445795897723312766998) (lf 10000343173)) (node (lf 7046750245) (lf 9371720692151699734552) (lf 7046750245) (lf 7046750245)) (node (lf 141300197728433) (lf 7896107282434980642868) (lf 141300197728433) (lf 141300197728433)) (node (lf 7315693605) (lf 1130537659237564472) (lf 7315693605) (lf 7315693605))) (node (node (lf 11610988677) (lf 3260771) (lf 9445525690541763067942) (lf 11610988677)) (node (lf 91277957943850287122169870) (lf 86871887822876) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1663051) (lf 131955086458956) (lf 1663051) (lf 1663051)) (node (lf 1067481769849749676) (lf 6789077433839769534472) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 6641530511650192507012) (lf 1143997876691820568) (lf 8707908139066776682552) (lf 6641530511650192507012)) (node (lf 6936804533563976614036) (lf 7895981169550786134046) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295802005) (lf 1071941932861472780) (lf 14295802005) (lf 14295802005)) (node (lf 16443547829) (lf 7231799293808627335180) (lf 16443547829) (lf 16443547829))) (node (node (lf 1286299) (lf 954868685058244672) (lf 1286299) (lf 1286299)) (node (lf 1564861) (lf 7896071249239915102252) (lf 1564861) (lf 1564861)) (node (lf 1810525) (lf 1130531060825522212) (lf 1810525) (lf 1810525)) (node (lf 70926084087873) (lf 7305739396888977145876) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 2617368583) (lf 3506491) (lf 8707655926492527198244) (lf 2617368583)) (node (lf 7046897673) (lf 98966247473176) (lf 7046897673) (lf 7046897673)) (node (lf 97926681079912863791333380) (lf 9371810780636921724982) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986815079) (lf 138001997496390) (lf 7986815079) (lf 7986815079))) (node (node (lf 10671480971) (lf 3457393) (lf 8707908129171172032550) (lf 10671480971)) (node (lf 8781505959783715651726) (lf 7895990175650529263644) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827939107644646129676) (lf 1130481580922486792) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9372026984762366017710) (lf 9445471630853560107016) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 84023517438318590189256710) (lf 1008913529384468508) (lf 9445777908613570691140) (lf 84023517438318590189256710)) (node (lf 93696104703966975552176150) (lf 8855247890182446678046) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16577650887) (lf 738675560972320788) (lf 16577650887) (lf 16577650887)) (node (lf 16577781943) (lf 9445561705045130936332) (lf 16577781943) (lf 16577781943))) (node (node (lf 855771350710796430) (lf 1144026466477916236) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1548349) (lf 131952938975276) (lf 1548349) (lf 1548349)) (node (lf 8523620447) (lf 882796790993436699) (lf 8523620447) (lf 8523620447)) (node (lf 3219847) (lf 9445795896623801139220) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 155659) (lf 3211535) (lf 792716003158392854) (lf 155659)) (node (lf 1351843) (lf 7379400274593406222360) (lf 1351843) (lf 1351843)) (node (lf 4228309023) (lf 8265042160611307880494) (lf 4228309023) (lf 4228309023)) (node (lf 843877) (lf 1130511270421233712) (lf 843877) (lf 843877))) (node (node (lf 13490004103) (lf 3408201) (lf 891802891542118436) (lf 13490004103)) (node (lf 90673421238059478307602444) (lf 8855337958876459368472) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14430036103) (lf 8855355995265201438784) (lf 14430036103) (lf 14430036103)) (node (lf 13282160193960349040712) (lf 1071984265065775208) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 11812323464) (lf 3408255) (lf 891809488611885104) (lf 11812323464)) (node (lf 132504104607917) (lf 7527136358968959959068) (lf 132504104607917) (lf 132504104607917)) (node (lf 130856783495310) (lf 1130533257969762312) (lf 130856783495310) (lf 130856783495310)) (node (lf 111225898279995991998988336) (lf 8781478916191355863048) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 7896026205551489900690) (lf 10940039198) (lf 9445804950002544263272) (lf 7896026205551489900690)) (node (lf 35737953558581) (lf 8855337962174994251806) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843401) (lf 792718756635082774) (lf 1843401) (lf 1843401)) (node (lf 2105577) (lf 8560117990604973473806) (lf 2105577) (lf 2105577)))) (node (node (node (lf 1597587) (lf 3277089) (lf 9445615753738217619478) (lf 1597587)) (node (lf 1368103) (lf 8264852997332330070040) (lf 1368103) (lf 1368103)) (node (lf 1581121) (lf 7379517383576880857140) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 882806692436803640) (lf 1892515) (lf 1892515))) (node (node (lf 24740957888523) (lf 3490135) (lf 9445777891021384646692) (lf 24740957888523)) (node (lf 8707709976289488486540) (lf 139648178307096) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12101532530700077006856) (lf 8855355999663247949896) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 110016382146554406048989228) (lf 8707502788712033533960) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 99516071190675) (lf 819744752580083736) (lf 7305793459875714990136) (lf 99516071190675)) (node (lf 31339638464533) (lf 8265096193911231774748) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309215443) (lf 792718755963994124) (lf 16309215443) (lf 16309215443)) (node (lf 1153054011731837104) (lf 1152996279988125704) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 101715094462613) (lf 954862087988478004) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416639129) (lf 139648580960286) (lf 12416639129) (lf 12416639129)) (node (lf 2056413) (lf 792723704772952100) (lf 2056413) (lf 2056413)) (node (lf 141304358953199) (lf 8560027921910960783380) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 11074117765) (lf 3424565) (lf 7305658340891777351716) (lf 11074117765)) (node (lf 3825524745) (lf 7379481339386699038744) (lf 3825524745) (lf 3825524745)) (node (lf 1153027620231151800) (lf 112162266251316) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443580645) (lf 1130512371275055172) (lf 16443580645) (lf 16443580645))) (node (node (lf 13758734477) (lf 3309929) (lf 8781478932684030279718) (lf 13758734477)) (node (lf 105015240155303) (lf 7084324429206577840156) (lf 105015240155303) (lf 105015240155303)) (node (lf 1925323) (lf 139652204838996) (lf 1925323) (lf 1925323)) (node (lf 13503521126143666995246) (lf 8559964864919107715080) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 7822230220957683957892) (lf 783715955829489692) (lf 9076861034940148318264) (lf 7822230220957683957892)) (node (lf 9002857884217955877012) (lf 9371720695450234617886) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002017000365523092) (lf 1130494775464869902) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826975031351) (lf 6493992581253686394892) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1286173) (lf 12886237248) (lf 1286173) (lf 1286173)) (node (lf 2056381) (lf 7896107278036934131756) (lf 2056381) (lf 2056381)) (node (lf 6241820749) (lf 1071946878649925659) (lf 6241820749) (lf 6241820749)) (node (lf 17249067233) (lf 8781478922788425629716) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 4765048839) (lf 3408193) (lf 9445525689442251440164) (lf 4765048839)) (node (lf 3154485291) (lf 7527091320773662916632) (lf 3154485291) (lf 3154485291)) (node (lf 117111747289221) (lf 112162400469046) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927751) (lf 1130533262130511942) (lf 7449927751) (lf 7449927751))) (node (node (lf 11745222791) (lf 3228021) (lf 9003074048749571244070) (lf 11745222791)) (node (lf 3288719405) (lf 9371729701549977747484) (lf 3288719405) (lf 3288719405)) (node (lf 130305886822541) (lf 1130493675550572552) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856946257) (lf 8707610875103090622472) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 100615582834835) (lf 1144021518205829148) (lf 1107994367903793222) (lf 100615582834835)) (node (lf 105015777091751) (lf 7379517371482252951582) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804116066455) (lf 828747553519894548) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310192311) (lf 9076861010750892507148) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 8191210140077751713934) (lf 1144030864524427348) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4094074925) (lf 98967723868206) (lf 4094074925) (lf 4094074925)) (node (lf 8523603999) (lf 91269867634726) (lf 8523603999) (lf 8523603999)) (node (lf 3326211) (lf 7231862349700968775702) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1138821) (lf 3162391) (lf 9445525681745670045718) (lf 1138821)) (node (lf 1351717) (lf 8264843990133075312664) (lf 1351717) (lf 1351717)) (node (lf 8523341855) (lf 112161863598126) (lf 8523341855) (lf 8523341855)) (node (lf 876611) (lf 138000521101360) (lf 876611) (lf 876611))) (node (node (lf 110511187370117) (lf 3178833) (lf 9076689887159191650340) (lf 110511187370117)) (node (lf 103915728511141) (lf 112160387203096) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535120453701) (lf 8855392024062220468288) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175145161) (lf 1153049058358591592) (lf 16175145161) (lf 16175145161))) (node (node (lf 10134659219) (lf 3539327) (lf 1062946276331094064) (lf 10134659219)) (node (lf 1466419) (lf 8855301932278463594524) (lf 1466419) (lf 1466419)) (node (lf 62128917192781) (lf 1130537656016338952) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419363565) (lf 8560172030501967134728) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1253401) (lf 864785697394393132) (lf 9445840980998586548332) (lf 1253401)) (node (lf 35737953558553) (lf 8265060166213724373022) (lf 35737953558553) (lf 35737953558553)) (node (lf 1008923978503880856) (lf 891797948437413910) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 1153056760913526968) (lf 6051207677487115059220) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 1409359877) (lf 3326247) (lf 1044917583902015510) (lf 1409359877)) (node (lf 819750800901554310) (lf 6641602569237720039448) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8657575993) (lf 7379562419573154644020) (lf 8657575993) (lf 8657575993)) (node (lf 1990851) (lf 101165472284728) (lf 1990851) (lf 1990851))) (node (node (lf 9887797121270128132100) (lf 3375457) (lf 9445831934216913190948) (lf 9887797121270128132100)) (node (lf 26941189316623) (lf 6715326497336932417564) (lf 26941189316623) (lf 26941189316623)) (node (lf 15638012103) (lf 123158724870216) (lf 15638012103) (lf 15638012103)) (node (lf 132507057823949) (lf 6789068426640514777096) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 86321931657349) (lf 918841536568459288) (lf 9445615772429915291704) (lf 86321931657349)) (node (lf 93089501971846011145191444) (lf 117658213859356) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1744981) (lf 891797947766325260) (lf 1744981) (lf 1744981)) (node (lf 16577880275) (lf 9445777875628221857800) (lf 16577880275) (lf 16577880275))) (node (node (lf 12416393367) (lf 1144013272338382900) (lf 12416393367) (lf 12416393367)) (node (lf 12953526425) (lf 8264925065921484406828) (lf 12953526425) (lf 12953526425)) (node (lf 2056415) (lf 828752501791981604) (lf 2056415) (lf 2056415)) (node (lf 9445881521099734106302) (lf 8560036929110215540756) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 13221798021) (lf 3473719) (lf 8781397866791225835556) (lf 13221798021)) (node (lf 3288637449) (lf 9371729699350954491928) (lf 3288637449) (lf 3288637449)) (node (lf 565315) (lf 131953475846196) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 1130531062973005892) (lf 15906676933) (lf 15906676933))) (node (node (lf 112711552966797) (lf 3309933) (lf 8560172046994641551398) (lf 112711552966797)) (node (lf 131403519221903) (lf 8264916049926136627228) (lf 131403519221903) (lf 131403519221903)) (node (lf 59928551710733) (lf 139652339056726) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194343) (lf 9445408580458776805384) (lf 16175194343) (lf 16175194343))) (node (node (lf 17044108140551) (lf 878301993364799516) (lf 8707755023276515573828) (lf 17044108140551)) (node (lf 31339772698647) (lf 8264925058224903012382) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426780905495) (lf 1130512367651176462) (lf 65426780905495) (lf 65426780905495)) (node (lf 13798700558169410289718) (lf 738667310071709708) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 846763051944411276) (lf 918844288233209928) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 2056383) (lf 8855355984270085161004) (lf 2056383) (lf 2056383)) (node (lf 15101305037) (lf 1107975678689460260) (lf 15101305037) (lf 15101305037)) (node (lf 17248952545) (lf 8560172037099036901396) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13355786375) (lf 3547567) (lf 8560118002699601379364) (lf 13355786375)) (node (lf 11745452171) (lf 9371765728147973521432) (lf 11745452171) (lf 11745452171)) (node (lf 8412670170696942895236) (lf 8855401025763917086774) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040927463) (lf 1153059506604736582) (lf 16040927463) (lf 16040927463))) (node (node (lf 1433743) (lf 3211639) (lf 7231952435987167510576) (lf 1433743)) (node (lf 7583703087) (lf 7822230220953321111580) (lf 7583703087) (lf 7583703087)) (node (lf 1062962225558880396) (lf 1130500272620437512) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856913457) (lf 6789194527430081380360) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 118208171548823) (lf 810737553727979550) (lf 9076861042636729712710) (lf 118208171548823)) (node (lf 135802102669463) (lf 100066161770526) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761493) (lf 891797948303196180) (lf 1761493) (lf 1761493)) (node (lf 2023669) (lf 6125057700878335901710) (lf 2023669) (lf 2023669))) (node (node (lf 4362330137) (lf 15033720928) (lf 4362330137) (lf 4362330137)) (node (lf 12953559213) (lf 7896026214343152943150) (lf 12953559213) (lf 12953559213)) (node (lf 1827031) (lf 1062940781927301158) (lf 1827031) (lf 1827031)) (node (lf 3514795) (lf 8707601875600417259542) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138823) (lf 3375389) (lf 8560117995003019984918) (lf 1138823)) (node (lf 125906229502117) (lf 6346391613663047041048) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114341567) (lf 8265105211006091182126) (lf 17114341567) (lf 17114341567)) (node (lf 1892581) (lf 1130533260654116912) (lf 1892581) (lf 1892581))) (node (node (lf 1006739467) (lf 3342673) (lf 1071946878650286116) (lf 1006739467)) (node (lf 130304812916909) (lf 9371900836136794882072) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535120453641) (lf 8855401031261475225664) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040960235) (lf 1108015261108060268) (lf 16040960235) (lf 16040960235))) (node (node (lf 14161207443) (lf 734172511369134104) (lf 8781695110963702595632) (lf 14161207443)) (node (lf 16308936883) (lf 109961632350236) (lf 16308936883) (lf 16308936883)) (node (lf 1513271052884082760) (lf 1153059502443986952) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 141303419363505) (lf 891787498379329544) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1677910025) (lf 11544059948) (lf 1677910025) (lf 1677910025)) (node (lf 3825639449) (lf 8265105202209998159902) (lf 3825639449) (lf 3825639449)) (node (lf 778267) (lf 1062934734277804054) (lf 778267) (lf 778267)) (node (lf 2056427) (lf 8707538824106122330132) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4630618117) (lf 3391789) (lf 8781695096670051434518) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 7527046284777389129752) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 141300197744825) (lf 8855301945472603127860) (lf 141300197744825) (lf 141300197744825)) (node (lf 7315726437) (lf 1062950677531951160) (lf 7315726437) (lf 7315726437))) (node (node (lf 13758472331) (lf 3514795) (lf 8560081975002093977638) (lf 13758472331)) (node (lf 61026049777679) (lf 7822131141761518780444) (lf 61026049777679) (lf 61026049777679)) (node (lf 13490495625) (lf 7896161338824648720460) (lf 13490495625) (lf 13490495625)) (node (lf 1080994218402152652) (lf 8559955857719852957704) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 117110136316053) (lf 1008913529116033048) (lf 1044936275599687736) (lf 117110136316053)) (node (lf 103916265447573) (lf 131951865233436) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544200348022960848916) (lf 1044920335097200652) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1675403390463279156) (lf 6051171644292049518604) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 12416393353) (lf 900825489529700416) (lf 12416393353) (lf 12416393353)) (node (lf 516147) (lf 7084369473998944649260) (lf 516147) (lf 516147)) (node (lf 1728667) (lf 1130512369127571492) (lf 1728667) (lf 1728667)) (node (lf 2105473) (lf 7305703368091958116372) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1543577607) (lf 3359035) (lf 7231916400593078714404) (lf 1543577607)) (node (lf 7046733833) (lf 7822230218754297856024) (lf 7046733833) (lf 7046733833)) (node (lf 1663171) (lf 7822284278442500816950) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 1130534361507938372) (lf 15369543845) (lf 15369543845))) (node (node (lf 9961448981879698046982) (lf 3285391) (lf 1044926379995037734) (lf 9961448981879698046982)) (node (lf 131403384938639) (lf 6715398554930970476572) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928551661581) (lf 139654083887216) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114718443) (lf 738665111048454152) (lf 17114718443) (lf 17114718443))) (node (node (lf 47830836371475) (lf 954852741669879836) (lf 1062957271447371844) (lf 47830836371475)) (node (lf 65424633159703) (lf 7527082316872943042590) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038389123694614) (lf 1130531059349127182) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577880247) (lf 9445471633052583362572) (lf 16577880247) (lf 16577880247))) (node (node (lf 8117414155484147122316) (lf 1080976071694614604) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1400987) (lf 8265105209906579554348) (lf 1400987) (lf 1400987)) (node (lf 14832738461) (lf 1130500274633703462) (lf 14832738461) (lf 14832738461)) (node (lf 1157564758318907584) (lf 1044916484390387732) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 11208417415) (lf 3293509) (lf 9445561718239270469668) (lf 11208417415)) (node (lf 26941055082509) (lf 8265006119719660945432) (lf 26941055082509) (lf 26941055082509)) (node (lf 12027736550504451858498) (lf 131953610063926) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16577847527) (lf 138004547862608) (lf 16577847527) (lf 16577847527))) (node (node (lf 9597722761) (lf 3309943) (lf 8781478938181588418608) (lf 9597722761)) (node (lf 62126769446957) (lf 7379517370382741323804) (lf 62126769446957) (lf 62126769446957)) (node (lf 13624729743) (lf 1130511267736879112) (lf 13624729743) (lf 13624729743)) (node (lf 62129722695761) (lf 8560081958509419560968) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118208171532435) (lf 900806791724818462) (lf 1153049056546455632) (lf 118208171532435)) (node (lf 135801968320663) (lf 7896071241543333707806) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101255833) (lf 1130531059751780372) (lf 15101255833) (lf 15101255833)) (node (lf 2023657) (lf 7305649321597894688782) (lf 2023657) (lf 2023657))) (node (node (lf 6509797401) (lf 17046986878) (lf 6509797401) (lf 6509797401)) (node (lf 12684992669) (lf 7527136368864564609070) (lf 12684992669) (lf 12684992669)) (node (lf 1826975) (lf 1098969578946330662) (lf 1826975) (lf 1826975)) (node (lf 3227913) (lf 9445471638550141501462) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 155653) (lf 3244301) (lf 8560036930209727168534) (lf 155653)) (node (lf 1297089473536032792) (lf 6641530511643681980440) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 4362592287) (lf 7527172397661583638574) (lf 4362592287) (lf 4362592287)) (node (lf 17248821471) (lf 828759098861748272) (lf 17248821471) (lf 17248821471))) (node (node (lf 4899151881) (lf 3260743) (lf 9002893903664964468772) (lf 4899151881)) (node (lf 90673421238059478307651620) (lf 7822320290746845429784) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14430052551) (lf 7822338327135587500096) (lf 14430052551) (lf 14430052551)) (node (lf 15503777959) (lf 140754333728848) (lf 15503777959) (lf 15503777959))) (node (node (lf 9530605704) (lf 3416479) (lf 882802289357127728) (lf 9530605704)) (node (lf 132504104607919) (lf 100066027552796) (lf 132504104607919) (lf 132504104607919)) (node (lf 122059348295822) (lf 1044920334828765192) (lf 122059348295822) (lf 122059348295822)) (node (lf 70926084153393) (lf 828737103596027912) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 118209782145159) (lf 1008895937332641822) (lf 8781713156148537688168) (lf 118209782145159)) (node (lf 9076653869361651826838) (lf 7527172388865490616350) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101239449) (lf 747682760361295894) (lf 15101239449) (lf 15101239449)) (node (lf 2007273) (lf 9076536752677232869390) (lf 2007273) (lf 2007273)))) (node (node (node (lf 1335435) (lf 3440927) (lf 882787995705966614) (lf 1335435)) (node (lf 1026915284114751620) (lf 7379409281792660979736) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 17114325167) (lf 131953073193006) (lf 17114325167) (lf 17114325167)) (node (lf 1925351) (lf 1130538758212337712) (lf 1925351) (lf 1925351))) (node (node (lf 11476787339) (lf 3359063) (lf 8781695104366632828964) (lf 11476787339)) (node (lf 6936768500368374268044) (lf 123155503644696) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729796874249) (lf 9371954901322555981888) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129722466349) (lf 6051171642093026263048) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 46732801155093) (lf 783715955561054232) (lf 9445804919216218685488) (lf 46732801155093)) (node (lf 1482805) (lf 112160655638556) (lf 1482805) (lf 1482805)) (node (lf 14430150867) (lf 747674506507804684) (lf 14430150867) (lf 14430150867)) (node (lf 1153054011731837160) (lf 1044909887320621064) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 31337759285257) (lf 11678277678) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416639157) (lf 123155906297886) (lf 12416639157) (lf 12416639157)) (node (lf 1827037) (lf 747687706351681572) (lf 1827037) (lf 1827037)) (node (lf 115457138711704186634616894) (lf 7231862348601457147924) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 11074084997) (lf 3440943) (lf 6494001601647080685604) (lf 11074084997)) (node (lf 3825606695) (lf 6641611576436974796824) (lf 3825606695) (lf 3825606695)) (node (lf 141300197695665) (lf 8265042163909842763828) (lf 141300197695665) (lf 141300197695665)) (node (lf 7852564549) (lf 1107986673805738040) (lf 7852564549) (lf 7852564549))) (node (node (lf 13758472325) (lf 3178857) (lf 7231952430489609371686) (lf 13758472325)) (node (lf 91277957943850287122137102) (lf 9371657643955939688476) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1679563) (lf 139651667968076) (lf 1679563) (lf 1679563)) (node (lf 1080994217999302828) (lf 7231799291609604079624) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 7822122132367603810436) (lf 734173611149213724) (lf 8781695115361749106744) (lf 7822122132367603810436)) (node (lf 9002857885867424759972) (lf 8264916051025648255006) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443416725) (lf 1098963530625744908) (lf 16443416725) (lf 16443416725)) (node (lf 16443416757) (lf 7305586270103599759372) (lf 16443416757) (lf 16443416757))) (node (node (lf 1302683) (lf 1008911880586788928) (lf 1302683) (lf 1302683)) (node (lf 1548467) (lf 8265006130714777223212) (lf 1548467) (lf 1548467)) (node (lf 6510321749) (lf 1062939682415673380) (lf 6510321749) (lf 6510321749)) (node (lf 1729453183866896480) (lf 828743700665794580) (lf 1729453183866896480) (lf 1729453183866896480)))) (node (node (node (lf 4764852231) (lf 3522875) (lf 8781442902787499622436) (lf 4764852231)) (node (lf 10920724719606016802824) (lf 9371756720948718764056) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 97926681115941660810297348) (lf 7896107283534492270646) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274567) (lf 1044943975603830854) (lf 7047274567) (lf 7047274567))) (node (node (lf 11745222795) (lf 3482023) (lf 8781695105466144456742) (lf 11745222795)) (node (lf 8781505959783715618958) (lf 8264925057125391384604) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 112713566560397) (lf 698139315229851656) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974385) (lf 6494001586253917896712) (lf 1974385) (lf 1974385))) (node (node (lf 84023517546404981246148614) (lf 1080971123422527516) (lf 9076861041537218084932) (lf 84023517546404981246148614)) (node (lf 93696104730989123407757334) (lf 98966650126366) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14430036119) (lf 1130493676355878932) (lf 14430036119) (lf 14430036119)) (node (lf 16577650871) (lf 1044912086343876620) (lf 16577650871) (lf 16577650871))) (node (node (lf 999886538786652302) (lf 963886879429279828) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362575925) (lf 139649520484396) (lf 4362575925) (lf 4362575925)) (node (lf 6510338079) (lf 882796796832153638) (lf 6510338079) (lf 6510338079)) (node (lf 3227907) (lf 6125057705276382412822) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 286739) (lf 3244303) (lf 8560081966206000955414) (lf 286739)) (node (lf 1368227) (lf 7526974227183351070744) (lf 1368227) (lf 1368227)) (node (lf 8523341879) (lf 8855337970971087274030) (lf 8523341879) (lf 8523341879)) (node (lf 876647) (lf 891809493645049904) (lf 876647) (lf 876647))) (node (node (lf 110511187370119) (lf 3457353) (lf 8560181053094384680996) (lf 110511187370119)) (node (lf 97318390292645) (lf 109961363914776) (lf 97318390292645) (lf 97318390292645)) (node (lf 15503777927) (lf 112163071557696) (lf 15503777927) (lf 15503777927)) (node (lf 16175145191) (lf 1130534363923857512) (lf 16175145191) (lf 16175145191))) (node (node (lf 11812307080) (lf 3441023) (lf 8560181059691454447664) (lf 11812307080)) (node (lf 16174686381) (lf 7822284264148849655836) (lf 16174686381) (lf 16174686381)) (node (lf 1071978770662473870) (lf 1071941932593037320) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 111225898279995991730552880) (lf 9445561702846107680776) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 7896026202252887867526) (lf 13087522846) (lf 9076870070726705397868) (lf 7896026202252887867526)) (node (lf 3825655861) (lf 109961766567966) (lf 3825655861) (lf 3825655861)) (node (lf 15101141145) (lf 828747553654112278) (lf 15101141145) (lf 15101141145)) (node (lf 17248886969) (lf 882783597659455502) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 7158066364012550996100) (lf 3326245) (lf 891795194960723990) (lf 7158066364012550996100)) (node (lf 3691372583) (lf 86871619387416) (lf 3691372583) (lf 3691372583)) (node (lf 4362575929) (lf 7527091336166825705524) (lf 4362575929) (lf 4362575929)) (node (lf 1990891) (lf 1130511270958104632) (lf 1990891) (lf 1990891))) (node (node (lf 42334217805837) (lf 3359067) (lf 8781713118765142343716) (lf 42334217805837)) (node (lf 8707709974640019669132) (lf 6346391615862070296604) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13490512069) (lf 112163608428616) (lf 13490512069) (lf 13490512069)) (node (lf 132507057873101) (lf 5534689829625983565832) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 117108257235091) (lf 864780748853870616) (lf 882806687403638840) (lf 117108257235091)) (node (lf 64325255864357) (lf 8855392004271011168284) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430134419) (lf 1130500272888872972) (lf 14430134419) (lf 14430134419)) (node (lf 1153054011731804336) (lf 8707908112678497615880) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 10268893333) (lf 963869287243235380) (lf 10268893333) (lf 10268893333)) (node (lf 106115288703129) (lf 7379481350381815316524) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810587) (lf 792723702625468452) (lf 1810587) (lf 1810587)) (node (lf 141304358887647) (lf 9445471637450629873684) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 13221601413) (lf 3359031) (lf 747687703466000420) (lf 13221601413)) (node (lf 7046897703) (lf 7822203197156533583896) (lf 7046897703) (lf 7046897703)) (node (lf 1153027620231151792) (lf 8265105214304626065460) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15638241477) (lf 107762542051396) (lf 15638241477) (lf 15638241477))) (node (node (lf 95118293049477) (lf 3342697) (lf 9076626837863919976486) (lf 95118293049477)) (node (lf 97318524477583) (lf 7527046286976412385308) (lf 97318524477583) (lf 97318524477583)) (node (lf 1663115) (lf 8855446079352376918102) (lf 1663115) (lf 1663115)) (node (lf 140203907735787) (lf 8707538817509052563464) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7822230220957885309060) (lf 878297595318222876) (lf 9445795916415010439224) (lf 7822230220957885309060)) (node (lf 9002857885867424645268) (lf 7084333437505344225310) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 828747553117241358) (lf 1761367) (lf 1761367)) (node (lf 13798732086116386390102) (lf 6789140486433576091660) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1946329101) (lf 13087801408) (lf 1946329101) (lf 1946329101)) (node (lf 1564851) (lf 8265042159511796252716) (lf 1564851) (lf 1564851)) (node (lf 6241820701) (lf 1071946881670430756) (lf 6241820701) (lf 6241820701)) (node (lf 17249067201) (lf 9445561709443177447444) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 9597689991) (lf 3473729) (lf 7231952429390097743908) (lf 9597689991)) (node (lf 11745468587) (lf 8264961083723387158552) (lf 11745468587) (lf 11745468587)) (node (lf 8412670172896167502018) (lf 9371864823832450269238) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986798663) (lf 1130534361642156102) (lf 7986798663) (lf 7986798663))) (node (node (lf 1171591) (lf 3277173) (lf 9076861025044543668262) (lf 1171591)) (node (lf 35737416622125) (lf 7084360458003596869660) (lf 35737416622125) (lf 35737416622125)) (node (lf 130306960629901) (lf 747682759421771784) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129856946225) (lf 8781397851398063046664) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 118207768879251) (lf 774708756708950046) (lf 1153030364848586822) (lf 118207768879251)) (node (lf 105015777091735) (lf 7527091324072197799966) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798001593970114710) (lf 1130504671472320532) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372058511608756486326) (lf 6051198666989325418510) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 2080612377) (lf 14362894422) (lf 2080612377) (lf 2080612377)) (node (lf 4094074909) (lf 7084369475098456277038) (lf 4094074909) (lf 4094074909)) (node (lf 1843423) (lf 137999850012710) (lf 1843423) (lf 1843423)) (node (lf 3350935) (lf 7305649325995941199894) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3211543) (lf 7231952421693516349462) (lf 1204357)) (node (lf 3557138469) (lf 8855139800492854706200) (lf 3557138469) (lf 3557138469)) (node (lf 12953575607) (lf 7896161322331974303790) (lf 12953575607) (lf 12953575607)) (node (lf 942147) (lf 1044931880975925296) (lf 942147) (lf 942147))) (node (node (lf 13490135177) (lf 3211601) (lf 9445624768634053771300) (lf 13490135177)) (node (lf 97318390243469) (lf 9371864807339775852568) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259987013) (lf 116561118134336) (lf 57729259987013) (lf 57729259987013)) (node (lf 1080992019110461640) (lf 1153059508886437992) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 12013707411) (lf 3244417) (lf 1071953475720052784) (lf 12013707411)) (node (lf 3691421747) (lf 105563585773596) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192777) (lf 1107970729612066824) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107185) (lf 8707745983091911983112) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1677910037) (lf 918828892922937388) (lf 1677910037) (lf 1677910037)) (node (lf 3825655833) (lf 112160789856286) (lf 3825655833) (lf 3825655833)) (node (lf 761931) (lf 137998776270870) (lf 761931) (lf 761931)) (node (lf 1040507) (lf 6789077440436839301140) (lf 1040507) (lf 1040507)))) (node (node (node (lf 2483101701) (lf 3375401) (lf 1062931982679932950) (lf 2483101701)) (node (lf 1035927981531652258) (lf 6715389545532692463640) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8657575985) (lf 7527136372163099492404) (lf 8657575985) (lf 8657575985)) (node (lf 1990819) (lf 138001057972280) (lf 1990819) (lf 1990819))) (node (node (lf 9887797121271134789636) (lf 3408225) (lf 9445840941416167948324) (lf 9887797121271134789636)) (node (lf 61026184060967) (lf 7084261378811794538524) (lf 61026184060967) (lf 61026184060967)) (node (lf 13490512009) (lf 9371954905720602493000) (lf 13490512009) (lf 13490512009)) (node (lf 132507057823917) (lf 7231790284410349322248) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 99516339658901) (lf 954852741401444376) (lf 891813886658396216) (lf 99516339658901)) (node (lf 101716973740197) (lf 8855446047466539712540) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327672045637) (lf 1130512367516958732) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880243) (lf 8781713103371979554824) (lf 16577880243) (lf 16577880243))) (node (node (lf 101715094446217) (lf 864791194952532022) (lf 101715094446217) (lf 101715094446217)) (node (lf 864792845495992472) (lf 95669054717996) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1826971) (lf 1130504672546062372) (lf 1826971) (lf 1826971)) (node (lf 9445881521099733975230) (lf 8707610881700160389140) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 7231862348606289805445) (lf 3506487) (lf 9002758795676143108132) (lf 7231862348606289805445)) (node (lf 7046832165) (lf 6715425574329711493144) (lf 7046832165) (lf 7046832165)) (node (lf 581699) (lf 139650057355316) (lf 581699) (lf 581699)) (node (lf 15906676901) (lf 1062957274601717828) (lf 15906676901) (lf 15906676901))) (node (node (lf 7527046286980775231620) (lf 3342701) (lf 8707745999584586399782) (lf 7527046286980775231620)) (node (lf 131403384971431) (lf 8855211860285916020764) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928820162629) (lf 131956428636256) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114734831) (lf 6125057697579801018376) (lf 17114734831) (lf 17114734831))) (node (node (lf 30238650343447) (lf 864780749122306076) (lf 9076689904751377694788) (lf 30238650343447)) (node (lf 65424767508519) (lf 95668115193886) (lf 65424767508519) (lf 65424767508519)) (node (lf 12617996332616565440534) (lf 85221681266702) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 13798732086115580952630) (lf 8560027917512914272268) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 990878240020267148) (lf 1080973874818842696) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1466539) (lf 112161729380396) (lf 1466539) (lf 1466539)) (node (lf 15101304989) (lf 1153011674963247140) (lf 15101304989) (lf 15101304989)) (node (lf 17248952513) (lf 8707745989688981749780) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 10134610055) (lf 3178821) (lf 8707691955289546227748) (lf 10134610055)) (node (lf 15772016811) (lf 7379562404179991855128) (lf 15772016811) (lf 15772016811)) (node (lf 8412670172895966150788) (lf 8855446061760190873654) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577798375) (lf 127553751547984) (lf 16577798375) (lf 16577798375))) (node (node (lf 10671480971) (lf 3228023) (lf 828759093828583472) (lf 10671480971)) (node (lf 62126769446959) (lf 8264952078723155656732) (lf 62126769446959) (lf 62126769446959)) (node (lf 1062970472097464460) (lf 828747552714588168) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 70926084202577) (lf 7231916385199915925512) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 100615582834823) (lf 819744752982736926) (lf 1062977062656868432) (lf 100615582834823)) (node (lf 100617327796375) (lf 9371765731446508404766) (lf 100617327796375) (lf 100617327796375)) (node (lf 14430150809) (lf 85222083919892) (lf 14430150809) (lf 14430150809)) (node (lf 17249001705) (lf 6493992582353198022670) (lf 17249001705) (lf 17249001705))) (node (node (lf 6509813785) (lf 15033983072) (lf 6509813785) (lf 6509813785)) (node (lf 12953559197) (lf 8264961095818015064110) (lf 12953559197) (lf 12953559197)) (node (lf 17114587351) (lf 1130533259983028262) (lf 17114587351) (lf 17114587351)) (node (lf 3547567) (lf 8781388851895389683734) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3391773) (lf 8707691947592964833302) (lf 1204359)) (node (lf 125905692565637) (lf 6420178589958019465240) (lf 125905692565637) (lf 125905692565637)) (node (lf 12819292335) (lf 117659421818926) (lf 12819292335) (lf 12819292335)) (node (lf 1925349) (lf 1071953478740197424) (lf 1925349) (lf 1925349))) (node (node (lf 5033287691) (lf 3375445) (lf 1098968476817162276) (lf 5033287691)) (node (lf 130304007577741) (lf 8265105198911463276568) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729259986953) (lf 117660629778496) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726091) (lf 1130538762238869612) (lf 15906726091) (lf 15906726091))) (node (node (lf 7748434236364146507923) (lf 878287699444989976) (lf 9445777897618454413360) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 9371846795140289593372) (lf 12282388627) (lf 12282388627)) (node (lf 1513271053890756684) (lf 1130481581190922252) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 141303419347177) (lf 8560181037701221892104) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3825410071) (lf 13087637548) (lf 3825410071) (lf 3825410071)) (node (lf 4362543129) (lf 8855401012569777553438) (lf 4362543129) (lf 4362543129)) (node (lf 680011) (lf 1071941933532561430) (lf 680011) (lf 680011)) (node (lf 2089087) (lf 9445408587055846572052) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630683653) (lf 3440941) (lf 9076843001849941131286) (lf 4630683653)) (node (lf 3288653861) (lf 8264916047727113371672) (lf 3288653861) (lf 3288653861)) (node (lf 141300197744817) (lf 105565196386356) (lf 141300197744817) (lf 141300197744817)) (node (lf 7852597349) (lf 1130533261190987832) (lf 7852597349) (lf 7852597349))) (node (node (lf 95118293049483) (lf 3539297) (lf 8707655927592038826022) (lf 95118293049483)) (node (lf 91276186993368266130636814) (lf 7895918118056491204636) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128106595131529) (lf 116561923440716) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080994218402152620) (lf 8707529810309797806088) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 99516339626117) (lf 1080971123154092056) (lf 1062950674377605176) (lf 99516339626117)) (node (lf 101716973625493) (lf 139648446742556) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916741) (lf 1130531059214909452) (lf 14295916741) (lf 14295916741)) (node (lf 13724904574675183108148) (lf 6051198665889813790732) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 828746454143238280) (lf 900827140743299136) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516139) (lf 7379517379178834346028) (lf 516139) (lf 516139)) (node (lf 2056395) (lf 90170356006948) (lf 2056395) (lf 2056395)) (node (lf 70927023743073) (lf 792714903646765076) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 2617319431) (lf 3391803) (lf 7305703376888051138596) (lf 2617319431)) (node (lf 3825606665) (lf 7896017195049270280216) (lf 3825606665) (lf 3825606665)) (node (lf 1728707) (lf 7896071254737473241142) (lf 1728707) (lf 1728707)) (node (lf 9003074085041038983332) (lf 1130537660042870852) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1215988393071165446) (lf 3309935) (lf 1062940778772955174) (lf 1215988393071165446)) (node (lf 7010555477762724118670) (lf 7379481341585722294300) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827939109294114947140) (lf 698134917183275016) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114718439) (lf 8560027915313891016712) (lf 17114718439) (lf 17114718439))) (node (node (lf 47832446984211) (lf 954870333855924252) (lf 1107993268392165444) (lf 47832446984211)) (node (lf 93694038668630720082395158) (lf 7822230222052832739358) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14430134471) (lf 1062934733740933134) (lf 14430134471) (lf 14430134471)) (node (lf 17114783975) (lf 8707610877302113878028) (lf 17114783975) (lf 17114783975))) (node (node (lf 1302559) (lf 1080976073842098252) (lf 1302559) (lf 1302559)) (node (lf 2056363) (lf 117659287601196) (lf 2056363) (lf 2056363)) (node (lf 1008927826794610844) (lf 828753601303609382) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3162371) (lf 1062930883168305172) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355901063) (lf 3342661) (lf 7305793448880598712356) (lf 13355901063)) (node (lf 59926672416805) (lf 8855301930079440338968) (lf 59926672416805) (lf 59926672416805)) (node (lf 12027664485213765386246) (lf 139650191573046) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040911047) (lf 138004682096720) (lf 16040911047) (lf 16040911047))) (node (node (lf 11879440525) (lf 3342711) (lf 9002839867066505691184) (lf 11879440525)) (node (lf 7583834161) (lf 7527091322972686172188) (lf 7583834161) (lf 7583834161)) (node (lf 16040681615) (lf 891797947497889800) (lf 16040681615) (lf 16040681615)) (node (lf 62129722695729) (lf 8707655911099364409352) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 118209782145171) (lf 900806791725080606) (lf 1071986461069115472) (lf 118209782145171)) (node (lf 7010591510958326464662) (lf 8265006123018195828766) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761481) (lf 1062934734143586324) (lf 1761481) (lf 1761481)) (node (lf 16577798329) (lf 738668409583337486) (lf 16577798329) (lf 16577798329))) (node (node (lf 6510092317) (lf 17047249022) (lf 6510092317) (lf 6510092317)) (node (lf 864795044384964764) (lf 7822284274044454305838) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 17114587295) (lf 1107976778201088038) (lf 17114587295) (lf 17114587295)) (node (lf 3260681) (lf 6494001593950499291158) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 90119) (lf 3260685) (lf 9076545764274534137878) (lf 90119)) (node (lf 303139) (lf 6715317487938654404632) (lf 303139) (lf 303139)) (node (lf 8523358271) (lf 7822320302841473335342) (lf 8523358271) (lf 8523358271)) (node (lf 17248821469) (lf 1130504673351368752) (lf 17248821469) (lf 17248821469))) (node (node (lf 9740205143286557491204) (lf 3293511) (lf 9076680879959936892964) (lf 9740205143286557491204)) (node (lf 90673421184014633310388236) (lf 7896107267041817853976) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 13490512007) (lf 7896125303430559924288) (lf 13490512007) (lf 13490512007)) (node (lf 1908841) (lf 1062977065811017832) (lf 1908841) (lf 1908841))) (node (node (lf 96766553849992) (lf 3359103) (lf 8560172052492199690288) (lf 96766553849992)) (node (lf 16174686383) (lf 9371765730346996776988) (lf 16174686383) (lf 16174686383)) (node (lf 130855441318030) (lf 1130531058946473992) (lf 130855441318030) (lf 130855441318030)) (node (lf 62129454063665) (lf 8560117987306438590472) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 6715326495144419672198) (lf 1008913529518686238) (lf 9076861061328427384936) (lf 6715326495144419672198)) (node (lf 9076653868811560468630) (lf 7896107270340352737310) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1745097) (lf 747680009770287126) (lf 1745097) (lf 1745097)) (node (lf 16443580601) (lf 9445471634152094990350) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 1597579) (lf 3490079) (lf 8560172038198548529174) (lf 1597579)) (node (lf 1026919682161262724) (lf 7526983234382605828120) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 17114325151) (lf 139649654702126) (lf 17114325151) (lf 17114325151)) (node (lf 1990887) (lf 1153018272033013808) (lf 1990887) (lf 1990887))) (node (node (lf 7453250302387237781643) (lf 3408215) (lf 9003056033251550101540) (lf 7453250302387237781643)) (node (lf 8707709976289488486564) (lf 131951596797976) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12101532530700077023300) (lf 131954281152576) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 13429734148749317144652) (lf 6789041405042750504968) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 46732801187861) (lf 878297595049787416) (lf 9445831940813982957616) (lf 46732801187861)) (node (lf 64325255864371) (lf 9371864809538799108124) (lf 64325255864371) (lf 64325255864371)) (node (lf 16309199059) (lf 747682759690207244) (lf 16309199059) (lf 16309199059)) (node (lf 9445818464107210014896) (lf 1062924286098538504) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 3825410057) (lf 819754099167117364) (lf 3825410057) (lf 3825410057)) (node (lf 106115288719513) (lf 9371954882630858309662) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810643) (lf 1130494776941264932) (lf 1810643) (lf 1810643)) (node (lf 115457138711704186097745982) (lf 7305649324896429572116) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 13221568645) (lf 3457327) (lf 6789149506826970382372) (lf 13221568645)) (node (lf 3288653833) (lf 6715398552731947221016) (lf 3288653833) (lf 3288653833)) (node (lf 869299194305118384) (lf 7822338320538517733428) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6778560549) (lf 1153059505665212472) (lf 6778560549) (lf 6778560549))) (node (node (lf 11611119757) (lf 3211625) (lf 8560118003799113007142) (lf 11611119757)) (node (lf 97318524510375) (lf 6420241642551826022428) (lf 97318524510375) (lf 97318524510375)) (node (lf 15772262603) (lf 123159530176596) (lf 15772262603) (lf 15772262603)) (node (lf 1957999) (lf 7305586267904576503816) (lf 1957999) (lf 1957999))) (node (node (lf 7822230220957885309074) (lf 878288799225069596) (lf 9445777902016500924472) (lf 7822230220957885309074)) (node (lf 9002857885867424759956) (lf 8855211861385427648542) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510330671253) (lf 1153059502712422412) (lf 121510330671253) (lf 121510330671253)) (node (lf 1103514964915290292) (lf 675616915288408076) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1269907) (lf 1008913531800387648) (lf 1269907) (lf 1269907)) (node (lf 1548459) (lf 105564659515436) (lf 1548459) (lf 1548459)) (node (lf 6510321741) (lf 1062939680268189732) (lf 6510321741) (lf 6510321741)) (node (lf 14167680482237615964224) (lf 8560117993903508357140) (lf 14167680482237615964224) (lf 14167680482237615964224)))) (node (node (node (lf 2617434119) (lf 3350935) (lf 9002803831672416895012) (lf 2617434119)) (node (lf 10920940896786848186376) (lf 7084369463003828371480) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 117111747322053) (lf 8265042165009354391606) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274535) (lf 1130531063107223622) (lf 7047274535) (lf 7047274535))) (node (node (lf 1171595) (lf 3178869) (lf 9076843010646034153510) (lf 1171595)) (node (lf 8781505959233624260750) (lf 8855220867485170778140) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306960629957) (lf 698140414741495816) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856946281) (lf 6789149491433807593480) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 84023517546408279781031942) (lf 10940022812) (lf 1044943972181082182) (lf 84023517546408279781031942)) (node (lf 93696104730988573316399126) (lf 9371756724247253647390) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804116164807) (lf 747682760227078164) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310421687) (lf 1062926485121794060) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 999903581552459926) (lf 14228414548) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362575917) (lf 7379508373079091216430) (lf 4362575917) (lf 4362575917)) (node (lf 8523604055) (lf 1130511269750145062) (lf 8523604055) (lf 8523604055)) (node (lf 3260675) (lf 6493992586751244533782) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260687) (lf 8707655918795945803798) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 7822122132363240767512) (lf 1400995) (lf 1400995)) (node (lf 4228243487) (lf 109962840309806) (lf 4228243487) (lf 4228243487)) (node (lf 942183) (lf 1130512369932877872) (lf 942183) (lf 942183))) (node (node (lf 10268778629) (lf 3391821) (lf 8707755005684329529380) (lf 10268778629)) (node (lf 97318390292621) (lf 9371846792941266337816) (lf 97318390292621) (lf 97318390292621)) (node (lf 8486466154191170060422) (lf 9371864829330008408128) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404873) (lf 1130537662458789992) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1204243) (lf 3473791) (lf 9445624775231123537968) (lf 1204243)) (node (lf 16174817457) (lf 7896071240443822080028) (lf 16174817457) (lf 16174817457)) (node (lf 53331750395977) (lf 1130534357481406472) (lf 53331750395977) (lf 53331750395977)) (node (lf 111225898279994892218925104) (lf 7305793433487435923464) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 7896026205551489900678) (lf 1144021518340046878) (lf 9445804952201567518828) (lf 7896026205551489900678)) (node (lf 31339772813337) (lf 7822338308443889827870) (lf 31339772813337) (lf 31339772813337)) (node (lf 1843353) (lf 882790749182656534) (lf 1843353) (lf 1843353)) (node (lf 2105529) (lf 9076861011850404134926) (lf 2105529) (lf 2105529)))) (node (node (node (lf 1089541) (lf 3227943) (lf 8560181045397803286550) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 9371657641756916432920) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362543153) (lf 8264961099116549947444) (lf 4362543153) (lf 4362543153)) (node (lf 1925315) (lf 891813891691561016) (lf 1925315) (lf 1925315))) (node (node (lf 9887652997285959254020) (lf 3391835) (lf 9076861023945032040484) (lf 9887652997285959254020)) (node (lf 8707709976289488437388) (lf 6420178592157042720796) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128106595147973) (lf 9371864833728054919240) (lf 128106595147973) (lf 128106595147973)) (node (lf 132507057873069) (lf 6051198663690790535176) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 99516339626131) (lf 878307490654584856) (lf 8560172056890246201400) (lf 99516339626131)) (node (lf 64325255864341) (lf 116558702215196) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309182611) (lf 882790748511567884) (lf 16309182611) (lf 16309182611)) (node (lf 1153054011597586608) (lf 8781695088973470040072) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 101715094462601) (lf 1008905283517022260) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953526453) (lf 7527055302971760164908) (lf 12953526453) (lf 12953526453)) (node (lf 1827027) (lf 1130500274499485732) (lf 1827027) (lf 1827027)) (node (lf 141304358887615) (lf 6494001592850987663380) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 11074183301) (lf 3408183) (lf 8560036937906308562980) (lf 11074183301)) (node (lf 7046750217) (lf 8264925054926368129048) (lf 7046750217) (lf 7046750217)) (node (lf 1153027620231119024) (lf 123157382692916) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15638241445) (lf 138001863278660) (lf 15638241445) (lf 15638241445))) (node (node (lf 112710479093893) (lf 3195245) (lf 9445561719338782097446) (lf 112710479093893)) (node (lf 131403519221927) (lf 7822194192156302082076) (lf 131403519221927) (lf 131403519221927)) (node (lf 1679437) (lf 123159664394326) (lf 1679437) (lf 1679437)) (node (lf 16175194347) (lf 8781325793804024987656) (lf 16175194347) (lf 16175194347))) (node (node (lf 1237015) (lf 810737553593761820) (lf 891820483728162884) (lf 1237015)) (node (lf 1499191) (lf 7379481342685233922078) (lf 1499191) (lf 1499191)) (node (lf 47834326425623) (lf 882790748645785614) (lf 47834326425623) (lf 47834326425623)) (node (lf 13798732086116386390070) (lf 7231862344203410636812) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 85837127663780156267462668) (lf 1144019869408149568) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564843) (lf 109962706092076) (lf 1564843) (lf 1564843)) (node (lf 6241755165) (lf 1130537657895387172) (lf 6241755165) (lf 6241755165)) (node (lf 141304358904001) (lf 7305793440084505690132) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 10134560903) (lf 3506497) (lf 7305739405685070168100) (lf 10134560903)) (node (lf 11611234443) (lf 8855256894083166552088) (lf 11611234443) (lf 11611234443)) (node (lf 7822338331541218279556) (lf 9371900852629469298742) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7986798631) (lf 1130537660177088582) (lf 7986798631) (lf 7986798631))) (node (node (lf 11745353871) (lf 3309941) (lf 9445795906519405789222) (lf 11745353871)) (node (lf 62125695688749) (lf 7379508363183486566428) (lf 62125695688749) (lf 62125695688749)) (node (lf 1062970472097464516) (lf 1130494775062216712) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 70926084202601) (lf 9076545756577952743432) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 87421443301511) (lf 783715955963707422) (lf 8707908146763358076998) (lf 87421443301511)) (node (lf 101717107859607) (lf 8264961087021922041886) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101255893) (lf 882790749048438804) (lf 15101255893) (lf 15101255893)) (node (lf 17249001717) (lf 6051207674188580175886) (lf 17249001717) (lf 17249001717))) (node (node (lf 4362330141) (lf 1080987066810892384) (lf 4362330141) (lf 4362330141)) (node (lf 4094009373) (lf 7379517380278345973806) (lf 4094009373) (lf 4094009373)) (node (lf 17114603743) (lf 1044926383417786406) (lf 17114603743) (lf 17114603743)) (node (lf 3449251) (lf 738672807629848598) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335429) (lf 3277079) (lf 7305739397988488773654) (lf 1335429)) (node (lf 88255274414894044026257412) (lf 85772107743256) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575599) (lf 116559910174766) (lf 12953575599) (lf 12953575599)) (node (lf 942115) (lf 1130531061630828592) (lf 942115) (lf 942115))) (node (node (lf 900803497552822404) (lf 3244369) (lf 1044925280483409956) (lf 900803497552822404)) (node (lf 130304007577765) (lf 8855392002071987912728) (lf 130304007577765) (lf 130304007577765)) (node (lf 40136939708425) (lf 9371900858127027437632) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925227) (lf 1130534364192292972) (lf 1925227) (lf 1925227))) (node (node (lf 14161191059) (lf 3309953) (lf 1153018270220681264) (lf 14161191059)) (node (lf 12282405043) (lf 9371810766343270563868) (lf 12282405043) (lf 12282405043)) (node (lf 12396716473473078755400) (lf 1130538755527983112) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 141303419363561) (lf 9076680864566774104072) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 13745439023113) (lf 918841537910636588) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362543157) (lf 8855392005370522796062) (lf 4362543157) (lf 4362543157)) (node (lf 778323) (lf 1044920335768289302) (lf 778323) (lf 778323)) (node (lf 2089211) (lf 7231799298206673846292) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4630585349) (lf 3457321) (lf 1153003976569520150) (lf 4630585349)) (node (lf 1035923583015338118) (lf 7084324427007554584600) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 96718788228421268288241712) (lf 7822284277342989189172) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 8929278100447367282850) (lf 1044936279022436408) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10537246859) (lf 3473761) (lf 6789194543922755797030) (lf 10537246859)) (node (lf 61026184060943) (lf 7379409283991684235292) (lf 61026184060943) (lf 61026184060943)) (node (lf 128106595147913) (lf 131954818023496) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507057627309) (lf 7305577260705321746440) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117108525703317) (lf 963877532842246168) (lf 8560181064089500958776) (lf 117108525703317)) (node (lf 101716973740181) (lf 123155772080156) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327135043605) (lf 85221547048972) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056519836713138) (lf 9076861008551869251592) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10268876937) (lf 954863187500105782) (lf 10268876937) (lf 10268876937)) (node (lf 499763) (lf 7822230229749414133804) (lf 499763) (lf 499763)) (node (lf 1728715) (lf 882795697320525860) (lf 1728715) (lf 1728715)) (node (lf 9445881521099197104318) (lf 6789194534027151147028) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1105927) (lf 3211577) (lf 9445480653445977653284) (lf 1105927)) (node (lf 3825508361) (lf 7084360455804573614104) (lf 3825508361) (lf 3825508361)) (node (lf 1614019) (lf 7379562420672666271798) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 1130533261996294212) (lf 16443547845) (lf 16443547845))) (node (node (lf 1171471) (lf 3162479) (lf 9445615762534310641702) (lf 1171471)) (node (lf 131403384971407) (lf 94568469331996) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535388872717) (lf 9372026976508780085344) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203907735727) (lf 6493992579054663139336) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 47830836387863) (lf 878307490923020316) (lf 9445624786226239815748) (lf 47830836387863)) (node (lf 65424767508503) (lf 7084360459103108497438) (lf 65424767508503) (lf 65424767508503)) (node (lf 12618104422856248672278) (lf 137998239399950) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17114783987) (lf 8707601870102859120652) (lf 17114783987) (lf 17114783987))) (node (node (lf 990895282651873428) (lf 13423108168) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1466523) (lf 7896161321232462676012) (lf 1466523) (lf 1466523)) (node (lf 14832804045) (lf 1153059504323035172) (lf 14832804045) (lf 14832804045)) (node (lf 17248821441) (lf 891794095449096212) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11208351879) (lf 3195205) (lf 8781478931584518651940) (lf 11208351879)) (node (lf 8633859947400709554314) (lf 7822284261949826400280) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1630279) (lf 123157516910646) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 138004279394384) (lf 15638257863) (lf 15638257863))) (node (node (lf 10671480967) (lf 3252619) (lf 8560118009296671146032) (lf 10671480967)) (node (lf 4362477613) (lf 98966515908636) (lf 4362477613) (lf 4362477613)) (node (lf 8707854107422429315212) (lf 1130504670667014152) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856716849) (lf 7305703361494888349704) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 118207768879239) (lf 864780749256523806) (lf 1071984262045827152) (lf 118207768879239)) (node (lf 135801968418967) (lf 7379562407478526738462) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101255881) (lf 137998642053140) (lf 15101255881) (lf 15101255881)) (node (lf 2105591) (lf 6789140487533087719438) (lf 2105591) (lf 2105591))) (node (node (lf 6510092319) (lf 16107462768) (lf 6510092319) (lf 6510092319)) (node (lf 12685058221) (lf 100067235512366) (lf 12685058221) (lf 12685058221)) (node (lf 14967038111) (lf 1071947981182058534) (lf 14967038111) (lf 14967038111)) (node (lf 3178761) (lf 9002749780780306956310) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335431) (lf 3440925) (lf 8781478923887937257494) (lf 1335431)) (node (lf 125906229436549) (lf 6641539518842936737816) (lf 125906229436549) (lf 125906229436549)) (node (lf 12819292319) (lf 8855446057362144362542) (lf 12819292319) (lf 12819292319)) (node (lf 1990885) (lf 1130534360165761072) (lf 1990885) (lf 1990885))) (node (node (lf 9597722763) (lf 3391829) (lf 1107975676206120996) (lf 9597722763)) (node (lf 103915460010125) (lf 8855401009271242670104) (lf 103915460010125) (lf 103915460010125)) (node (lf 57729796874309) (lf 9371909865326282195008) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943787) (lf 1153059509154873452) (lf 16040943787) (lf 16040943787))) (node (node (lf 1220629) (lf 734173610880778264) (lf 8781713125362212110384) (lf 1220629)) (node (lf 16308953267) (lf 7822338307344378200092) (lf 16308953267) (lf 16308953267)) (node (lf 1513271053890756680) (lf 698139315498287116) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 132507057856689) (lf 8707754990291166740488) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 31337759301641) (lf 864786796906020910) (lf 31337759301641) (lf 31337759301641)) (node (lf 11511056563710617616408) (lf 117658348077086) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 679963) (lf 1107970730551590934) (lf 679963) (lf 679963)) (node (lf 70927023792239) (lf 6125057704176870785044) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 4630814725) (lf 3506477) (lf 9445777883324803252246) (lf 4630814725)) (node (lf 3825524773) (lf 8855211858086892765208) (lf 3825524773) (lf 3825524773)) (node (lf 106115557171377) (lf 9371810779537410097204) (lf 106115557171377) (lf 106115557171377)) (node (lf 7047258181) (lf 1130534360702631992) (lf 7047258181) (lf 7047258181))) (node (node (lf 112710479093899) (lf 3162467) (lf 9002803832771928522790) (lf 112710479093899)) (node (lf 91277957943850287122169894) (lf 8264852999531353325596) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15638012041) (lf 117661435084876) (lf 15638012041) (lf 15638012041)) (node (lf 8855504637150434525356) (lf 9445399573259522048008) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117108525670533) (lf 10939990040) (lf 1071957873766563896) (lf 117108525670533)) (node (lf 134702591025317) (lf 6420241643651337650206) (lf 134702591025317) (lf 134702591025317)) (node (lf 117112149942421) (lf 1062934733606715404) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443662549) (lf 6051207673089068548108) (lf 16443662549) (lf 16443662549))) (node (node (lf 237595) (lf 918839888039215168) (lf 237595) (lf 237595)) (node (lf 417835) (lf 8264961094718503436332) (lf 417835) (lf 417835)) (node (lf 1663131) (lf 137999715794980) (lf 1663131) (lf 1663131)) (node (lf 70927023743041) (lf 8560081965106489327636) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 4764803079) (lf 3440955) (lf 792723699739787300) (lf 4764803079)) (node (lf 7046897713) (lf 8264952076524132401176) (lf 7046897713) (lf 7046897713)) (node (lf 1613893) (lf 8265006136212335362102) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 1130538759554515012) (lf 1892455) (lf 1892455))) (node (node (lf 1215997189164187654) (lf 3342703) (lf 1071947978161913894) (lf 1215997189164187654)) (node (lf 8781505959783715651750) (lf 7527055294175667142684) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344237589254090412032012) (lf 1130480481410842632) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040911023) (lf 8707601867903835865096) (lf 16040911023) (lf 16040911023))) (node (node (lf 47832447049751) (lf 963877533110681628) (lf 1153029265336959044) (lf 47832447049751)) (node (lf 93696104730989123407855654) (lf 7896017198347805163550) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430134423) (lf 1130533258372415502) (lf 14430134423) (lf 14430134423)) (node (lf 17114783959) (lf 9445480640251838119948) (lf 17114783959) (lf 17114783959))) (node (node (lf 2080563215) (lf 13691543628) (lf 2080563215) (lf 2080563215)) (node (lf 2056347) (lf 8855446056262632734764) (lf 2056347) (lf 2056347)) (node (lf 1826911) (lf 828753599156125734) (lf 1826911) (lf 1826911)) (node (lf 3187075) (lf 8707908119275567382548) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13356032135) (lf 3162439) (lf 882795692287361060) (lf 13356032135)) (node (lf 59926672416781) (lf 105563317338136) (lf 59926672416781) (lf 59926672416781)) (node (lf 12027736542807803314182) (lf 7527172407557188288576) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040911015) (lf 134150821412944) (lf 16040911015) (lf 16040911015))) (node (node (lf 11879440521) (lf 3449251) (lf 9076626843361478115376) (lf 11879440521)) (node (lf 106114751783085) (lf 7822239228152575868956) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966907023) (lf 1130512367248523272) (lf 14966907023) (lf 14966907023)) (node (lf 70926084186193) (lf 9445525674049088651272) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 100615985488007) (lf 900827138461597726) (lf 1108015258624950352) (lf 100615985488007)) (node (lf 9076653869361651925158) (lf 8855301933377975222302) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430052505) (lf 1071941933398343700) (lf 14430052505) (lf 14430052505)) (node (lf 2023609) (lf 8560027918612425900046) (lf 2023609) (lf 2023609))) (node (node (lf 6510092313) (lf 5829873772398985314328) (lf 6510092313) (lf 6510092313)) (node (lf 1564735) (lf 7896071250339426730030) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 1130538757541249062) (lf 1843297) (lf 1843297)) (node (lf 3326217) (lf 6789149499130388987926) (lf 3326217) (lf 3326217)))))))
set_option maxRecDepth 524288 in
private def p34813 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18a4315802ca5c313ac23844e989d213942e052df8ace1702902c4590cea12cc90252dda1364b6e3359260a5b3191484e52d78eae18da46ec5f90f7111fe84b88dd08fe4b1a96ac4af0d2911fe3bd909f0c92092c12e904d20be083433c8239046e1c7c1a782cd0d2a3df402c92bd213619a4259878b0f0a422c850909d08aa11fc3cf8731110e21ec3a752d390ce23f2968c9031182186243dc8b111f51fa63f4887aa59f240447848dd91ba19dc22c84b30f22123c83885650b023fbc0cf8a8c8eab1d5404348dda132422c46e8679209a092c96348dd80be11543c5877b0f22428484f90710cda092c12e904d20be083411b92bd0562426c23f86990dd2221c36588b111b94b364409262a5971a6c35f52c986e208e28fdc1ab23f54afe22b92bea4a315ac7f74755a4a221da3a8c7550c1e1d42963c79120e14afe02892bea58b19e490452c38a66150c232907ea583083411c52bf897211ca95ec2cf24054aee21385fd03cd4ae600880210cae150423942998a860512147c299051e0f8295bd1d711010d06008801d0a8a0d040a452b1910e4ac434552b58fbe21d2959c62d0dc54ac645888caa49311642589248a55f002c06e52ad88a601a424a855325534a9c9548164a557195c2a0924aa357115c8d5473b91d21cea954d29711094a9e336855309014a960d892a380de025a1c2c68100e6123a1c1c383079a0e120b1c06103be058a950c0610136003a94fc8f710194a762b2848ea53700540088186a53300440c4529791b6205a1a6c75f0ec2062a1a4c34d078a0d228eac07f23a94a562f68608a52718643a688c1120623ca948c5f90daa1ec28f0c42523c14a3e61e818f87ca0f9c5dc418b831e00740c5528d8ec2481a945c20b00960882533c39b071a0e5c53346c5898a141205fc023017e46c2360c6c50c3a1b02944c1d5022646c2943c26b058508a632d82288a7f14fc2e0528581ea00b211dc41f084608ea941c11303114a0630d861d0dc549fe89d913f0dce44f20f4c5fb03d149de2d98504a3530b0c3ca91a8907749dc41d527d8ca6241a93dc113029149e62f985c0a22b444c88a86e7222149de482890aa37707148dd85c0a4eb0834341823aa44f105c91352738b4a16a4281487388ae17442e9847490cb244c1e0887310c949c61b0926f921a214647f8850a3c7108c8f141d983860762936c4170dc549ae2938736a4d3240c4745267841e09bc0165265882e111a3efc7df10fe4982931c67124c3115423f47af85a21ebc371525f841a19fc31b525d8236157c298525b8bda141292cc67f00e208da92bc09700da042292ac4770a09494e3ef887f08fd494648187f8913322c444c524fa486224a926c9010fed390e252849919fd3606721832b1b01228647f88a0a497115c25d9249808e11ca399c6370f321ccc2e05247880610da922c45308c511ee22a847aa487240443f52418b5a16fc278523f96122adc0f98a0a9f2b06840cd81a71f2948f6036923b80e6141291cc077246948de91b8ce7032a339291bc1a10336358291ac07f0a0948ce229863f093e118a918c113028948be2fe84270f6d46b620f91aca45b175c23384f0a4571e5c2fa876b0f6948a620d87970eae1f343da41e7838a079a913c26d05fe0b8a912c5c50c05488e20d87b6a44316940f4521f994633543df8cd8829b132c3cd85f90db61edc1e786a0828f051c00a814c88a3082c0228659067e089a227c4510786113a90ec05108dd486e00787e38fc61f8290cd19f1165485e17f91c6a42b10943dc52138c9a11b2908c64f0d29483e1068236a4130834904520d859a482e1068685046d48261b78238a40f10843d952058ac6123a901c20d0cf208da900c5d709e947fe18b837ea3fb01440a451fb822606323dcc7970f71216646d8858a3f3083411951f788ae082c029802c91df175c2e048d79202235a3f4c7e911dd47d632d805308e147ce458887a905b04541f047ed8fda20b2053c1c9014d47c616582c707c147be2e991ed898a13c28f5c683047147a6106823aa3cf044c0c3413f87f6075a098c13f026200b20ebc5d903ad47962ed81d8a3c717ec0e280f903d147360e191cca3c31e5c2fc86e10f6d477e1068685047547761fa844ca3b721e4402c8f71009472e0e191ca91a323dc46851d98ba613c248ac8f71229475e4818876a3ab1a1411c51d391a223dc43c48a5921222928e8c81d116922ae482883a915322ec45547ef8fde22a28e7c8ab117621528e6c5db23970fd40ec40d38bb6034a8cdc619233621d23d9c7970f65472643b8903118d241e34d86bc91c3238438548e384da0b7a470c907121223823f8c7f111c5471e1f98446a38b0eb48ce51c3819e07628e0c20f04220f828dfc26d055546be20091ae903b241440e51bd87ce2f3a8ddc11b03cd46e622d845d0b8146de291855681a3034410c82aca36b0c5c13683f707c146ce1fc8135232d46c60ec81d507f205228d7c31506c146b60e2817103cd46ae32b847290e3244c21b87f58fea21c245fc7df117e18628d4c7a7234f243c423c8e5108d21064848840a34b044c01651a3838a07a2411c9091045468648888279176209a8cfc909120d46761f88446a337240445f5199920e242443440d38386034c1fd81d88fe71fcc41041d7838604dc0eb51978386075a8cac4cb0a05) (ReplayFast.packedGroup 6 0x422c24e866508aa093c82688e920be36fc6de92c70a8647f419b833b23e24b7496f909f254e154c398888711621e3c2c588cb11f6428454e874d8d161ef43a652df841a0dc43418234a5bb06e4543855312854b1e76d800d04c641c47f792c91f5206e4845849d0d0e41fc2608037150e4b1c2a9909e817f3fbc76d819b017d49362628502926f083411c823706d247c205fcedb001a098c83892c91f5206e48458455093a093c8268809213e4a9c44288db102e154c10686871b7a24dc54384c10a86014492682370466186c1a7847502ca043c01681450bb602fa926c00d1db6093c82688e9249a417a964cedb211600cc0cb92c9258e427a964c00d1db6065c24e855326054b1e0068edb093a093c826820d04c641c4474905f06e21a0c11a88f1253b21fc48087f7010d20261068808a5271a1494e52518dde227e3c790a08a8f241444f453f8a8e14fa926c2cd11f1485632886baa12f14dc52ec45308c9250e3bf909e91f30b3c28348f1859e4b72476c66524c1236610688d891d33b6c130800c91bf017446f820d2099237e02e805b209a3fbc46cc36f23a9028e05185c091831e0c85048098d064b2234bd24d1011186634d86ba8ad71b8490a400da12e1e440064569836a4c2a23fc56925bd11e603e92e6863f13fc2e0405788b201f42b5848e801b41c4006904d00ae425c33b847f0922116418f8073091e49442a69205213e19bc3c2909d0e621d4c479890311d24cec995907f1f520cbc42b431f9db60034990904c801b015c84b867708fe124422c807f091e41c4973878b0f0a16042b98fef213a003476d933b265641fc7d48349065e066429b8a5a801b425c02b807f240a427c9738fef06ae4274398867708fe124422c848f0aba17cc2a6820d25da016c23c909b0cd21d4c00688fd20fe219c621881925d1003684d909d213e1cc484b84530c8a0c7c0068649213111e684b805700fe4af412e905e863f42743228453213e1cc4850909700ae19dc22c8dbf21361ec4334879f14e6250c94986970c6e0c7c39b400d8cd21a643a988f311fa240c43388c110321864006816480af425c02b92c688e71c6434a405788f211cc76d8071209a01bc7f78353211619c402b8455212e1dec3c2909f213a154c3988753266623e2239c47900220084845847f0922425c24b907f0f221dec3c2864d188611cc838909f213a3ea41a485890ae60694197824b14ba41342a9807b1fdd233e15986710412115446788d911be23dc4338883105e2044241822f02be0382467c6990dda1b2a461c903119d11e684b879108f120c626285c088f341c4845847f0922425c3bd8785213e42743368731266e3b6c23c905f26563ea4197933b20fe215c473890111e220c433c8673209a426c1aa92ee90631e1484e832f21161dec84f866d08aa4cf4826806b06aa08243bd909f0f0a4274398864510ae23b447388db1202230c41888f10c3208bc977874f0d2e0ac484d879d0e321b8a99ed2e50a174af4283c5070b62142a23cd0970f1642842188245209a19e484b877b213e1e1484e873108fe1244106823704724cac1a78fa9065e11e442b907f2677011c326924b0b12025a42bc6450a6e1cf223cd0970f0a427423f849126563ea419782b10ef6427c398866d11da239c47488db1202240c40788f110ae4bbc3a9839f213615342a9847903260b6c7f780971efa0054070933983ba062299bd07108fe425c24b907f0c9a097482f824b209a19e423f8491212e480c99ac3070d294cce46d888509054cc606f932f92022022996c27f0c82136c975532b836e4c2a621c64d18854ca62f78608a64f077c070532580160582991c5f923714afe07982369887150c95f485b9212216c1e047fd902e236c3fe447fa12e11fc621879100e601fc8268edb2643092c838531f86b621ea98ec41b0f9e1132983ca25260e292a2a2c545249641fa621d09708fe1e44621531ba5f24b6a983c42303c54c0e0199303010d310e845930700de01c4621904d20e23fbc1a984bf261f1dec9874c4380de3fbc0468c42a60f422c76d9071260e01ec125904ca60f41c422a80571fde1dec3c2909f213a19b42a98357254e1cc443d460b8c164982981c7ff10ce222423ec45508f94aa62a9835725514abe957816088ff11fc76d909726061e449739306a63308348ea5307a0e219dc25b8fef262e025c0218fa903324c1a98bc459262b160424753138eca0e0a988c1a9012d4c3e1c1819d14d14c0e23f8edb212e1e4425f908b260606c483884550ef61e1484f909d0e62025c0178047008641fc7d48645065e14dc23287e90e794c0e25f9302a61b0fcc15253039fde41c4981819303323ea4985c043012d4c263bd8382a6074c0c04b8043260f1e14982cfa920e242741a4832f14b14c0e7f7908b188741c43bd87850b0206dc84f909d06923ea42a9832f18854c060ca8fa8a5ff115c23952fd85764bee93092f981be4bde94f8882a5eb17640ea52cd90ee240c03592cca5e70f1c16e52e1882a0df41e284469027240440952d988ae0134970487b910e21ec3a945458a86151496c907ea5e3131428452ef8f161dec3c290a1213e42743cf87310e9d49461aa835324a2427a976c19f25ce3fba975c6990d55466e34c919aa5d33ea40888164a5cf19dc22c84b325394b961669202a5c7)) (q (ReplayFast.packedGroup 6 0x16942d4850484731cec0c9908b000a00346de882108ca124424a907f08ae011c11c905f25a6025c0808fef003a06547d4854323fa11bc0a2833b23c908e60068249047120ce32992d888cb2084419800d2116199422a800511e63ea44788fef25a641fc01e878908ca4272479c8210e76064c002804311f623c6410823925ba422a431c41d2369208611c87059db641c211cc73b032600348458005209a01c496382388a8b011c04b446390420f0445d8862847341344798fa908c608e444388b11196003484586650a8a1c1216cc071041a496433f82d505b24262231d071000a3ea402180710e76064c006908b0cca11542a2925320be4cac25d810101fe41fc7a98f7d0076026c0ce88f108c63fba479d04d001a422c33288f30472221c45888cb113f413400688330e0b1a2c44f820d000a003438286ef20be426c16792588473001440b909f00e2083439d8193001a422c332845509024a9c2a68fef06de08e4119867f11f2426a479c73b034641c2419c005001a18f431f909d255641fa40bc07110111d3643388328e77205c8458005036e1d34248800d092a41fc22b8543243a492c311865324423fbc955909d0a8a1994954904d258641c43bf909f0aa60d6c39892ad0ea6043c47991fd12060c9439d52c3801a1d3424892a91b7d4886021806f24414aa60029289836e010c8f55221822648c401680c90bb6428626484f4a13308e443bc36907c1118e4408887120622c443b880311964b0c231868b2462133c26d86e5039642623a6c005036e010c3a6904d1db641c496e88fb9fde01bc08992a50afa161c8fd83a502911d362a28005036e0034332845500e2488440492a90f1e1e24995909f1fde428484e857d0b16154c9538731153a221c45888cb11f61d32910c00500e241c49108fef2512417c08080ff1ea63df447881df0136203644188f7101a0372944d25320e148860028071036e010c6de811324a6417c952857d0b0e040407f9283031a48c420f92212511494e12f800c8a8b001400686390c7e15124a1c1cd016121fe26284f4902f0014006908b24a6125483f92ab213a21fc40b904d1f5219949698fef0222250c956c7310aa60d6c956525390fe205c826908b24a63fbc96ec00d0cca11543bf8789213e42743988553263e4a9a929d08b1f520014006866508aa494c84e863d25a641fc01e84658a6e1192969c04709764a92929c78910fd1196232925310e94b2634d9194902f001443f8071211600340dd8817258f124424a9251812e011c83f481790fe3ea4845800500e2202484f820d001a199422a92a91fde04442a992a7110e221445888db1196205c0b2834f047219fc928909aa55300140dd8071041a0034332845506de08cc11c867f213623e42a68481110e22c446592518f12427431e92510d1523e6158818b03ba03bc7be92db11d3220c94f80e090ff41c47d4800d2116199400288e9092a41fc955909d255206c47f78111258e427c6df8005041a01c4341823710fe03fc47c52c78e620d5c2a992ad82ca1d4c9698818a55341c40068dbf001a0014845849520fe011c24891eb80e2025a474d071001a23a46dfc24d209923a67d4800511d23fbc0d88dbf20fe422c43f92a923d63df2954c0ff000947ae01e800d0c7e0014037866508aa23c44408887120622c443b88031196118c34584cf0dca04047a981cd0136136c84cc0af213209e4360437b841a0dec8f548f1841a23c496d82370cfe426a6dfc005255612ec98248e9a0e23ea48458005022236fc84f8edb209a01c4474887e9db7093400648e9a1161a0c4744dbf88aa4aa2474c20d047208dc1a782cd11e23df444281df11bf236c40b816090ff41c400687fd84be417a19bc777089d08ee106823b03c5058e1ab92ac806716dc2b64005801a3b6c1319071000a017c46f908a800b3b6c006826320e2093c826800511b23fbc0cd88e920be003476d824f209a0834002807f0d0a08dc167909b04c641c4404909f23aa00cc0dc878f251a4284377879f060e2aa2019c8e920be003476d824f209a0834002807f0d0a08dc1668f7d059e0ac4131907123aa0da41a788d91fde11646de8fa9022200cc24884a3091e41fc2a685610aba0594284811d102e133446d802d101e013406f809b1ea500ce76d800d04c641c4127904d000a23647f788e920be083403f8685046e0b347be91d5069e044401981df02c21ff404340bf8562037a002cdbf1f520034845866508aa3b6c24e80bf0a9a120444188f7101a093c826820d04c641c4474905f037200147f7836f00f6479c11981dd05620b340708f7c800b3b6c0cd800d2116199422a8edb093a02fc2a68481110a236c40b887f12021fdc127904d066e01dc7be8087000a058a19bc00d2116199422a8edb093a02fc2a68481110a236c40b888311ee2034127904d041a23a482f8337000600140b2834f04660ac416680df1ef936fe76d803303420cde845800d0cca115476d849d017e153494e8480817f003476d908b093a093c826820d04c641c4474905f017e0dbc03d91fb04663ea4478803310fe220c48088f70fee203419b8193010d0cde474905f001a3b6c127904d00f60834131907106de08cc1668f7d0562062c0ee80e0817f3b6c7f7819b001a3fbc9648fa91db6098c83880bf03720d0484e863d003a) (q (ReplayFast.packedGroup 6 0x58494b800ea5cf011c972c48f0c364b762c492fea5b7077c7f852d98bf60792963d08d24b2093482552c583be3f92961c1df1fd14afe26b92448c17182c92252a98c921c4434a52a7a09641bc122905ca5433dec2498f78a36b46d483741e983d20372949d08d2096092482e5291a54a005403781b111ed20be417822ea4234844846849f20f949ae7aa849f1e9d498e3008f878f1e3e1a92ec67d091d4966839849920dd494e7bf84991ef5494682e849920c148be7bf849f1ef148ae827849f2091488e33287072443498490ed24f0a3d485e38386f72149484e26b9232a42312642499080a413133c26b84d920fa423c8fec65308e147d638387012145479608988f6a3bf1dec3c287370c6d47562d785b70a09470e266802ca36b417412f908c9f530e241a48fa71ea23ea484846a791861a9a8d8c0b7005946be3eb844ea13f1f64227509d8be2468a403c6010f164252102c09b039a00e405882051056201a84dc5d507f2076284cc5d503a9422e838907f849a097c8225071a0c20914827505f8a0e41361678fef8cfe483a7d4c1cd1efb0cbc5774f539f3e07347a44edb8faa113a509c601243d24262f686c4920b0d3c0c549038bf6109c8d149019f5612647d348ff94f628ac0f78a1291ef06240c6841f0bf6468a472c685091d236e33b848e8ea301ec3a848cf80c6233a45dc1c3236108ee0e2823a917312e499d44738ce611ca458c6ed265922be22a92a68f5f1c6c3d748ad8bb6470a10bc207042d073e0df81ce912f0e2c8d741e183820782117c209045d120622a84808f471e543d147a98f2a1ea23d2c7950f491e863ca87a08907115424147a78f2a1e9a448c8bb1171219e45d88908fd7219c3f5481190ce20423ffc8670ffd221e4588886911b2394446483791ca20da425c8ff1095217e482885e8fcf24143f3488f920a223a2d1c9090b452136484884c9057236c415486191ee225a401c90310051f7648087dc8b4722b42d1485f915e168a1e0c85f0781217643083c08fcf21741e0400f8fce003a3f2c7e5001d1f763ee800e8fd71fac0074dbf8c5a1af26dec1c325e923f603292da868306e41a0438588b20e12114c20b045123ee106925891f31e64935445d88ba4972479c7972521237e0359262919b115c90e48c1882e485a410c7972445206622b9212902b01ec90447fd8cf2484208ec1c702391cde3cc873684ef083c13b47b18f2e1ec23dac7970f691ede3cb87b6846b083411a41d38386074a0eac1c303a9076e0e181da844f082c11342238416088a112c20b044911be22b846e88eb115c23a46a18f361a82247c459091d0c8e10883228a6311742984221841608820f2c1c503c907ae0e281ea83c707140f1447188ae11c2236c45708d90dee03d837a8ad717e42b540578d02015a3f0c07b25891c1603b92e48473108491542338f2e48ba0b2c07f23bd019e22b91f4801b0f541e7837e800b0034002806700de0594845823900ca01ac7be904d041a1c143f080ff20be097c838836f046603bc94d857d012d1f863828165211608e4035904d00ca3df4002806700de003407f875120be0dbc12f9070846f00b431482368ea308340c580ef04651c1600281b100cd185e0b4802c83d34cbc43a416582ca1164002806700de4a4c0338565001a41340b280050c2e41c4466800500ce36f40f446179b7e00321b6c06f035e025a0f4c06f035e025c00a818d03120db40f44165896a0012033cfef0e0a41c40ce870520e200140338fef001a0594034806121163df434287fd055f01c410682cd046d0596002806700e2208424888df24a200140338071104212449958453001a1c14838800504721cec84f8fef06ae198c033868500e211644108491091e157446f854d041a36f47d48111007a059440a88191206219c3f088fd0ea61d4430b8731001e427404c82af1efa4a847a98041005a08ec08e81df063a2882157c0050e76427c280909b0f3e2302154c2a9078e0aba478c5a90a11237e11c80670d0a001403884591042124498a489f80e2083411b82b101c11c16002806700e208347f7800d102e427c33181bb0e0a08e422c868523aa12d411b834f0ad2025c24782b101e63ea40178047008215347be811120fe3d4c04d845301be202c408890310ce1f8447e889f25411c16002806700e208347f7806900c2422c7be8685257d019e7f7904d00ce1c123f1c6e70d15019e0028067047201cc25a87e3000a15a498047e3800a00343f18f7d119b03fc46647e3800a019c11c873b213e0d6c00682090fc62336124905e8fc700140dd8239096a01cc2b4809702023ea401780471ea6044483f81df08a6058495087e310291c16382904c913f185c3a948219fde208400281bb04721cec84f84b500e6003444f820906b60924995809720be3ea40178047008203fc088907f1ea63df422992a1032a077c46f87e6913f00140dd800d04721cec84f8663096a01cc826820d0d0a08dc04b82b1008203cc7a98f7d0136037c4088867119a227a410c00d000a08e439d909f0cc612d47f7807308b241c41268357209a0834342848f0a9a1584929905f2656475411b8fa9059e0b2c1668199022214241c08f7d02ca133418e8815103200b44818867005e011c02087e111fa41fc7a9875308a6185c950473b896a11642b1838488cb) (ReplayFast.packedGroup 6 0x4b9c084905910660acc83a88cf0e0241dc0b186730c021a5438b907a900f120c100800f252200144178807092620a482492c52556310c0ce9055069224047cf4829905e0d4c4144901a5b20cbc50f4829905e06740ef92d926122882403c061100e06740ef92a702023d4404d878b212a10cc1019321105120be002931f1fca1934283824508e63f9a241c201000a4a44007890124b2120c96348118b621822241c1df105e226c0309211008e25fc408810124a24a4c159824901c24a7c441848292ff077c030809b01ba4cbc94f889311062bbc24c84838906154c4bf4aefa11a4824344851d142718043c7909492ff1dfc8544901a422011c04b801d105e4b1c03083532116093408092db1022067404d80dd101e4a5c0b081111202150c2c981450baa22ea44dc6670ce24232417d04b0932413a408cf5509323d42100c00f25220014039838511b64974247865f0402018404b8047008248ac935809b10220aec44d80df06b64a7c417489ba152127c8434811a14a127c84142018a8a4ada0b1c0e10a3a204444d415d808e01cc04b400fa522003c0ae81b70376058c7b68f77011204047ba842f040225fc5098f7f0cf21e1490792c106923e0c20e832f16b230cc22787d7088e31141fa81f115dd284e7bb88e984be3dd2100cf771eea09147b94163837606dc509815d001e01049488005170a0224080820111d21e140b183491fd23f9c620842f18662e263c5844e91d301947d68b89208e4b0c47490589713077c96c878506922d641c6839716d64b845bb42019fda3e9c83781df254e08043c2834921220cbc5ac4b85837606dc020908500e20404956800502c7077c0b1497f83c6107c21191f882c7141c8ea92d90cfe25fc90781630db202ec2668b8b170a141428985ed17114ab67f48ff104be3f9a93ac6d9241d42160dd8101016141c61fa919691d3237c15988e89f5b3fa47f282451fcd3d5e7f28ff104923f9a7a9c41f03c5284e0ae800f252201cc1c288db11ca06ec96c8f53070604045098b6b21163fa483c835b208d284e84592c2913f0c6408e423ba0de124c836415d800a4a440ae800f036e06ec11d931f2542077c03092110326141c3398f5700e24af490792c1113e1b64370834f101e4a5c2c7878b02c2113c0888a131f593d5e002815d2522003c0db81bb04764844950931f00c2064c08087850ef64a9c2498fa5210e412484281110cda4ab211dc07311b6239497a849f20e60404838415d836e0572100c0710cf208ea0aec15d001e010496e415d82ba022494891d50a0e00140dd925908ae003c020858908de040405d908b02c7083433f92c1005a0c7408e415d801e010497240b1a11641cc823824920b1003e0c99291000a003c0db81bb040205740588f3b1ef23db426b81cd02c52c662ed81d482c711940ea91ed163102c6948800f036e06ec0028193040205740b192ed000a06dc93a8507016213540848f570c9211ca976c0052522003c0db8193037608040ae927509ae02c600281b725da02c293ac0b100c23d3c7d2907d0136044401c81df08aa4b643f24163800a4a4400781b7032606ec100815d016201847be930b1eaa3d4479e8f4d0cca04440ef926102c6093444188851eb23d2494f929700e203840b082b1069e49d2985c005001e4a440c981b7037608040ae80b11efa135c9764b4f969e484a976c46525b247b40ef8b849efb01847a7908120fa026c33281df101b203493040b19e7e3fb47f59305013600ec26b806501622004402924310f2182a0aec073070a236c47292d902ba3d4e7bb92ed1efd05761c18f5300c24bd44bd8b8716d605749858f7d1ea94c2e229809b00761f924bdd2c325b6093496247e581ba25ec3f252f5a5ea4122100c201245e4bbc9504201a62a4c7c030930b09263d3c7d2809b007207340ef80dd1016203c401882b0162143c100530b80c241f47a8930b0076135c04d81df01622004990d32f01b94c7e7f684931fd54c5603988db11ca49ac915809b0412018c95b92f508a6127c01d8fab25b6044406e87e5a53e1f9297ad081049a41b295bcff1093e3faa95ac03b0cca484c95b8480a3b700ec909866525693fde79f8ff11fda3fac332806500764ad49094fa9859e23ea7c9c86110f13df67a6824d1e913d4e7f88fe9049a3f925a7d1db0161003e023800f169e3cec0db81bb25563db47bb8f83069207341978aef1b7a07542ed846e969f003c94892f5169d31067c98fe9065e3fda5a7c005008e06dc0dd92ab1882141c23281d525b22d3c2c285ed0d8a11ba5a7cf7d03260224084904d00ca077c55b8b8903fa3d4c5bb88df0606220c4428b4f253e4a5c11692ae9efb0d247c98fe91fee4c147be4c4186923d448378fa7212248247d4832f03aa176c620530b9ea207347d353059e7e07347c95303a0be0422980c8c50d1546ae329887e8a9315248d552f5808e4b9603992e4a5df01cc46d400f808e003c96ec64d25b94b9e2398506801f4a4400292e700e601c40079252a5cf001408492e71efe494c0dd88e51eee4bb61268f72a5cf4a4400292e720be003a165c20d008e115c925846f0c36483c96082cb058e0e0418e802d0992029a974cdb91b761702963cff109323fb2007c1bb24b206dc0c992c708aa12640328ff11eaa413c7d583530222077c04d80390412)))) (q (q (ReplayFast.packedGroup 6 0x11dc0f480d882c3002c032800508ee0364038800f0922199493088811106490c8eb929f118a153c0b0863f0d161b9438386f103d2418c832867f0d36483c3f582b11f420acc07081b71fce077494141e980e2417a0b0c4bb08ee01c4836905f04be416a087c4770a0d026631286ba8017003c0f4822f021e15146dd8db9000a1c1c31f80d900e212443a688172126198c34588c7118a475c997881302a23d4402085070cfe23ec16c92c105620d3c1b78fed00c2077c06d80990006002c9198161099e13540ca908f1f4e0a8c0e880d48e9b1a1c17491b481431a7c05082768a6b1c4c36043418546133c36042b380c24c9a117c4b5097e4232087c0d900e2151482f905c81b3043c7b9800f01b23dd425f82491efd059e20c844c821f1eac00280d9001e059c822810f097e413a087c0650922199438392612486231425d810f2091059e00784bf001e12443d588df11121d34441929f0ce2019429a816705660384117824925b5059e00784910f56001406c85350976059c82d422f845e03820b3d0610c7e237c92188c5110a4a5c441929f1102475c338868b0a9e1b94378906320ca1a6c3f58fa102ce3d5c03791e482cf1bc4832806503be038406e82b1045a002c0b3855320d219ec1a047eb807a491452e84cf0a6e485483340638566018c04d803b09ae037c405932f1006224c05982f90a351eae00784bf01b2003c25a9292845f0774482822e8a6b1644007448389aa48ca133cf930a3507a625a848282c700f404d84d71285036600784bf001e00142a280d91ee63dfc7bd84bb1ef2124408081631e75043e31f868a81b315140078491000a12ec06c904f20964124032866524c222048eb815102023d2206cc49103d2099c248889b08aa237c440888911064a7c92188c501b2018c08792db01ba026c0808f54821f124408088df2486231444091d711363fdc7be8151021d03660dd874d00c6082403781010f56036406e809b1e9e043e31f868b0e061e3c7ad40d9a3ae018c10481dd0312062c941810f069e08bc06c921b0a6a3d3c01e8f3c8a6b054401c8fa484cf14d446f8885252e220c94f806304ce41cc7f892db033a0d4c957426780c6093408082668a6b237c441929f11121154031820903620404133824d0f5507a6031908d20fa093483781bb0a6a3fb40ef81e902023d420f4c09b03d2054229ad07d211a018c104806f020214d47a847ab80de04047aa809b01ba07740c49283021e3eac01c87ea8aa30f1c0ec454f8c761bec3454545896a003a29ac4530136054401d8875265e1f7406e810f2671120e25d907c86831b9438186e30f5641aa0adc15b2435058e9668150813b174c277400f813a01c400780970082058a133d0731e9a476c836416391ca4c0a0a8c03b24250276948809d02a2058c00787911ee63dbc7bb8353261d02760a88163001e4a442a28829001e4a440b181510682020c41788df11121d34441929f1102475c33880650d0e120c1c4880725b220343c3834f045e0acc6d68da904ce419c0ef8195106a03745c38fa1000602742a8854f1886168c82d85350c8b191452e448383be120c07082b3033a4162417c7911f5920a60a892ef06821e44953434182a2058c0079291068215167f28807033a1e448234341a522003c0b1815125de0d040328005020219c446f8881110622248eb929f0e9a1514403850725b219cc23987190c3a20341a7822f05621b8c2fc876108421ed43c68382901b20345c3815518c920360ac815716d5151679f809b01be0aec7fa84730c7219347f5803b257d0d067f68db92096077c2a2819d0f2241ba0a8c1511ee63dfc1a082491ee90d060a88f731efe4a447b78163001e00141a08f7b049a3ddc46f888310c2498c28f87031f0d142e2a192fe868301cc1268f77020215a404b8f3b1eda011c7bc8195039a135c5058b1915050546002929102c605442858f5700c2003c0848041252602c404b880703be0654406904f208a3e7c33287070682498482a92430c7a4c02406c06111be220c442929f252e0374070800b056608b40b385530efe41a22a2ca25260e078c116841f14d1142e007810102a2058c94880050a1601842a28829209e4b147a4866501362032414c0052522003c0b181510a1604042a2880700c2237c4418885253e4a5c41481df01ba0384005809b045a059c2a9877f1eb120a6030897b01ba026c0ce8f4c900f077c241454580c242348258f51049a077c04d906f090603740ca932f1f4e224c021920914261462285c00f020205440b19291000a3fb47f88fe51fee3cfc03288df008e026c441929f10c2037c06e82bb1fea25ec28581f50a3e146437d84cf23fa3fca285c50b0a362a2c26c87151fe5142e381878f1ff5120e96c8a2482a3058c0079291000a01cc04b802f008e010402192d90906018428581df170e25f40a887e50136065479e450b83be2892241cff11fd63cfc982809b09ae2d3a0b1c00f000a058c2418f7300e223942a292a08907058c007800509061e440b18005001e120c97792a10c9a3ddc12292e71ee9120e929815d245d058e007816300e223942418071012e010428581088907058c03888e5001e00142a2921082c7120c3c881628477011c100c64d08e1058e2418201252200144038fe9208e08ec83792c300c2011c3268471099e) (ReplayFast.packedGroup 6 0x98412d90ed22964484857886380fe1a1449b84af85260ce411040bf80723cdc04d8059095e42bc12090ed00fe02fc90144af80723cdc018864f044a09e405984cf095e459426b917e895f12bc238406380723cdc34b918700c64484382882ba1da092c407c79122951a5e03c80391e6e093c13090ed241a4482159c03900c23cda14fc227044a0ce406dc28d07c1018e01c8f371d3a3a6c123825321da42bc03b880680c319ac02f8031253a498201ac0391e6e018c857824121da094c890825b230e1c147c7805904ae452c3f09041006a463406d864d22ca066c03082b122fe12841598697010d036e01c8f370e0a3e3c02c87e1208219e48c6819b03be0184158829f25820d3c06d87f7010e124499a40618fc2410401c8f3703361c14901807f22e63e3c01c8f3700b245fc24d8060900300e40cd8f36853f46343828f8f00fe45cc01c8f370fc24104158917f093623f4441929f0565018e01c8f3705b2452c03190ed049e091c14f42d980723cdc12e8263053f44848c3829510b1018e01c8f371d3a3a6c14f912104c2018a14fc29f052a0894945861b0c3a0cd449b91f1003608d413b836b07c1018694e88fc80733a7474d80392242218c8a580610082200425a84bf230e095412490af21da03ec16c829f86720a7a400c0610082218c8a581bb0072448404b807121da0924031c791230d01868bf803910c6452c0dd8061008e12ec92b4061807244847b5880f20824594229803b09ae23ec4158f8f01360184400807300e245cc876849300c5200640790411ed6218c8a581bb007244842b480971fc2011408890af040e09ec3ee8801016520ae431914b0376203c820803900da15a404b8fe1008a065441590ae91f700e48908491096a12fc8b9918700d21c1c1bd480f9ed600e489092d322ca203c24884bf22fe461c26b81510e0e099a407c03922424a94022880f215d218e01c912110c6091487648e98f0a4642467c4bf008a4a92431c0392242218c12f91869173196411348638072448474e8e9b10c60944857489b862e10741c0488582da0472431c04500e2201a42cc64f044920be29292789027175c43f40db80c24cbc409932501b520ae8b2821322423dac15484f304f6135c51d480f84aa08f4128918721da1f848a5429f853e0882403c6790c9e4b04907822710c60892165c65b044d08161f9844702c70f3c1554039a2fe081487680ff1f1e00e403888071fc204047b582cb22ca127c2498163230e45cc400920308f24cbc15882b320810b2e01c8491040a43b403880ff008e22e49698097230e06ec24c82cb22e615d44724039840a43b47d4918d00e203fc7c7803922e6019447e88811106475c94f886102023dac04d917f01be0ac4901920f230e186c37881510a3645942678047097611c23f2c65b044900e640780ff1f1e081487688071fc200e404d8071096a23942b292d92082018408881df12fa1f9211dc2950449081611d8205097612d425f916522e645fc8c388df1102475c0a8880f82023daa102c23b100e3f84080917f101e452c0dd8205230e20ac0ca9041254a011412190ae90573f847b581cd1416090c0e990af07f60fe4414c0450441203e8bf8205049a461a11dd17f0922203c8c382058f16464c4038fe101fe3e3c0808f6b0c021e448a581a30866081426784d704764592407c4910932127c8b9916500e6011c04b81bb049a452a403c043036e201c8b98073096a025a403c04301fe3e3c032810122fe3dac407882921da3ea440388fd231920a68bf880f01fe3e3c0808f6b00ca010c40388de901f1264249918718864592403c09b1102220c8eb929f01ba077c82092a525a612fc8b28151230d1fae2fd81e68f5704d41fc874d8bb6465a27cc84f06c113ce27985a909f115162d2850281b3044c9429282801f0b6c7f7400b800a003c06c800b0a8a3dec3a68f6f00d2124425f84bb1efe3de4332863f0f563ddc40b8f85115e154c92192b5118a3cec0808f750e0e1a2a16cc2d90a0d1eae005800f01b2151428384bf1efe3ea4474474d80160364038800f097e3dfc3a6867f1f524b047ba836f04be3dda3a6c5450a0d182e1d384468a3f1054224439f8076135c1bdc51b112a224c8eb92430c150ade03288fd056e4be21a0c7070de24192151c317068509d6341920e845f09d431b42038b5e16dc2844161823a00b2070c8c70d15002e00784bf01b2038440b800b00ca0014038800f092212ec0b0822f040619fc47d92c105620dbc1a0922321520a8c7f8434180ca41a47f382a385664bdc457420380ca080c15192170cca4882101d06120b64194332863f0de24ac447e4161801e12ec070800b00ca001406c84910c0205843c790ab211241ac332863f0e0e4ac493041e98b6a16fc28240e1801e12fc070416188ee07a2070c00b00ca001406c8071001e12440b08dc31b8241cc070822f20c210bc08482a30cfe483c96082b1083a0b54101837b06ea42a41f0866d24c2220c430851f0a321b941a091f484073fc496d819d0566080c415880e8547429490b921d11f903860058065000a003c2488601215608bc83080e124c219b43bb90a881c310bc00286012156003c03280d900e2220c442929f10b20254087867f241e4b04158834f056603847f881dd03ea4a0c1cf8fab065e1e0c853422f8016)) (q (ReplayFast.packedGroup 6 0xfac5a34bcb971a28940f6880d17ce2f445d68bcb045a1d2c8034be7a31a08b456e8c1117ce302443b82150e964a2c7fc518da00e3ff41758c110e9630228c3c79507d60c5411687e7109e0d728bfc3f5170945ce3ea8b84a2cb175494a514b8f9a4782270c4e10b32180a3f9c3f50895073e41f87f3039d448606491cca1db105c182844ca15f1b1c23b850ca1530c0c8e250a784d60bbc1445097898a13ba849c6d9212303cc284508b8baa42263e593289feb13347fa50878d6a1abc31b5085880e1e92305c4150c15420e07982dc9b531f546d44a25944a2e32838c97b0aad417e1fd80c703a604a409989370b52022401692671efa415607f80a69fef030c7fb504b84da0c0407986e1084a0b8a824c39705fa10da820c6c90f4d3fde05c802c9feb039c0534ff1862e0d1a7f7c5b109e93fb632992fe9b7307dc6594a25944a07dc6dc8cb2944b28946414feba4de1e927f2c67f04693f862ea91969f0f0fec7c34fad8db20b7a7c7c241217503ae11880eb05b93e1e2ea89369f0b0ecc2234f7d818e3df27c1c35d03be0af27bec1d31efa0aaa7bccf7b05493db620d87cd07e60ecc2254a25944a36e47bc8309196607c458d83f3088e0f3c7b680c703a608147bec2a502663dee32a82269ef30ecc5124aef87e60bfc5774f738faa32da7b7ccb303e22c6a7b6ccb303e22c6c09a8f589ed708b41af4f59818e074a7abc30b1ea31f5479fc3b3089d3cf609d83469e7701dc0164f378d9223826dcc58f14492dde2ea8b76944b2a340c981ed03ea28946dc4e9d8d6e032c1554db9996636e449b8b1a9b73175458d4dad8fae36a61d7844e98cb106c620c7cd0899238647087a696ef1f6494a4a2587e60fec91f8b7703f207bc5124b7794ea07b45bb4b8b862a08b442e8b87908e0afa5a3c7950e960c545a34b85882a0ea42254a138846284a5b5c3cf054d2d6620d87d108992d3e0a09196968f21943d44b1986062bbe20b844c9517105c1714a838baa41c252ec74b0f4928861f585cb015a287e09381ce942703bc84e4a0b81de0b8a4bfc679046925f6022809692f722a44884937818e0762482c41507424672480c04f044123ee20981e10f4a053c3a4838091d32d1c0568ac09103193c11148778baa472a431c2230442186c008920e905717540ec480f882a0e9c2254801883a21dc173469f83524a0a322c64f08fb01141124115896e4bba057c0752349016608a8322807314dc322403580b200d4007803921d9003e03b800e807300e479b824b049e02ba02cc05921da00e479b847d0496452a34bc04b0449142e32c8222895f193496a447d8f22461c02c90ed0072093c79b436b8cb6200214fc04f0d2d016614f9187101e00e479b805904ba448216cc011044d0a7e01c8f3700b20984890415b809a11ba06ec4ad0a15036e32d805308e902fe20a91c480b300d433f8f8f00723cdc74e8e9b059e483c11a801b0022016438c918704c6096c8a590af06d60da425783e1051a018634f827680b300d4167867f046a00e479b80590c3a1b8c2fc84210f6a01848c3864f017d018601a82cf0cfe483c008823500723cdc74e8e9b04c6096c8a590af06d2111425780db0621016601a82cf0cfe483c03d807f002208d401c8f371d3a3a6c02c918704c6096c8a590af06d60da414f4059a2e6115482080391e6e016403087912296095c0cf90af05b23dac018809b010e1fe43fb9243265e498423e80dd0c22056a030c0391e6e124424b80610d29201e08b85309003014c97f45618ac215742e045498a86233227dc0510a910c7e27d831e8d2f193c323c33d044d15ce3239244898f131c35042b38cee1a52149c3170701018e2b988da80c319348b24035a31a00e479b8035005e01848c3829300c63dac026804b009245948578fe10482094c12b864721da44848a587050fc23e3c82080591002021c3fc91d714ba14dc47442938022005400980391e6e0a4c8b284a122fd0a4e01c8f3723ee02fe3c890af04ae452a031c061230e00e479b806322420974407406380c2461c017801100723cdc41580391e6e1c149018f8f0562016404d931b22e6018c04393310fed018e01c8f3708f20aca030c02f002200e479b824f04c6098412d90ed229644848578053009e012c8b28fe11ed6128c031917300be0184820836f23f20ac41668f8f01364c6a030c0391e6e065c03040638c7e00e479b84a304b642bc130912104c6452c12790ed1d3a3a6c34b88d90d0a3e3c820893700b2065c1498339010e088c3fc865923ae425c8c84035a31a00e479b8e9d1d3600d47b58063017e42bc4039187049e098c130849d21da452c890886322e5201e05f90af00723cdc74e8e9b0f22452c12590ed100e01fc8b9849b22fd02fe01c8f3704b6095c057c80f230d018e01c8f3700c602bc8c380bf215e090412b90ed22961f84159c19b208102fe01c8f371d3a3a6c3278227017e4104415807b100d02fe01c8f37033e065c8a5833d1fc102be01c8f3700c6064c0188e9d1d36093c131826104b643b48a59121215e02fc00e807f00f601dc8b990411f1e065c04d88fd1fc2220419e88030442050c13c81cb015d02fe25789370c36089c1128335051a47c41f0836b23f1018e01c8f3700623a7474d82b322e6018c7c78059010e1fe43fb8803265e02fc8c3824f04c6) (q (ReplayFast.packedGroup 6 0x265c4588e5511aa342402280431afa09ec2d685bf09ee34fc73c84d7175d235610b83c907b60aac46a82611d0d23561298dc50c9e091c12e82231be638ec33c83a5258122c602980471b8a1f861298d088167026c059421787920f6c1558997042e235408688b104fe070c02380431a3e1fb46b781cd011e280411e825104aa06546f28e2b1ca21f846c74d1f8b5a16fc02384f70086011413f84db175e358c6ba870117a608f46b38cf98cfe49d25d7c1c31d1522c666e8047008a010c13d8d2304aa34ec3c28d1f1a4634bc1e485ad07ae16ec6a2834b0a9622c251dc2531b812356041810c842f0f6c1e8821711a703cc17148b18a6e0cc45db47ed8fda014c0238ce88fdb33e40228db68c870dbc94d42179162085c3218ce924ae098490786791b81190e10b88b124ae094c12a920f0cf2341210bc8b1042e348c12a823d1a76480c69342178b5a16fc4cb804709ee0f241ed82ab1162234c13d80470dda085c6db84db175e2f4c15a923f1b45085e0238255047a085c26d8e512406379210bc23d0c86010c3768699005e070c56686ab17a623543f6808f247e085c51d81211acd234e6e68255047a234a458c99707920f6c15585bf038e070c2d681c923ee013c27b88b11cb2350c6bf84db04fe3a2e0e68acc91a737dc9018e8a916316b42df81c9038e47dc27b8997008a00bc1e483db055622c466e82471a4e483c33c82611a7522c6376827f245e136c32088b1175e2f4c46982b523e6491491f8ced094237aa91fd20f0cf21ca2917ccf9048e3794907867904c239422b1c563070108de106823684f709ec91f8d3e84f709ec13f8dc4932f0f241ed82ab0b7e16b49178e191a5649ac27a8dab0502265c26c8e10a4df0904678526b87920f6c1559250a4c716d492cc4590a0949460e381c924c548be91783c907b60aac92885bf0b5a13d492c8d27047a092469188591a7549660e381c904fe265c92c84d923ee37ac11e80048fbf12443ef5263844a082c310802c932f071c0e48995132e00b292cd25909b2135469752599a6e136c7265257a4ae08f41298ceca4af368c1238ce8a4a7494c12a82491b45494e6e0823d1bdd48be1e483db055649440e381c91be648bc016820b24a548be1e483db055649446f9922f24a708f46e252518b7e071c2d681c9041a00b422b862109ee494469f9253044a3712929c4571caa09ec4cb84d71cf149462d685bf08ae13dc928827d13394946310845724a209fc4cb84db044a36da928c2251a4548fe13e8d22a45f1884112522b867e088a911c6ad0d6618da910c17b030200b290bc45708b613ba90ac41f0bee060c0f352138bc2178c64f520d883e05c40f143b98bee05cc0f2428b8bee05cc0f3417f883e05fc0f1428785160ee414340338be600cc2865209a2b23c9424b9166a3eb124c2508f02a3e3128424f8f329b73457c78c84a522c52a36076848b0a0d20366dc8b8d101a07cc54651db8d861ca2406c80d190536e64068b8d0b1e36e464151d58ec210848e6c5f90f6946d63bb8382a34b04d41a451a18b4a16a4849519d9dbe428c1279050a32718b43a344d18b3a134429d42e58ebe17d43da42e185ca0f3c1704137826e36f2633c3f918cd464607986d9060e0b8a8c6c7c90ebe23ca8c3c75f0ad542a6175826b05111b5e36b84250f6d427e2ea91b29ee706e484c4a2581920752406c80d144a0ecc84f8f73089d427e1878cb6a00f1a0c11a4ff98a5a04727c1c48b0d893dbe42088388fe70ecc3f94b478bd6104c3a58b469e6f0fc41d6844a996b01dc8fc4c2b85de09ac35280ad05113046135822d057d303e98c8506981b1b2456ec4130bd61e9a512c80d171a28946068add1ede0ecc1fa8c0f1817105c181844695bb2b743e68c2a975b02a41414add87662b7420d844b07ea3dba56ec3b3089e0c0c3728c2b175a302c60881f10f7a2b748908c050d821a94289918098cf04d40e94c2b9ede448465c840f0bd630ac5e748e18a262382615ccb3195a1ef43528c2a988b19541124c2b8a262f9a606c58f1019302620b90a897df189c9594be785de3cda5e8c73500b12f3693787a8968f057c3d491a103c121163e89328901b2e3440687d7108921de42d88390509211654681f5196520365128b8d101a21dc54681f5168e0fd442282e905d60be4226841718192d1e8b28bcc908b2e3454681f510ee20344229165196121165c68a8d03ea21dc1fa8b85168e211494a8c66908b0fd40ec8bd101520e540aa884516324a546054bcb875e112a422c40b04d608b44228bca97a31a940648cac97970afc36386c9252a32d45dec5f91041211642188451156214485383b706b92d1e0fa85d519652bee80e90c9151301ec8fc4a598caa088a51cc7610f69203640683f510ef2a345c681ed1635217620581c110b920363ea8b8d038228948768b85101a07d451c8a4b14d2103c135830f089e4c741c483af151e29643ca83eb062a0bac116885d8782217442888471f0520363ea8b8521da2e340e08a25101a2f345448c0b18ce0554187840f04d6113c98e8389075e32d48c38c44901b1f545c290ed061e427c226931d075e0ffc2bc877f0f221cb43638fe503162e345128b4714d22fbc5de8c2b03da2034175821515f63f9c9458876968f062c5c681c1144a2f2c51c8a4b151e2964543826b0bd6) (ReplayFast.packedGroup 6 0x5423f6c5ad0b6a18240e185bb1a02341468c8ced19ba18041218ce90caa48ac1128d1f1a22014c3f68ce50a6e152c0e68b2a9c9b090c0024deb9cea093c6f54e499a66345401780790ea938ce70a849d1c19353e6ac849f1a9d388604d866b00ca4bf2704c92d03da25da6a2c07f241534ce6738d159a2a1c4438a802f0b7e16d46998bf3246a3432699c5bf0b6a48ea68ac7150e2200bc03b806d1a1a2fca14cc1c703860a62686cd0d1bb209846f74d0d848e093c70a4ce78b7e16d42844ce184ba37725f9c02f002233c46998ce100ee339c1e483db17e60aac42c925697e7339c0178d3319c201e403b807519da33c41ed83d1048a33d467e8d0d05be0ad43be8bf299fb007c01086731a89339e0178d3319c201dc6768cf1049234125f9cce719da33f42da83d107ae16ec68a83870ada154c1ad8bf29a67035c0814bfb8c921a525fcc94d03e225c259fc6f313a92b1e31086230059236624c849f1c91234e03288d8805f00bc469800f0211270692c802c91a700bc1ed83d10eaa234c905494388b2140a017c10d005e001c1ed83c903860f440e28e2113820a946998e0905be1d5492986491286045425b86950af21c742268bf905ee2b1c0f78b3e97f316fc2d6899f17f23004711850f09e22fea704c02f13823822699c9c1005e494c6998007005e04344e083c907b60a9492989430c9207140e183d10eaa045425b82f105d61a542bc871d089a2eda711c1c70392115c023802c9c1334cc9294d7389263942699c0070d360f241ed89c1054a19247044d2f8c621b0a4e0ce210392071c8fb85bf0b5a13c4105810d008a00b44e0802f038a34cc6978d270926203425f82491a7524ee49d896303da261a699c1c9038e082c022802d23ee34cc6f28d7304921e447284d73848a38aa699c1c3038a135c24989591306274c04a81ed1265270622c810d0792070c1e881c51a66392426b8959130607340f681ef1ae624cc4e081b5088d38866f58d37021a00bc0e381c30b5a16ec0e48249047a091473a80051c66082c8fb8045053e11440168e4d1aea39fc2a58537039a257270ec04524a1384637b851a9c131c4435e4b5d8f222d726bfc79119e9351632483d70b761a6c31b87870efa1cda6a1c7110d75347e0e381c3009e0cf40dc8142995f192404c8694976f2f1456581f116812d76129825d1b65296e12e8e3691b3026c97d47dd898220323aac5bf0b6a140a15bc09b056d148612a8ce8842f071c0e1804f028902ae34d925e805f085c70a8d2b038a14840558e0d0cca00bc6788047008a38246d5849504b2090c7028dd91c2206ec40b81510c86388c43a8d8b248601a42a98480805f00bc12d8263093a093c02f8dab1c0a376402788091ad2388c3aa81930366362c94e88ae8eab017c01781c50c86362c4578197253902ae290802f042e385469580ab19e2096c3aa8dab009e35a2055c0ab0a42085c70a80070b7e0f6c1e485b507a216b40238045054a36ac1218dd90d0a483c07991910a1213c49654755838e072412d8263049e36ac7028dd923ee236402d8e091b16128c0cb8e110eaa0542103c1df13fd054e0e381c50aca0622055c521042e3854695800707b60f2430d86530caa194415280aa80b7017c02e805b1c1a376446c8d8a815736ac1038e0908a6388401783c9038616b41eb85bb038a096412d82431c0a33c46ec81bb0086205c40a8d690a960d2c7118d8b0a6e0cc4398811115e62edc5ae8a5b10ae02ac0a987dd11cd2ebe131825b1c0a191c6d54521842e38540e381c90a4200b4105820d13c736ac1218dd88a43384410b8e151a56001c2df81c30b5a071422b86210c5e382427884d712b2260c29086e50d7514860a8887910c2135c24f81f10a41085e69585bf038e16b40e4821713c600b422b84591c12383470884f109ae124c4e984bf0219278e1e483db04160a943188217000e192469585bf0b6a0f442d68e11175e382427884d70d7e1c743888e271c3a1edc4f1879f1c4648142814baf841636ac1e481c307ae310c25c8d6925fe1504710834b066207344a74acd930a07bc4e2427b838e0724971421784f633c410b8e09002e006469580070b7e16d470884a1159a12cc706805f175e19cc2814baf8c920f5c2dd8baf1c3a1a6c8ef4baf873e1bd43c58e26959b09ec67882171c12001c70884a11a56135c92086490b6a0f444a1869525521c743bd8e1d1c4e1edc71189978f3e32ba4a1c5bf0b6a235633986770a0509ee10b84bf1c1201146d5804307920f6c1528d2b038a384492084d704f6085446a8e0d0926203246ac3c907a20f5c23c92050f22362c1c08e231c0a0d0c1ab8c2c91631894361421780a6011c6d58cf104ae21f2003c997042e001c7048053008e36ac678825b04ae385443ec7911c09001e10b8d2b1c32265c1e483db055616fc2d6845f0c82136c27b88b1050236ac0278d69008a33c422f802f038616b42dd88d51286491443c887d100a1ffc11186591c42152c29b8c47163e048400349438946220470a48d5808a33c402783c907ae23542518e150f221e141a348d5809e35a40228cf1005e491443c887d100a1ffc46a8007810e001c4a148d5809e35a402281a119e122c62d685bf08be13dc10b8d2b1c32136c1e483db05562f5213dc1c3159a010c0e68d68842f085c1e483db0556))))) (q (q (q (ReplayFast.packedGroup 6 0x1fa442b48d991b2271a61fcc3f04ae092c6d14c3f9bba09046d94a279c6e096c6d9427b84c609ea4f1c9e31bde09046e049e3849e096c6d149c79c6e093c6ee49c199da090c67448d984c6092c6f7475584b2098c674427b9a0a095c6e04153838a09ec4e089c70eaa20340a9820d00e2388c23989e30d0a23624f1c27b02a63ea42df85b5055e278c28648d9944e096446c8004944f311473a49e380e2289a239c71f0cf22fea0a9c755138e09ec4e081530b6a0f4467e8d110c921c7c2398bfb0cea1ee44f18df71bfa368c1e483d107ae1e2c3c2844b1c020d146fd84330f3e0cb461f49e387a216d413d89c1138e054c67e8d110c921d54239871f17f619d43dc83d706fe0f2411f8dcd1ba60d543c5844b1baa10cc3cf8c628eab271c13d89c102a61d5467e84bf1a211d5625a827b1f521d524e3c27b02a616fc2da81c513c63ea467389c7101a12d428149c780e208347118a27138d3456166850c99cf3ea42df85b50e0b1c1428449e382a6278c6a6820780da081a4f1c15304f6270467e8e370c92278c25f847293c7035c67349c79c6e38bc24a8e2a84f7345413d48d38caa0a84112427b805e0104563827b11a616fc0e385b50392271c016820d13c612fc68f49c78b7e16d422c82070a09258e4e381ef03ee258a4e3c95703e2271a68fc695040e1c44284498792f2251c0fe89869a23370411f8dee99fb33f412c824d1b4533f66d982431bb9054e0dd8152840f03ec07f802e82a716fc2da820702a63444036807100e601bc6c28d8b049233f2688c153040e00bc020809704f6234c25f89e3102a360c6c582551b2d234e1508e1c82a7081c0e381c51382234c6c1806f0312061c1b781011b46348c3c88dc1000a054c2a685bf0b6a16b42dd92e9093201ac96992b51b6d234e46982070b7e16d4036807100e601bc6c2824319fb365c67e850c91a7234c6884d1981fe1412622cd731cc9234e103879111a6054c2df85b50b76365c1218d851f5220242b690912415234e08081c7038a06246cb8d21048636147d488091b3a367c33488d3144f3ea42df85b524160b3428448d3841a388c6c781c51b2612544068a27055e483c6a482b111a5289e048827a938301144e842079382081c2da85ad0f1e1822103c011008200bc0218047012203fc2df85ad09e207144068c45032a081c513871f195d081e0ca81c3038a34dc1038d54944f07146a781df1456143c5134c459ade35d424f8c44938316fc2d689c11a32025c0808d1f0fda12ec2788ac70d75349e0a2834a958f071c0e48ac69a3f071c0e4862f0c6200b268cc0731382344607f81e8938334546888097005e03ec4e084bf13c527062df81c70b6a072410689c09a2b16fc2da923c93c7494c4f18e149a2316fc2da865513a20894150923d005d342634a8d018c4a1af2622c7911af1081e0e6820693a30a5c62240b58f220d1a003c0071cf1017624b9260800f16fc2da80b50a0a001c69f8d01009a115c02e8dc51a2237cc4e8823d1c3127460038d3f020234244e880b503d134460e381c9041a01fc0164d01816a07a402e85ad0b7e13bc0038d3f1a0227446844d0187b60f240e181c90082040415380d493a302d402e8dc50b7e16d412982411c3237cc03f87e1a09a142205ac0071a7e344402e8dc5000e34fc07d87e080bb001c69f85bf038e070c2d681c9009601746f980b523ee13bc06a82951c32340407d89d09a03001c69f81c9009616fc0e380b50416498c01640b5816a16fc2da8505000e34fc6808d1181fa3862680c06d1a1201741238df293a3091c68447f981ae141205ac0731a1201746f980071a7e02d414a82471c3101762df85b52472017205ac04b0b7e070c2d681c901aa1f94277405d800e34fc025820b0b7e071c2da81c9005a116428280071a7e072402585bf038e082c01684590b6a003c2814007815227446ae80b500ba001c6f940b59a2a340468485bf0b5a02a427a84910942019c72a405d9a02342402e822b1a2a00c44e88d5d0496344471d829f1afa02d403c80751cd2366c0cb80870fee490c457877d1d3502d668a829f1afa193c6808d090062071c0e491f71caa135c0e681a1010e1fe48eb8803007202d474c8279245534566808d091b8a345412d8e86800f01dc0038cdd859a01dc8268cdc9a2b27446ae80a91a2a37cc3828077005d34566e28d0104823422680c9d11aba02a468049d193a216fc68a8d090b6a035c25a850493a316fc2d680a909ea345468485b501ae141468f8e5509ae01cc00384590a1234646f981c707920f5c2dd81c913a200b402180451afa37141218e8708e6192c74c834b0a960cc429b8c4693a3188c4e88473093e3a1a68fc073008e388c258862308e1346668a8d0901ae16fc05485b500e2001c7d485089a2b035c2df80a90b6a345468c9235005d346668a80d70b7e16d428480d70b7e16d41678d450a0934566f9824b1a221e4471d4d119be6093c7434d0180da03fc0034ce583e22de266ec5bf0b6a33723f6c5bf0b6a34546998e490fda0b3466ecd450a051fb62d685b51c921c8469986090e3e3454372830d01fe1fb46f585bf038616b466e8d3b1d2637bc30082411b8219541128053009e13c47288d7909ae07345904cdd894a093c12d8df71a4e368c3308655245608946fd80530c7a3794595c68b2392) (ReplayFast.packedGroup 6 0xdf2743c1e700ea468a73fc3f7027a03340e94e79a33e289a73ace0719ee097c6834e0799e6381c1318e169cd301bc0c34e659c0e376c1258cf29cb3121472ac5f30a0539461168395216d39361ea82a49bef37dc7784e49845a31d271dcea51d4e09647544e339c8e3a5412c8dd68fff242c513417182e238cc3ff4e37a19e3bc412b90569c670e04341920f00ee078a717c3170ec20dfa715c06f0319387602082a49c333f9480387b29c2b01c49604e0d8ec2200a702c5e7187d0d7e420884d057e1e7c1af4e018daa1cb20a0c5d90281376636a8d7c8ed717cc210876b1bb137ee7f28dfa806701ec0194dfd8bb621fa6fdc165196a141a6fbcee304863cca6f9c7c90f6d0d8e0ac874b06c537ae6f5839114d937be18c8113068537ae1c98c769b5736ac63b4de58ed61ee26ecc6d50f71131e35684c69ba719ec3b64cdd87ee33741a14dcd8d6e0aa21b2c2330d9a0d92354c8c30d510af613582bc9b8b42dc4bf90f69b831e5c66c47b78daa1eda6dbc5f925e136ae1168c209b3f084469b4d9d8b4a3fba6cdc5c32365365e3cd827107c11d0e1fb821b0e860d121acc359057d364e1e183468c2f05bc30b4d8f8f761d848e64d8584d60a126bfc743069135f63e4928c81ef03dc94247b78bf21eda6bcc395045a3e2465a90b69aeb1cc43f44d7380f6483a6b7c5fd235935762ee85c09ab3474c3554d55825e04f40164a9d845a0e4485b4a2b953a057c5154d4f87aa0f1c1a24d4d825600b26a4c1e723760632638ca6d18e2055c5b74d3f86361cda3f4c7e9007127c61a28347009e08924f7c9ef13e218da69dc4cb0d4134de18c802c9a671d0c3c947698d261c923b3c7690ecd34ae16f8d2105c508be8e0822f07c1348e02588589a3f100c68f4d2180ee4b0268fc40117e9344618d83e0869733741a54d0d87c2470413886369287116c4a14d099c9a4372682c04d08e933f6011818c99eb01c48fc4cf18f76478219ac33507c1076e2fe84270f7105060a081da8ecf1d9c31b4ced8daa1c92674c76111e5339e3b0856a99c3107c1f0423b809608ea52dc3f914b516de2db84ee99bb0f5415646cf8d9e1b4c31b4c6387f2465a622c5f30a112f9e2088be68b2b216c82f439f89260e7a268c59509a130fe208904093a313144e84bf3883221f25d7c5e1236d16fe33085be96bb0c3474e4b4f84b241fa3d2c5eb0f49289e2068a2694bb17b497847558bf21d522b9c5d310fd00fe01f8572895f1964915403d8cee12ba01cc03d00711a7e037869e926f0fec49b4a5b8bb22d3a06ec05101b922be327822680d301a445748ad838622b20f5c5fb03d51f9602987e491cb01fc472422980a608a251dc419051520ce033883305491e9620987a4944f179c52e475b8eb61d8c91149e38bde10843da41eb884603e40f545678d02159c24749d1a35613c242dc0c718cd1e8e06481368b371d841c0418383063d4a1acd19f0f4e1e8c2cd835910b52226078810490fb0c24226482f8bf6202e07891a2900717f421387b48fff05c420f837c8ff71b5411947e3a34620323aec2df05c6027c79d47558dba1d743d846d18ebe1ec229fc0510a7e3fb2357c5db03b118463ae92d686cb109c2fe82330f6a1b4496b436386ca0eec1b145bf8c761f8a2ddc5d7098a20ba0d4c06f022606a40c6405ba3ae016a290c1ef191114364d1896f03e2252a10bc0cb0d7504463248d08813707f40fb89fe80bb07c4504405b8c7e4912018c0070eaa085c02d8d0d00ba234c017807f042e016c02e88d3005e343403b803080bb017470a825b1b5501761308a3a8063016c2df85b50062143202dc21702a62fcc6788d0511a61482018c69b042e0f5c2dd8d0d0cfe1abc40a805b04c2094c7328d591b2e370422a805f0caa234c0178d3b00420044018809b24be089c112833d067e09e46bc8737032e044496f82b101be202c94f88032436220c3fd80b30c22017404384cf1ca21244033405b842e1abc7198d8b1c1a385402d825b0cca36ac930865511a622240178d2b0ffe00440188087175e065c6b446af8d5e098c1308e048d5f296c70a421782a616fc2da887d11a600bc5f9821724721aba10bc77d042d271e1d283b10315085e10b887d11a6054c5f986790f221abe3578ce11bb11abe123824b1c09085e43e88d3005e004442c8649044e00843c8820b0c920f241eb85bb0f0a1cdc1a386370d5e2fec2c38591042d234e02588d290fb054c43e8cf119d2054c1288d7e90fb21f45ae8daa90fb095c129887c91b3495c6ec926f1b551fb602989d08eab1f84003427b8eaa09ec513475599ea1d5468247e182a60f241eb87ed138e19544e88297009e088c1a3878511b233743f048d991b23414676824d19e91f862df89c713a200442da87e0938f1fb40a985bf0b6a215c66e89e319ea1d544e38d0493c7054c3f6885719ba16fc2da89e3138e289a4f1c1530fda215c66e85bf0b6a09ec4e3c4730966141242bcc3f19d233b411f8cf48fdb1e444e3829d0fda00444e8815310ae27024e3c7ed002227440a985b5138e1e444e0807f00ee1b124e3c7ed002227440a981c30392035442b87911381215e03b81048fdb071c0e489c713a20a5c02591f710ae1fb436049c78f22054c4e0904d0b6a16fc66e85088533014414c49c193c6270468248578b7e16b406284f08fd3)) (q (ReplayFast.packedGroup 6 0x293e078890290fb0f0c3da4327989e0c9c43e841b07ea112c2fc877f0f6921f6193841b10fa0c9c8f085f91042202c20d8bf51c322e8c3da86c705ca293c1d9844f08960ba41f18c75071a31da63ad1e1174a30848f08e1918ee2f846d58bdf862a09ac6ef885c949f062c5158bdf18ea2b940f68a4e98eb062c515874924c62f7c974840f25de0c541168f6b1b0e213c9628be097bf4ba455f8b4516a62dbc1f682f9081208b46c3909097470c9c8f08c1f0bf220844058ba3081e106c3da87490d8e2fd463a8e49071a0c547b58853108e2cd45ef887d87e621f259ac2eb16692fd68ea8327864e313a384c709121d0c9e66c832707ea4b6c8bf8d3f064e0fd4405912116322fd49838b4505f24bf2983cc21038231dc96a8be0a5fb2d145a98b6f172608541f58c1104d61a9497e530591560a1296ac40d05f20fac3ca92d4a5ef0c248ee517fa2fe0c9a69fc795064e0fd4405912117462c640e08413183e45fc63a83151a7e4b6e063830903a647741e782a525970aac0278f7a9a7f4b6c5ef83eb05d609ac95f8876864f0c9c6274c1185f21b246084b3584d60afa193cb37064e3cfc97b47a9842a0be47d0432799b2202c19382e906120c0c5fa92e90f2a1ea45818ad315ca34fc1f592ca8f530c0c610880b064e0ba418483030f524ba459a52f983be0d7259acbf5166942465a292cb16dd2cd65f086c907da1e541358b8b18ed1ea666b8b35174639245ef8c1f18ea1e541f6826b071a187618a885c864f313c20a880b25d218741c492f9101e113c1f183f305d20c0c66a8cd9174a17ac2098c2121222f843648389042a1ea495f9303000a1bfc37d8c3f2156242c48792c5108e0c9c948877121651ea6135828510ee22ac3d453038fca2964980d28b09e54bf67b78284a5f318741cd8aa4a4eb0e9c2274a3d968a07b451e461d8c3a0ea4227461d99b20c2418192f9074e335430e8b3725f641ec93a8901039a3f3297dc21517c118766108be10d92085497d82231102088430d861d0022023c90786e31e16432c1279144a5f741dc95390750dfe001297ccb3725ef2a9440581ed17494bd6962884e851f0a3c0b352ef960607b4536480b8bf610644054f8b862a4b12638d28b1202074a515ca2b18e13dfe2ec81d89d3b45f45cdc6ef22e9046608c83e094572e6c5154e499c92307a71dc0cd06ef04cc0e94373884e3834172818c82330ddc08c428f90060fd474e84270bfa079c1b98e87120608cc0e1879702320f84030828f03a60b948fd4a1f9c76098c7bf47359eee3e2c12d8e3a870f0844014801f03120e1a191c32307c1054e0a982ac8233046439a83228b9b0fb42e68a1ea5db47e467a807b03794ba60df81c1157d4b9e2c8880ca58f176c09992c690e321c451352e5a34e0b0279ec7451e794b8e0af9284a5c30e5c65152dd88321faa915c40d24554b6e10a8bdea5af1d940c452a9882a4aa296ac6c9259709ac5c552c7819e0752957d1e317493c6e9578c4e8e6703dc78d802c8d031a0439947a99216210c3d4874925214b1613583eb0fcd059e1fa8166a587004c0118148865322ac3f3832905094a9e483869b254d4afe6608be10d4a335295ec2a50d364ade32a86baa56b1d843dc4d8f8842363a1b0c38f06c123c62d288f0a5671034915874b02b249c25e6c40d179a0d9a915c5e724554abe1c58c76a55b118488252a987521122948c3bf06264a427c2c4191f094a9e30d86e2a5430564942431d863a0e0294fc74b112d4a76200840718f137962108de4a52f19dc31b5293878a0e025fad04117ea103461151cd8f9a1ed216bc4210ec21f348e6406185ae0182948c37f04560afa942c40d0e9649c451348f9854a22be32a82c48e7f0a9c02588ae877b1cfc47c42c5808a089a160c2c5077a0b027bfc2571efd348633c8d20a4f31c6411952759ec64a2c83d526f84b6451a165c053059549ae40f884b06650c1618284170891498e9318c2f073629b2931c395071a297a92cd259185e0e5c62f5259871a0e4461c5257871a433a45cc04b1171494e0258049068549461f38284a48300440a2523f87f248ea91ed22f008a0d0a91dc1350d2e319a6f5cdeb18be0e5453d5239849a3bc25cdc15902aa2e6a607cc0f05c148d6107820d05bd1c263f88708a45f0d0c8fb8224a4571d2c3d4521b82560d1a052c1eb014a01ec16e4d118f323442754c04900960d22052cea905c5018605280609f273e4c28b520b8a5a1702902c20b04220d1234bd1f70d2e0d0a51cc421147147de1a18659068d47ce20f837ea3bf01f40c64ce1862e33828e9c3450caa27c28e4d0f521f61bc487b51ad8f761fea674c7bb19d10d66208884106b13d4e20d8f52a35709ac14150918f2a336201fc4d5007d0b0e20886c9058541fe2eb84eea0bf35142834183999e060c63b50418812104463c4fef8bf646b27c7c25921753e262078411174d1b367738ed504b23ba2263c6cd098d3d4e3e787b69e7706f42c081909e3705bc96c4ea59d4a41847c78efa9da314b42b64ea59d4a093c12d90449d531b7c96082dc9d4f3bfc861824120d53a9676b82431dc938761fb82191c393a7620c844a9d3719fc3714d3f966a1b24572475984ba098412390c68a5714ac3ac87411a7d34ee8438d3b0c6d3a663a581591da10b9e37082e69d27125478d4e8b862e) (q (ReplayFast.packedGroup 6 0x4a9499581bb0e7636641c08d7b23ee38e47488357065e30b282ad38126fe341c2488073008a025c22c879b07ba16f43cc83df0b660f4c2d583d90b72082c9a686810c6e0894748867d254a4cac0dd8d990702047471c8357005a3fdc82a9376a703082c3279296a6ff128473b4563a632158c4724483806e120a9a6c79b0f3211649a6537d892a00e29bdc7071a054a5e3cd879908b24a5a588c4db248923fe02e88ff157f2afc0f981ed16212afe5be81f9157d4de69bc8499093e392a9bcce63092a393a9bbce171be20f741e982df1d1a0ad470b8e3907960f4c223842f17d93e4e3cd87990416115c32d86369cbb18fc31e8e5c807f00fc26a8f92a6eb051479b814a860b1f541d78304a6e70fd40e95371892613543209261000249129b7c3f3061611329b6c1e71019473620d91cca6d717c420c81e691df131447748b9867e22e2988c06f00864c429b4c3d707a20df271bce37049608fc7715367847e430a9b2c2950fc9348e14a8d22a6c70e5c21b53618f82336a9afc1f115ad4d761fa8f7ea6b704042795359a6b23b7c784823f1dd54d669ac8257049641429acd075048243229a4c25d04ae418a9a0c071241d490600e9240a67f10541d48446a5430c54950533385f610da91ac38b086d21963ca826b10ca30fa50fc0772405078620981e08e6b287c39a5205a692128c24e910285b308d48fc861b05b13df611082230022186c960401b8f1e006a717c3a51c5d361e2058d8697e70fcc5f943db87b600c435183c9055523ee2f588fa971710245c5475da46a1d72754c3fb1ef90dee249837a81b301d406c4d93881a2fb2243c255047a436a00dc487061a498c00d8487061a1f5402e8d2f81e2042a4a1c943128e07ec490494383e207d448e4487890e1c6c38b933f021513362088970891715949a744879b260c1c391830f0036121c07880ed01ce03f402e83f903a6076409e812f0b4a08dc4a18d5504161b32243cd93061e006c283810508b2122c24384cd016e030499944cd80ba4c54266448b9b260414187801b09164c54754448b820a23c42ff84cd07f2296c0608c63025e122a266c05d0bf620bc28483cd07861334697448b8a0e1e0c2c9920509154c562fd80f125e14bbe0fa8978a387188431786c29d53032402e4d93a3861c7408580f31b2635143ac4d938faa470c38e810b01ce03b4078801b0bfe1e0c6c9810d1a0a3aa426085930be6250c281931d098a03526c9ca5b00b92e0e0ff891e969b07dc97742bd87860e0200dc78f057a4d0400d42bd80361c6c085401ba62a006c07e8c6701e20c3418387230e420ba41d887d50f921eec3c187770b1216442c082bd10fe13cc93987e51a8a1b3215ecd4d057a2d3418b838323fe06b46c94b4d9742026c406850f156a180c90c9358857b2e8406b822b013620342878ab50c062b0c45981fd10822d345a08b8308220af200dc8f1262a0c1c2838d45061a1c8c39083b10f06006c84b87e50d99006e47891b30a0e35141d881051d52035400d93170c3608943665359a6b207f455e8ab3144e2b129accb7b16d2289c5c153158f164d62985d30b26294d66394810b01da03cc1d88783021a234c1a493430eb206b49965357827208641a153558432015298bc591262d4d4e00d801101a9470e3c58728863304ac18c4ba18bc617942f08ba089171164622848b23854d462d985bd0a114d3e03e848ea69b1a1431b4d0589d634129a5cf01092a3c0a9a4d107092e44329a3d12f092e44da1a5c34b08dd34ee31b82711a753bee77d8ef5092a3bda9a2c61b091d4d0e1e683c306894ce61059338a6831c6c38b933f801e1d6273acea5066a385c679824f1bb5381e73a8e06a67b16cc2de8502a4cb0fc4932414187f20502670c1c519c14cee1b5829509e539d673a825d04c238e2772cd55232d1d663ac8ee4a673083c15353378caa1b0a99ac36b09e54cce3c1931ca6631a8c01843198a5a0c62996ccb504ea0a4a994c06708da233432b83488c97192c3278344a6434c842374feb8c9a4bfa1b3c40d1fd60d9a993c415082e0592992c5c90b8e171458f434b80a60d2a990c3f9027a01340e947598eb24c84124825f1dcd4c863ac8ee9048a3c1a98fc145245d4c761fc8d9f068e0d141058d549a5f494c06a40c5818a00b2442c6231a5d11f632a847c86330c6444248b18c3622c298dc18b023934361fb8d0ca62b25dc0f88954a61f05ac0de530b83ee07f44a24d4d8b9217145974ce58092353255ac1f7144707c458a409b81363394585409b83ee07f455c405d8136017404d8a2303f62ad204dc1ff013501760fa805ca613194c2364d058ca6341276ec0431a9a025a02ac13900a90ce61f483e715ad0cd619c83348d9b3b7498593090486096c366530b9dba098c12686cca6133b6412790469dbb3b74984823f04ae1b32984d0c704823c1a76ed073209e092c76e434b87ee0134028834a9dcb4c2485b90bb04c63b92984d3091df609347795309849e092c87b5307863204ac08e52fd87f2070c69bd1c11a6e0f82357c0c90d5d4bbe0fa892c9ed710247b552db8b8e171465e5263818e04328bfc5a7023933f600d8cfca123176449b507981e20ee2724c01d0022052a6c3c5e902be078269fc4c50196480241dd0a7107630fa63ad0770f3e41e25fac41f105d2e8e2038405174d) (ReplayFast.packedGroup 6 0x91471a829f1aee152c29b8c19180e26843cf937e81bf11dc99e80030c9e11dc011879b07ba1e641e583d3041619cc31b801910b2037c38c87171c260aac742839f089338d422484310d2626f21cfc00308f616ac2dc829f117235dc2a58e810a6e27a206fc79b0ce616f42d98797073d000e23d8e4308ee008c3cd85bd0f3216cc3cb820b1cba000c32786730c6e006442c806501be0e7e371837b81e6141206fc3dd07961c6415580df09aa396a06fc7191c36232c0078df5048e03ec68540658f36350a001c47b0006135426b80651d12234c69e406580ca397423d800309ae352a032ce5d08f6000c26a84d700ca1b9472180231c5a3a246a0823b01fa19646af8e9b2711019672184770b7a16cc6c88e891a822cac6a540039cba11ec72180031b22019474480df1c2e1c0466140df9b223a2432080230c8e37c446580fd1d1e34f2032c0031c8611dc011806501be32ac26080ff1195037e72e800300ca191c7218d9108ee16f42d986fb1bea093c68c8d0a80cb390c0018d911cba11ec23b8023110e003c696815110ea21e4921886111be146c37d8df480073974721839f0006234c7168d3d0ff234b468e4003873e1b9472e847b0046338c38d92b71d12385c69e80031ab6003c6f8824701f6341a001c64100ca146c1bd88951126000c46191d724864cbc9b880df0c1a0bac35552b79cba338c38d839f1a9711dc2de85b30a0a34b60078d291a5a376c13080fb19dd34b6127824901f633ca694cd2d049234a2671c39f1cba11dc2de85b30e5e4e1c95b87f919c603f4694824f01fe337a671cd4b1a3a093c0808ce28ff311dc2de85b30ff14ade23b85bd0b6634f4595c0fd0a090e7e3728e5d08f611dc01185bd0b660e7c9c38b2b1d1237c43208e8fa59a2c42595c47b00462caa1cfc47b0dca0e7c72e8e43004619547168b2b1c2e3a3c6ad800f1be13a3e23d8e430b5616e412382451a0e38e4228804f1d1e152c6bd92778a6e32f2595c6650c7e2caa1cfc065073d397e2de85b3270d396e34989d29b231e6c95b4d75864a35d223dce4308ee1e6c23d8e530c9e36449968e569b2311ec7298e4f08ee1e6c2de85b30f2e364437286eb0e02396c70582d38ce61b8c16985049b23364472ec4772679364646586a308f6394c3278e4f1c861e6c1ee87990796082c3398637003208946c88d310556136438c89dc9b2311ec729864f001e379c11d8e0b048e03ec67d48cb88ee221e2de927688f7393c72180230cca11ec6a89389110e232c6c88e0b1c5a153c72b4e2d8f36195414b86c29b23008c12f82610e0e38b467d84511cba1a2a23dc6651c9e008c9c58e0b04be098412487071c5a33ec6f3806d08a2202472e8e5f0d162314921847b00d215346c881b10ea30dbc3a8538b88ee03fc67d824f1bce003c99e538980ca23b29c3c00f0a094e16339933ca707497c99e537f8f361e64105864f0c6e19d434786bb00692c4601d8b10a65b1aec388933ca5631be43454e9b9cba19949584e658b660f4c9b64d71a56201a2323c79b0f2e0b3c74d404f809e191a09dd20f06fd02d6732878d1c51008e2488023016a019c09d8d710936125c7274d719a06124c67d413b8046124405a8067027633fc72584a11cc502d66b88e43059612441b58c43016947de3c58e729c8716f42d584f111a613ba05ac3cb07b21d1405a4d719ae2008c09d8d071cce126c73b4d718276008c7218d71093a340a6b8c13b0046390c7314b5d96ba394a011c02300da16cc09d85bd0a0930b6473806696bb379c1248e0a8047011409d80230c42089c248809708ae12441e583d926f247dc3c28ae79cce394c2498e7680471244022809707960f645738491008a2d74011809707960f64105932b037630b47fb8697044130b60228491012e04ec2de83dd16ba06ec99592a507a6029c07f80e50c2a4cb47458c2d1ae2124c6f48e31048a383a6b8c3cb07a6111c2d591971a62379c7058d711c5a36440e6842f06a62be2616ce131c6a09146f64b5d808a12441ec85b904161504016461587ba0f2c11082270caa0aaa2a0d2a52656047209dc491185a18542a0813b008a01cc04b83d307b22d7495281bb0ac638b41268de696bb124430a8541008a01cc04b83cb07b22b9e16592ab23ed04ee0228073012e4e041ee83cb07a6082c72987e50cb60b2c7c9924900ce216c9a6867d0276032c5ae8df11d1a35ec69e88e71c2e0b7c15a8e770dee07345734615985a4e0424886151ca6019c4739365a702082c32d8d13a69a23ae6f882471c2d239e2de85ab0fda4d9427a4615985a12941278e4f0416196c9a68dec8c271a6437386aa8a8330b49c084911a0e33ec165836b0a8218f43a28d128a8330b467d8f930cfa343c105865b269a33bc248836b0a66019c26782cb064a1f9413c93811a0e239c30986151a061bc42a08d130e7a23ac46886ab26fd239e1058c2d19f6196c9a68cef1f2619f468785b308b216ac3cd85bd07be1a0468b93811a0e0824248836b0a663e4c32f82cb064a150468987310e7a239c45f869926ff342c12487ed19e54dde677824919e547de99581bb068d30b6616849f094612441e983d91a0601140398097254a06ec2b190559c6a09346f64c2da7024dfc683804520aa195432c8e8f1d121244039809708be16f41e583d30b560f6473b84ef09aa)))) (q (q (ReplayFast.packedGroup 6 0x37c37f91f681c31bac97540b38006392c00480651cd6135401d80370046190492288750c9e114c3cd87990416220442c80190c6e19e40708de91cde092c19f8e308077002472180030046082c01d864f2702392c05980651cd6135499e80df8f361e6433986371cb62772032c0032702392c32780091c86008c3cd87990f2e082c4698d9100ca34d438e8e6d09ae39cc72d86370cea1a3c4cb8e708167000c01d93810166383c0048e430dca1c046c88e6a816700ec001938119fe191413c8e4b0c9e002472180230f3616f42d98797041638b411d8e6b1a6a190426a8b1110f2234405986e50dd60b4c73640b38f361e649758e6d0ce61c644ee86368077002400180230412392c67f8e67007639ac26a86fb016634d41338150816704040018e671c1e037c72f933c8077000c725863f0012390c01188d31c5a364406c8d351c1e1b9413c803b09ae054443c91d7100a231c0598d5301be003c73686610d150826721820b041209fc14f8d0b0caa38b49a69376856f0924677429f808a008c2d983d3096a4a949b6427f841211640048e4300461e6c1ee879907a6082c7448e531a0e234c32a8e2d1a7a4d3431b8e1709ae37c433e8e8d05be0ad425a8c048413008c104827f056e0a7c74642b7808a0f4c1ec82b705764c6219ed04d059b0b349a842bb80e612d439d8097254a06ec1c042b7808a0adc6fc8073096a025c12681bb1c7d0ade011829f8b660f4c25a85010fc509fe10480090046341c6878cfb0df6135413f854f1192218428d427f9a0e199c3318cef1a2e01fc82688091c0d082600480230412341c67d866104fe33cc14f8cdf056e054214fc6c701fa4d4213fc009041233ec26a86eb0d8e1a8c72182e90e52330a104c0090dd61b1c3518e4300460a7c15d82e90e52082417486eb0d8e0f741e9827f01f60b8c6a282491bcd09fe17486a307ba0f2c1558d3109b209fc5e942bb853e198400486eb0d32390c011833d089216fc46288c911ae218415d8d5101fa34c426c851a85771b2c15882bb1a8a379a224c29f0892002215bd1d7056d112626a863b0dd61a6401185bf0d4e231a19ec6eb0d8e1a8c70587290413135410442b7918e153a14fc6a300121bac72984d5053e385c039804508b20f741ec85b9041612d42a0802d02023fd214fc6c71c86008c1748729041312d465540e18cbe19cc33a86791cda39c46f486990e62082445f40df849237a2025c2611c1d0026001820b1c86398c9c08e77001239ec32a8e2d269a00e670982491bd9002600482791c9e000c73193811cee18fc01182b7007238d40018e632702038473b40398006398c9c08e7700963a0400482791c9e18fc01180391bda4c6403f834f06e23a0c398866301be39f48268e130dfa1a2c46292cf0ea6153492e84b504c2340a06fc63f053d00e60018e63270239dc0258e81001209e4727863f004600e430d80df056f39f414fc6990dce16fc35488c681bf4e0473b863f0046037c46391d7162234e414a82491c25037e333879b0f2e1a2c37286fd0dc60c047094039a70239dc33382090c7e114c22c80230f3616f43cc83df0b6616ac1058681009e18dc7418d770cfa1cc401c919b1cf9012e0018e63270239dc1058659269a1e2482a40098006398c9c08e771c86008c0048d3901b239ec72784db0096037c71a40e184be098c1268e131a063ea46f640df995a098c25a8d0281b31e6c99b404b9c9e18fc58891d7118e1dfc3c78e831d0a198c95840098006398c9c08e771c9e008c469804b251639ec11283250cb23a0406c833d1aee1fa400487310df23a0c3bc8e8481b3000c7319381089239da004c63f00721fa48eb860f01c1000e01184771c8611ec00180df1cee199431f829f1d02036473d8009056e34e49458449067a35dc9be91d7118e114470986fd0d15114623b85bd0b662caa224ce3504c6097c68181011c250ade721847b0006037c73b8477053e3a0406c80091cf618fc01185bd0b662c448eb88c7056e240419e8e35049a37b42df93871cf90ade26d8e810b5616e46bb854b24ed036601188d30caa38b4709826104be09246818e351bda011440b804f0c2a3a0c6ba8d76801309e423d800301be39dc31f80231cf60adc73e86990dce002469c84db1ab22c42004c0031cf6037c73b82b71cfa1b9c34c84771c8611ec14f8e810c7e199422a80230416012c14a8e130e52098412f82491a0638d46f688171d061cc42df88c7118a475c96892430072002448c848100d223f46bb854d1b2a355c0da80d8856f000c73d847b01be39dc31f866500460adc69c82951c26098412f82490dfa340c71a8ded102e19fc74188151ae2365215bc0031cf609e423d80df1cee18fc23b802307ba16f41e585b3015200ec26d8b11055621e49c388051bda093c68180ff0166355a14fc63f004616f42d98659056e384c716823b1cf634e426d8b1110f2234422482790c2639f49c38ded049e093414f44498cb2089425780451c6a0e7e1318d02856f098412f829f9a06114471a40df8f0a000c0118e430c9e037c0328e7d1c5a384c4698d39056e355c3cd86bb0e3a1e64105829f0cf201dc96086370032089c1d28e851c260f2c1e98448853f000c7408e430c9e037c0328e7d0f361aec38e8e851c5a384c351847b00460f741e985ab0f2e16e46f682df056a) (ReplayFast.packedGroup 6 0x19d68f88db88ccf178c2f2898e81f3116422d85fb01f21412331c6bd09e5196e1fa8446864727d4004ca4f00120c8c319c94103fe4bba191c00900561f3420d82d70f2e18bc319802723c2250c0e183f523ba112c18483af04ee0c8a004ca4f00121774306c98d03ee27322eec41b0cb500263068a4f0b121e5c2ff800908361f341d9844b079217749914661931207c44b2460d81be293c2c885890bfe18bc31486210056008400c863308ae1834004841b0f9a3cfc1d98f3726ea1a5418487470f261af43b0935b1e75196622c84570cb2482424a865f893a3c4232dc7cd0fe5196622c8457229e0a7c8b34647861e3cfa01cc42705c9008e01c80228c83171c4f0463fa166449c11e90f081bf116422d85f901bd18ee2fc86e30a0d18e606381088c4b11848844615842a0bdc82c454b8a964d1c783461388b6115c2ed80c909e1183e1878da88c1b18bc310845b08ae176c06484f7126e1af22dfc693012d147e1d0851e8b730254260459b8bb628922a7c3170842166a2a5d34b093a128c8954543841226322a0c317074210541be451b88a625e40fc89208a3310645e544d58d261cba257c9d30a262752241c58d101911ee2108e2e88ab4864301445388a624bc0f6895688a707cc0f7891c88a325ac4a3895f168e254a224c1c30baa036a1efc3cf088d0e7e1878f50867f0c3c227433d928624ea182c4910c4218a434a42df93f227d43de89fc85a7108c8d142bb8ba6485a15bc5ed0b810a7e2518e9284ff0fc418242678606241211dc6070c0a46e2104c45908b617ec078850481c30fc422640df8daa140a06dc7970bde46e206cc55313d902d60fa81f1142902ce30d86250d7d01961fa90ec80a7481477d403984aa00e2025d1d10c0500e6011825921e9008e89d8251222100264b18986800708ec0048e770012000c01c8e808007008c0048e3500064aac1cf40398d0e008c00182cb0cb60f2c1ec8739068e150c06d924b11ce381a011c00900063e4c32f82cb0cb6115c011879b0f320cfc01c925f00963a0473e863d00a616fc3458e7b0de61fb470940538012000c165833f1d02012c7c980390d063a0c31e87310cb60c9446392690e7a14cc06d924b11ce340c1308e128097000c7c980390cf2012a01cc00900063e4c01c82091ced00e600480390f22012c00180091bda30b425d824f1a05012e73b800980060b2c3f2805307960f64004804b09764aac2a18067185a0d1c0dd809700da032c084404b8006196c925800880771d2c01a40098012000c01d8065009602cc9c093650fda3a22059c0031f2639ac73387ed0cf2383c1238de880970194001803b001202cc73587ed009502ce00180b30416000c32d934d0d0e099c032c0030076002432d820b1a1633fc3f6938104fd00ee00180df08ee1e6c00184570f32196c9c180031f26038401d8cf326f61bdc68386731a1d00ee07080650e0e1bdc01d800301b23e4a032c0e100063e4c16580b500ca385a05ac6731c3e1bd405a40e18006008c070829f1c2e376c46f888310c20adc28d429f80063e4c070829f0576036633980d88577017c0018f930cbe008c1238df11bf2498444188611c220ade26784b900cd0a7e23b93851a0d099e03282ca81c31a1c00182cb00ca4dda004c0031f26196c2de85b304160024070823b04ce341c679827f0a0619fc15b427f99e6341c9a682b684cf000c3f286a307ba0f2c07082ab04ce16f42d980fb0a09099e00187e50962032c033423b80063e4c104d3812709038600180df91ce036c2c38c2c816712b4616403b9c3e091c6fc40098006002401d88e70b0e036a01dc0031f2600ec33f800909720b2c03280031f2600ec33f8009097223aa032c08307ba0f7c1e98e0704c239d201dc003001212b499e4009800616f435180670fca16ac06584f48007000c0598d4500fe0cf4105800301664d3431c8065270200ec004802301be394c70b803709aa4914380826681bf082c00180b3269a18e498c8065270200ec041800900461bec06f848323ae231c1308e0706e23894331868a81bf00ec1308e0a816700ec0019381016623ac12782611bb502ce0328003270200ec00480230166394c6f880370c821354922887910c2092c71c87970a32146c2ff86e50dfe3a5422287da816700ec059824f1bcd02ce00480650076008c24191d7118e093c1318de10a9e198c3bf8dfe80cb000c9c0803b01663a24032824f1be90196059800301be3a5c03f904d00c9037e03280b30006037c6fa8d450d8e0b3206fc0b300064e04744824f007502ce059800327020024721820b11a61954716934d01be135c6948d3c81bf082c0018655269a390c716938116b902ce72180b31cae38b403240b380064e0401d8e43041602cc74486551c5a344a06cc2471be102ce01d8037001218fc91991d7118e000c01d80091c86008c0328263049e38b471e8df50efe01fc82680351d2e198c378868a80cb019400193810076082c70b8e1b049e19549a68dda80cb000c9c084590076390c3cc820b04c2091c7448df11b2203643429086800700ec721800300ca399c0598e6b1c5a012a059c0031c96019473380090076008c2de85b30906475c12788c71bd24e1c2df8e6c80cb00ec0018e4b006e002472180230416193c0328e6b0c821354922887911a202cc13c80e11cda)) (q (ReplayFast.packedGroup 6 0x286a22dc1f103ea2802104c3e5209100262a289f504120024306445984da0cf21bdc0ef24190cf62118a0a85bf145406fc455187d03662fb82d2804317bc3d840198b5616cc30440098a8a27d400480210a8a27d400c880b0ccd008616f854501b2489c32c80ef0042188419e401985be0c2406f80190f763cfa00cc45901be202c1bd854513ea006430986610d021334459919f0c5230fc0f8896a86f715144fa80190c26198416f83f30612182c06c845b0a2a203404a8e59021a0dec06581f10c8113362a289f5099a180a06fc54501be27d2310c2df0612184c3178621018e44849b986bb040a013c154445981ae036422c85068033184c16f862f0c420062340c681101625c2340c61305be15144fa862f0c4207740fa8bf9124e006606391210d760062314c98f187e25c200cc2df0612188400c820505520eb411344cd85be15144fa85c30b9224dc4b44237882a1332015c3a123fd009e2f18c3e80430b7c06c86290042105c17f826d0d5234aa010c02b0042006401382368cb3105c17f88e28c8f10649b746138c263d5c16f461385be0c2c3ea82df07e615143108019089e11341d783cf0832089c19e85b9818e0a92266c3a1052512be257906320ea097476f44af895e3c2412990f8895f4d241288efc81bf202c06f44579bee090412d90e888a7098c12c8ee2816302c4229825104aa08f48634453899a08fc7c7445188222192170c0f305c10dee4b5894d0d921142191c6930e590b7e16f8545064627d216fc61305bd0c161fa860a85bf18bc31086c30a8a27d416f830508a603641bd44538d0212ba182c2df01b218a4310830523861a541bdc7d508a50c1631786210d860c1416f80d908b2115c8b4917d22b645d424a837b0b722cfc889437b8c4200ac0108019004e0c0c11b82251a110c1635180d9060a1a0c3ea872a860b0c3c34142df8c420064182837b0cb218bc31086470d7e0c142a2868305be45d43c7825922790b7e31786210d7e0b7a34cc6a517cd19663c5862f0c42191c35f83050a8a0b7e4fa86832302002416f464781b218bc31086c30faa1da2182c54513ea036422c845b08ae140c93985070bf60c148e580fb0982191c34986408c8f116422b80d90a0e49cc18291cb01f61304349854513ea07d42c889330a2624f2182c45901b2116c28185fb0a8a0c144fa46419306144c4c445b981b218bc31091da8a8b036422c845b0a8a181428140f987ba03e22a2c0d908b2116c2a2929488a70c3c39542a18932129478740db8fa6182206cc0db13ea03643e985ed01b627d415082bb8baa1822150c0db13ea0a842e980d905761c4c94a42a181b2036c4fa84530fb218a422c802108ae1a641858aef26de106420a91e90c8216e407d86590c8e1cbc26082a1101a484402986ab84a608f412a8ee88c8f114c06d89f50c8e036232cc0d901b627d4229864101f61aac32386588d57036406d89f508a61f649b784190c8203ec323845908ae1f722dcc0d901b627d43ec936f06160f3c22783f30c4200642dc82a48d33114c31786210d86036406d89f50fb2191c187872e8c8f1c643c891ae8c83116422d925a88a7082406d845313e9146e8239059048e3b62266d0b7048643da11dc0ff0015036e10480db01bf25040fa898c81b7036428d80df0c8208ec06d87bb0c8d08ee10480d90db21a6411d85e30d8e115456e84cd0f4d1aa61d388c08d3308244c681f512821a64353c50f25cd1a6628d89e08c670eb419f45b9875e089a28fc3f10a3d150e83590ab0492415a28dc6130645112678c86991e450c8e191896886f70894002432383e2150a169c0ef05a508ee06c80df13f9036e4fe87c11399036619180d90f2e00ac010837b0bde036c0e2842703ce08ec35340db81b60aec224858f0a3618cc2dc89588c670aec31985b9130518ce15d81ed126616e628886a88a3725944c481ed1279036e31786210d461aec2e9803101b50c8e06c85b90a360c8c22484528a37036421385fd0a3600ac01081e70d4e0c8a28dc6330a3603643d686ab0c0e0c8a355c7972372001c90b86828c67146c3194699892a3cca2dcc0d90b720c8a319c62f0c421af22dcc80b0d3218cc2dc80d90836146c31786210056006422b802726ea1af494a85d301aa1a0c7b38fdd22b607344ac895d08c21aa62c5880c8d4f163c1b946998f9a0362341c9f9133a1a944f0463381b200242c189f48b7316e406c451b81b2146c2dcc4490645146e06c832301b2082427784538b1e114c28d894689df0c241f98b5886f727d400480d981b218a431786e30c42116422d845701e6119427884ef01961af206cc6290c5e1b8c22c845b01b217b41bd40f980060a9a06cc6290c5e1b8c06c85b913ea03e4079880d097e042c18185910c6516e606c89f50c5218bc37180f901e61a0c2dc84170606477440689430d1f025408545b993ea116422b880d0b7218ca341c62f0c521b8c06c89f501f21f6c3c784170606203432d83058b22250a06cc2df13ea1a0418286830fb6196424884590042006422b87770f1e1a3c8a7915d012e4a942c080d920491a3e32c84910c5e18a4371868f08b244d431080210032025c079830318121604885822704a2002a347c6590922008400c849522f2025c952858101b240ca341c45908ae457c8b6849522f51a0628a850f13b9) (q (ReplayFast.packedGroup 6 0xa40a4857906fa1e443bd88c71f2a18340ce81a31d590df600f862b0b1e22e43118583002e00a40a4858b25fe15e4247820d0416232c0c6936b101a0214366877f0f6a23441be89a713663a644d648d1936e27ac74c89e4919722e4106820b07521b32464c12112b5231e106801f005208440c491f3031922e62c78017005222e445f85d5139607cc2c18149232e0f0c417898a91871f4c8b248bf9172272c0fc8966910f221c4fd48b98b1e24fa456c2152161224e318862301a60fec35d9338910f1efc4fb43618e960d823f1c123024a253a1bec085024a0e6c75b8eb51d6612543c88eba86a70d4c1be8fd709423f3a1bec49709363f421a9ceb71d6a124c75c432b871a0e5c4da42758e8a26c44b38275127e0d4c01480170e8a050c1958623041e08440908d6d07c207ec0f681f906fa10644e287e30b0611d44df89c31f8211842c589ba86fb005c00f8029030e2614306858b012d09d649f83530052005c3a281430656083c108827507c20df44b381f913f60484318862b03f607b444389c512ee1f4c50989c9133e1b8c3648fca910f1f5c20c898486fb106c21387cb11fd0d4e1a9838f127d0d4e3a289b08657005c01481c503861d140a18887065624a44b981ed129d0cae014801f038a0df40c3820d04160cac6ee8db31b1a35ac1ad83311c8a1dcc720432b841a082c449832b1b060d4c6d148939ace0d4c6b04887838a0df40e1892b12ea07b44a8437d87a207141be4745802e00a4108820b068a0d0c3a2814486fb083400f802904220df496b837e8e2718c431186bc86c30c541b046cb8d96481a354c07500fa11921eec3dd1d9240640d28f9887bb0f7475c819f1f890f760cc81971e0903e600183dd01f20a9438986a8910717cc24286c489bf137c2ce853a8fc717c43f1487b81e24b6243cc113232d1f46176924689c7172c23084e2815709b416e91bf01560a923dac5ef0fa2106c3da44dd88c21372004c5f1213a00240f348658dba1b6c2de486186ae0d4c8604093a0220d547fe408d8126023401648178d761af414e91ec813f126428b924f11d9012604f8049001120568d18805878607623fcc3f118151fb63b089e28fd31a6c33e85bc88d313cc1148004819f11a406784f081eb070c26285ed0ba6162c2bc858f00f603d42e0909d0d8a4b6408d841f23bd1d1e29185e10aa90f661ec83cb00060d0c3a347e38ba618223eec16b02ea0312057c5f909961b6c284406980d2154c43d4009801202ba3d6c0091dc91d9e004931c8ebb0024686475b801234ea3a9c0091b3d1cf60048d368e73002497e47338012339238bc0091db91c160048d548da3002439946178012185a367c0090d9d03de00480f6845f0024117436580120d92365c0090ecd1aa6004875c8c230024308468580121d6a340c009210d199e00492208cbb00249114131801204c232cc0091fed165600485948c6f002493345bd801218da016c0090059158e2fa86d0859b126490e9388855f011c03984b1091e49242dd847080f70abc166807b0ccd13d60398589262e186c92442758f06196208bc0fd03b101ee08b82af04ea158c2de85b31cca01ec826850284eb197415782cd0ac61a1c13a84f5093a1a0227ac00319d6096467b427587a60f6403884f525a609d232ec2af0ac616f42d98117059e34520b0c00925a6011c0b04117855e0b343438e0707a60abc1e5844700060f6408b82cd0d0e1e6c3cc85b30f2e1a1400487830eee497c33f800f1c2a468c1c081b125a64a9432e85450e2615e43ed4685855e158c99e4683808e11ba340c0031c6209646dd427584ea0e048fc466780061a043338db48d03000c12c824d1b4d199e12c82431bc119866258bb90d4a314a166c2cd0f16045a32cc0030cb236d46e7832f1ac919666c0832d066235b2320c6791c2918be38e86bc859b0abc16680031b8638e41288e168ac70f4c1ec88e50aca158a166c0031b860abc71c82cd04ae341a166c2af0b660f4c317864101fe3ea48f582cd008e13d43f146418006370c71c823f1be118be0d882af0b66000c6e18e390b7a0f2c1ec81b7068635ec1958d191b3238e41e983d90e763a441c08357186118a622d8a3d15a514fe00182550492369a27ad37915cd0b361668d4488e7095411e8df0855f1e3c08bc11708e63a5208bc2af1ce6045c0018dd70b660f4c12a824304b638a47018d1b01fe01c40dd80971d0a468c321849926d90abe0018dd70b7a11cc74a82550486096c7148e031a363ea44728685055e3112239c791022f391c0018dd7022e095c68d41179c8e000c6eb811704a238a208bc0031c6613d472380031bae14fc0808473022d13d672380031bae13d429fc23f1c0513d674283d307b23ea427a8e950932127c7398e6125a6158a27ac5bd0b661c1208bce9f1d0a000c6eb83dd0b7a0f2c2d584f51a8e0ab426c8281179103d600485d50bda03d408b83d30796079c45680af232d045e00484c50baa070c2f685c10a7e033c07b811723760f0c8cb453f8baa070c27a84f10a7e4262310c4f50a7e47b21eac3d5078e0d0a266c4cd176e2b4c0f78b44850f085414340c5801202ec0624613801203048d8460d9f2a3acc0ca8ec28157002432a80aa8a8b005494c452181362e4c2908b20899b13340f881f71595133655681fd1681116e22d8aad03f6) (ReplayFast.packedGroup 6 0x33e2ed80ce8a330fc428c429f893e0a7a491c38f254111ce1868472804f1ef4013402b882a00aa3f6c4bf2511153e1d2854e83c317ac0f0464f8f961fb2162c64f0589000e0018dc8923f000c6eb432987d60ca21afc40d06bd1eb67438d4887770eec94843598f2a0d621a5d30906951d6e1fc87ac8d9f1b3c3ad4893852e4cea38ec4091821120e52d9320866b000c19a443b87623cf21b2c7c906c90e1e2628c4485bb106c3e682e4842f0844106838681f310ec491820d041e0ba410b80f907860fcc1fd8fad0e3903e6174820f04160a9406380f90e3a0b7448f40f9802e00a44498b19082e03e4241489392963d5c49281fb03da268c4b787d917e5085e21d892305d2085c1748893041a083c1e183f321061c764a5899f03fa24844d144738196373221dc92308760bc44e5443b85d20fcc99c86a3006224f44a2871d041a083c108820b05d211cc1f0843b016125161748943889e25063c88542927b0fcc1748216924f083c108879708360f823a2c3f31eae0ebc3a245b987f616e2491c2e90492264c178899105ba25b4491858f03ee2662491c249132625b40f989229237106c9364887910e272a10bc6310c46083c10582a5042e4ce22c6c62b003e03c483c858d11bf123c28348d7862a4b8a464d25d0d8921f6464887d11ad052e00b80290295150e106854311be430c121911c91bf08f412a90e891af25140f9891a919338244aa47af9192235c4964253841a082c28d823d04a63b9a0a5c14b11a1120e20b82ff11bd0cae19589a90722269a14ec6310c561ebc21e83c3041e082c180829d055a031c08080cb0906239c21387da890708341058483083e109c490899f139226d44e7822d0d92414c776825704b6432c3c690e4890724844cf89c912aa26fc24186c90f96273a241c9771392083449390df03da1444241892c924f082c49380051dc242b437d824b214a1e3483b4927847e09041218f0b0f223cba14ec29d124e18c431587af07a60f44311850711e20414157881692774b64315801f00520414283892f031a24ce04a848e925f005c00f8173090a025a493c43d078603f4107820b055a249c078891f923e259a493c6310c46034c35d491f83964c2c48f89ca8e131c2456e491f8396247a1c3c38707560dfa48fc92113e521f60fc81ef123d17be3e585ef0b1e249c43e8928924f005c014820b0b1e160c0a2892692531d1400b80290422082c2c187891a4d249e3bf8773069124862c7896703f224fa463c20d074a231c1c1491d81e223da47ec3311361232646b891b03fa24e2317c1c50c5d0b76106820f08460b7245cc5e30f4d21863ca826b0d920d623f1c7c113f518be3cb842723810d6e1ad88b912690d6e3f188c91355092631783af089e09241e1862f0422082c1d78345041a1e04058409391fa0d6c049900886b70d6c43090b691fb43fc43090108f530834105906b26ce4402317c2490832262c124841b13f6092420b89a50c5e1e543d448ed842a0bac83547a98382092420a83ff1362266c7c589b88c5f242c2f5837d0c5e24fc0fa89f28c5f3cfc7a887bb187e27da231c463144114fe2f58450849309241e5844d0c5e09243c6853e8c5f09241e584468a7f083410584731c2e36bc1218dda88e70834105853f08e6370a220c8d9133509f61d784468493092431788ed04fa0fc41fa8441123a1a8c1be88fd0e5e1ea248ec8ed04fa110479f427d933623b43178249041e08441f083af0376082c0e18919003e071401483a9030e24fc48e827d1ac606546c1491d9ad206546c54919802e00a40da81428c7f0834105863e91db18bc22383f5089e1f54227820b041a02c431586230d2a1f5c04a893f12ce07ec4f948d993ee1a944ef462f8c5e23641fa83f111da3cfc4d88967024224fa476c01700523cfc0a1899b041a082c4d882151f423e7c1238eae91b31134317c20d041e0844105862f11b20f82317c441041a082c3c580b0849300c48e088ed049211043188623041a082c058862f26b1092679f824884c30834105824704c2413c388905084930fc41be802907ea005c1f881431242246448e89af1272258410a812104912476106820b041e3a94175896703e207ec48f892505bb03bc16e49198f22113a476c03123820fd41f888ed0882246447ec017003e0df479f80970d261ea63d488fd129d1ea64908029002e050c318862b0c4618d4105891d127225844f781210f5124864938948923300c48e083f107ea23b42208919124225241be8f3f124f26640fd89228493083410582489243083400b802904160df479f8143123a24e44b08215024209267d08f9f04923eaa48ec93f03f6259a2a1c20d0416150a48cc44107ea0fc44a7837d1e7e23f64d781fb125123b6106820b171202c2475cef3048242da471d0b90486444246fc20f04220fcc99c933107c1234646888df11c5239e9858acd12c1238e49f8623002e164497f85910c56007c98b835313ad237e46f812712cd237e1be894f135e07c40fe8973101626a245cc8b91251235e46b81ff03f6255246bc96103f22712468c7e30416235c4688eaf048608fc75d87911d6523460d388d091af08341058f9f1d62096c12b8fb30f223ec2468c241049e3e8c3c88faa9197174c94a48b9824e246a1bec58f127e005c2c7801f0b16025c2c78583002e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7c01486350f2e17e43db88f31296140c1e8831f08fe110c2b3429d8296000c3118017053a0b9c18784390c76146c97f894b01fa204a21cc2e7061e0a740a580030c46005c31d847085cf0a7400187bb09da15ec405894905ce10e41f885ee85cf000c14e84ed0af617e43cb8303029618ac00f843f10fe040407e82e7007a198c23382dd091d198e311820d002e00a431a820b25fe220c29889c109d110fe001829d09da15ec20d89490606202c0a587bb0c46005c00f80290bae253497f937507e210fc19391d50cc6234479d895b03f624d2331c14b01fe12c4173463b8f76146c36a8768853b052c00187bb0c46005c43992948297000c3dd814b061e0a748b288be853b052c187829d00061eec28d86d511e61dec392414b853a000c3dd863b098a232c108909720fe13cc2c6857b0b5a040449383f10296279a31dc29d00061eec2c6880b08720fc41fa837d0bdf0c9c4c581f112cd16363dd8887088313b48b285ee8873000c3dd86310c56083410583030612110400389270dc615ec00c9295238223c421c80ff26b115ee4a789f289db255c4f9429d853a0c3418480030c62188c2bd86bb12ae174c4f9429d8b1a2214276857b061e0a722bdc6310c46205a14ec0c900061eec46580fd0af6239c2fd842325e21c5414e458d8c62188c31d80ff0b1a1b0a31dc10501e2000c3dd86310c46221446591ed0d7a0c3c4ac458d8c62188c8f688f10e2a1af2221d22d0a610b9e318862b0c761b12157cdb90cea45ec2518f2a853b18c431585fb01e2293c15742818192176c2fd80f1102908460648dfc82a72d345c1403f92ee2d344e24003807e18c4311820d05021c4c08087af02a60c24221843d0d7a253443f8441000e000c8e041538e26040410881530539084601f82810e26084414ec71301fe00fc18882e705021ebc08086310c46083410586bd0fb60df42b9844100060a743c19342853b005c107801f004a1ce445f421181fe18c431586230c6a084414e83010b1a1b8c3ed93510eba0df22c6c29d042218ac31186350f2e1d741be80ff0b1a198a3d7c78f0501054e107820b0792054a2c6c79705ce16344a983108b1b10f42c647138502083410586bf8f1624ba331c8e723c620bc2c6c29d06210a06106820b050204042c64281841a082c140858d88ae1e442dd42af8dc64bc2140c58d05020c04184803f01fe034c15786310c56198a2c6c03f0c62188c35d858c8cc7293c5fa86e3127516ee71b90cf20f60904786458d8502082c10782ad07ee0f0c3f1830906fa15ee41788e6855f18ac00f88e710fa4a5404a84650af6123a140c03f0c56188c2c680ff02021ebc2dd86310c460a0435f82af0b56198a35fc6310c461694331c6bd10fd0a0631886230d7e0a02157c62b0c461b14389887f09e616b415745bb8c62188c00b820b1baa002c48f88f7215624c444185bb25fe198a498c20b000a18c431186bf2162258437d89da91ef18ac31187af897e1a522c6c623007e18ac105820d08ae1a5431886bd0b1a1ebc46cd1e310160c423d7c58b133627cc46c898b0f5e07c44e5912112cd1636106820b21de42c41208f38807f0c3c2c688f7007e45943d789ca850324c4121917b1ed20a048c44931841a25a201fc03f11ee163418788cb11cd00fe187830d002e009406a8931127e0094186801701aa24c401f8966926323dc2c68931041a082c7af8f5b048609047b48ea30e3224cc283403f804a0c3400b80d511ee1634498830f0c56188c105810512a216ac2d688f108ca1c6438a82af007e25840f78980807f1b9401f8243047e45ec8c48965228d00fe10690e121de43a486b930b093e00fa4a8c8f70b1a0c3c94a88e6927f264c4aa80ad137d24ce187862b003e21f4473857b126523de2c6830f13961f4c3d7c98b03ee27ca2c6c9310c560834105887b0f5e163438d8719252a115c23284b50915163643d801f0052141c2c6856511ed1ebe4988bf5041a082c3d7871b0e4624ec080892f8f1e1b323d7c93110f6083410587af0362115c38c84790a0d1ebe43d85fb12620c3c00f80290f5e23dc49f8101125e119440a493f9262083410584570e3215942834931927e258c07880fd01fe0c3c106820b12be25744a890571dc62584125893120f5254618780fd01e203fc4af895d127e0c34106895112d343bc8708f5f05030a0426c899492a30c3c07e80f101fe257c4ae893f12c6090411f89511d463cac79c896589b224c249fc72312c603c407e80ff041a082c366893f131524c64c081f703de07cc4ec89671ee624c249fc1f703de07cc4f989671ee624fa4b1c30f139525860028f5b09b242c24afc20d04161c8438f845788ae37dc82b824f215525762b9887f12b3176c47342e7841a083c21282e692af272c3e189f692570e441ce892a92a7070c1fd91c092a3083410586cd0e463c3228dc51b13e5253e4fd87bd13ed25362d585ad2381252e36a8db69293070c1fa89268007000c6fa823f1c7923ae1d7837c81b717c406d47e3841e082c1fd82ac8a371f8c4e54253841a082c28d825311d50de67f290070f610dd61bc837507c1149e29388ee900b07940f185a51009251e00a801103190da61b78369023925163e08a7e927b0b2c2794023804600121c3c6c7070d249642d8ea884a70ba412945ef8bde0df21ecc79907b1) (ReplayFast.packedGroup 6 0x22fe1c68315113f08b41ae489b845a495a443c50f244905b60b68024910b2eac43ec7bd175121ce55588658f7a2a9a422c027102f144c22a48138bc6009c28a92192449201617986c925ca009a3f4d219004d1f8e00e801102911f760cb8fcc8f9f007424740cd819a00923d7d1e317fd1ea61d2889a8ee3187c6df476987f638ea3aec3b311810b2e16584f68eb7098c91c474595c608b45804739826603349b9473380f61b4238bc11d00491c4e4648a5c8c7f18fc97f470589ce1cb2368c53d11dd1b3e2b98fed23dd1b2e47892948d57056c46690988b2f165c29d468595421a060fd8b328ceb1f540b3414b8f92052a337c41b0f9a2f2a333c7bd19a10b6686782d920f516363e6858c8cc71754422465d87ea310232cc7cd1e7d18fe00a85308c771f5c46542758d26236a0a5c8f30daa1d5c3aa814b04ea1a443924639882e1f548ee4635875e4992318c7d525510dde1ad8376843f087c6bf462f81521a8c43f452d87523b6a292c0f723450ee624284c51ca9033e2ed81c3098a17cc44180cf0b82039c076852d0049007e00f83b9026604a407b40a38bee14942ec81c303ca468c40a813107a6028a145c26b02a505ce1fd8f58803f05cc14583b9003e0f341e180e9232e45fc1ad462b8bee03dc0f28815016e04c2311c41b0f9e15ea30bc30d0c71184e296817b025e227a308c16b02ea0d6a2f7c0f71009174610792ba88ff05fc20f85d903c6468c0bc85b106b611fc2df417f81d205fa2dfc03f1b7916f6039934524911656039925c8a331f5428c458d8a320a3a2bdc30f23b90cfe1d7833e8ad3227429d45678f7601ea2a8c46f08da00449a24543a14e0d6441c42bb8be20aea28dc095020914361b882cf0f7113b68a38f33049643a2275c4eb22c6125c8b844eb894612748ab44e780f2236a23fc35b0aa2029a233c12906b5110e1f3933288833bfc12590c2828700940a18149017a3dfa21cc3fb03b100863e58020809317b4926400380060122214c0030d950236001808c86fb000c3ee437380061fa21b2c00310c90026001800881eb000c07a4161800605821adc0030c25031600180c48677000c94b432b80061d6a13ac0030d9d0986001873284a7000c38b424980061c1211cc0030da1083e001861681ef000c07b420d80060d92105c0030c2106de00186848297000c34041458006388a098c0030ccd03e6001865c807f000c098403180061962016c0030b2900a600185bc804b000c0164017884a108411a4003802e1e3c001820d041602c43c58016803f074c0ea83c30b4a079a00bc003004a3cfc0a2803f0006009412483f326721a8c0188927002e083c00f80290416052c2bd92a9137206dc04b80f917e616e487687450a1a050c11682390b0e0d6a11cc20d04163e7c12a8fb2836f000c012824907e6052c95489b9041e082c5f985b904ea1e44001802504920fcc99c86a30062249c01f857b21da4aa44dc8145041a082c355872d0a1a09841168ed4829700944758003089e00920a2c003004a113c01283b3000600941248429041a083c10587911d4a16e407d83af1232007c00b820b041a000c75280970afa161c005835b1f5e090c7df40f9802e007c2df403f8006250c012c9cb004a0bdc21a80f8804b08e401280030f52119c00187a9004a463422040258676009422183b106fa052a012c33b0052007c01281450322000c106820b0f5202c423f803f04a60cac9a1858f0a361edc276403f867606dc01f433b828a000c1068017003e082c11c87a901620cec12980970d26162c276433b92560dcc4da4239807e000c106801f0416110c0a5858b0ad21e44752414b8006146c27688f30efa38020a2c025007e000c106801f0052082c1a7814b028a062411c837d0a36430c2a187a91d4e404c3c3877d0ad212dc31f91290922443c337873100d108e6001820d04160e9446380b11d161dc49a141458296000c1d587a90b1e146a012c00306761ea421c803f0676000c106820b0162005c01482390b0600940a24373872a24b219dc03f06e6110c95d851b0be20aec1be833b076224a21b9c03f0006007c01481ab06e6139c1d2837d0a362502273c029003e00fc0d5837323f6110c233c5790a35110e0018940807f000c106801f0052082c221803f09ce13b428d814b09d60f0c1728191031a200c23381af0efa3a92233c003041a082c058877106920cac82c84671f6d13ae0a5801f005218bc8c6819089cf00fc00f802906fa139c1d883a50af20632273c37d0006083410580b101271e141a4403f8886024c105820d00063a94001820d041602c400b801f03761dfc04b858b0a36200c01f4093800608343c8877b0125119e105834911fa119a23fc003041a1dc4049c383012626e2233c003041a42fc11f90fc8887000c2a187910f51054e20891a8807f054c01f42398472272a21fc5d1252910e628d87fb09d9052e210814a8853000c107820b261a09221e8c72324f10b9e8ce82e721c6090479642e784b6090c77542c388521cf20a9c15305862612012c017003e00941be87850f221d9a161c03f169a07cc49c429d87f21aba11cc37d213e248210bc26b0585052e11c87611c1a085a001c6310c46000c14e814b0d7a0c242c6414b853a1c54187830d0296000c3dd86310c461b0c27384eb05ce4a5428d42e7898a)) (q (ReplayFast.packedGroup 6 0x25ca4c1d1e317d925de15a885d03f62c3a318c303267d059e0b38ca912ee0ad40b38631193a484c2e380f117ea478c417887b09d60f0c0a78983232e044c8f291df0a0e1b1c3d3890d12221fbc4488c610c061d2c491850f236e261452d8c94930b1f8c2c38c32930723c423286c708ee1e9c48687ef18c21d2c2ac498183ca06a4081447f883e468c0f185a508fd25de0b3893092831b4c3964631856a059c90981fb162e07ec587805d0b8e2fd443d8af9029e289c3a5890d12221fbc4488baf0c062c3428785871281059e0fa82b5061e25dc1fa87d50c7236a431891dd02ce0f3c2dc8c7113022eac5b9892316c926065a88b4311da2d7a4bbc30f03ea07ec15a87d51b52113c1d4897692f303bc052497792ee202c5628ab112462aca4bbc80b157911fe0bf847f02f20d6c45d81030086075231cc3070c7125d65fa8c6090cb03b4432497397ea2be24b8c51518fd0ad62658a9303ea0ad426580d9172925be3de8cc280731eec01c85f68e571cac5f249638d4a329a265c2b523c6132c4b18a2c92b331c44b644cb83ee258c53f82b5082e132c4b1830312b2196c1fa83af12be1b046388a41154e298c3ad896d85f2085483148658116042a265c1f712c629fc43282b50faa132a432c2b510ca01748d089368e571f045e344cb860e17cc36c90930e5a1cac26586910d8525ae1fd80c7060246fc35d83fb04da031c49049698db20c1c0798c0e92c707fc0fa896292cf2e043e08baa92c7258c5c049658082025a4b1c2b5082e0c0c4ab91dd0f1e196a4afc30304da16e217fc0c705fd24ee0fa888491c72cf43de8b3a90cb105c1369190856b238c16e82b4908b102442242b591c6202c15a4845845a2cd215ac845056a2a4a422c2b503ea2e5215ac8e310160ad452882b5106707d45aa42b5908a2aac42282b510ca21144b18513004e1b2448787f1106629044b18513108a257c15a90911275258e15a8aa7108b238c405884512c113862e3889110ce13824b0c1f5175521f61798e50908b07d415a887d0bc6171c42281f5056a2ea24afc8e312bb2174405895a90bb202c4ab42b5856a238c187885d07ea19d44ae87d51b52113452283cf0b7228c42be8c71042a292c28780048ceb0c3c33a495d83ea0ad45aa485d90ba280c0f8880b143921760fd81f510162aba15ac8e31016238c3ea830f089e0ea41c48da9056a25742bd83cf0b7228b45558795148229c4531826b05d608b418a83eb10b9257615a895b945a25660f88a16856b238c3ea830f089e0ea41c48da903ea255c2bd83cf07fe16e42be880d0a1e0ad40428bab106b2dcc5b28b49045a0c5413582eb042a0d7c41a8264856b2eac2e385e30c0622cc8cf82b50f4d255e0fa87a183f62b0a22ac5e308aa1e824aacc270f7a30924a9c6a5167525462bd83cf1b5216e24a7c80b14592536115802a9293159498945b987ea031c2dc92cb26e5250e20887951f1524ae1f98309267d05de03381768cff19fc6b9475b8d4a2902376c6a516910ad6363872d151a445c90182b48cdf2a3c2308a9a8cdb1f0c66140bd8c6e02f2286c3890eb50dde00a8376884b1094286437397de0dca315c7010dd9085e17782168a4f1e6429340db8ba6036a1b0c40d06c117de48c921e8b7b101433644b1896216f219ac3f10cdd0bfe460826d082e0bfc1ed83f306690d860ac836082f717dc078887b125620540bd80c10c55250653a81fb161105060638140830305ec0c0835a927f0bb451f493584d6118a493c123186d20ce352883291c7249c0ff81f7145a24d4078882f10f60f0c1e7817b0302238a49dc5e315322a9c49cc7e9244924d649381ff03fa285a3e8c3e70fa1249e493893394fe24c60fa8b80924f29fc43d818102f620bc1e783c301e21764471c35b1fea074c0988043020917660fd8b14814717642fb80a301822052309c5f70c26238c06080b701ee04c40f248e38bee184c09e85ef026203dc0b6446387de06fc18a8462827b0fe409e81d290670bbc38543ed83ea2de20b6d1a3079e05b440a4373a5020dca19cc33907da4a3a15ac2b521c11106022804307aa3872123c4412202433c1238f0c8883110412e89268fbb00cc2f98d4525be0dbc2b64487890e0012153c06710660a9a388c7dd20411b8e2298f328ce71a6c33987110dc5121e24388e2866b0cd4152492f8bea3792496cfa920bd24ae24284648e7f29840fa8b628dfb1cfc15544ed89da1d6c786824f219d026630d80988de7445437691750de645f2376c6ed0dfa45da416c1c7105905962e38a928067059465a8fe523f2401c01949299fda47b2493c2451de124861558655054909c65f786e30d7209c205ec025017a029a48fc7770ad90fb61f68b14923324643e19360923332a43de8ca68caf316c62c846118ad03461fb80d08b6f169c2db434b88da195c1a5466d880e10045ba40698cda01a247ed17b0dce460247bc1c7241523be1b58fed055909c613882aa83b7076c38d8802830b01d48f3417d830a05f401248eba2be1e3c89646a18d4200a235cc6b90d6200a2165cf7b05951d6e3ad84ec91cf1e0c3c7834691a31dbc3bc83468cbf482414f865f229d13ae20384111b25087610e82a8889344cc7868497227105de275844882db16a405340cd82ee05b205ec0bd019923262e285c7171d231e40685152449) (q (ReplayFast.packedGroup 6 0x1f4c304887b01e22fd447884650da615942458cfd01a904c615d85d50be220bc43d80f117ea0f0c40a9197018202dc089813123be38ac283871b1a5d173e0ef8f8c8ab71f4c4c54543891e49ca261c8f108ca49749a9807302090ede54983b714fd10b6344870c876f2a942a189931f0e0edc50a85cf1f0e28540df85f1149e21ec0788bf50af22aa40a7858314de24c454f8795152e179c3a58a270a46242c486885f0fde130c92a855a876f150c5528993149e0edc5528a1314a10ede4c98bf514e215e44988bf510f62aac550814f1c0a244c3fa8973076e10b4942497385ea25cc923499394fe26367c3898c932328740f78a02931b28b40f78a168a872a944c68aa7152629fc5098a4114a21d6c1f382fb04d6293c55586c917ea20bc53883c3132224c42a14991815202b44158a1681ab12d44a380d5020921e61e38878931f0e5c532498d95262a945538a7f0d8228b43ad81ef142e175494a858b0f162034288868922e924fe4c6893f14f9263617a82ef146d20ee056883a931728b40f79165142d26263e48a38930f062c8094985861219724c1c7cd10b926063e68326829b0534105497794e21d2c550404f854a043408489211fea0114036897d009e00942bb931a92eb0e441cb8a5492e70e44538472fa612206439741d987f2318c097835b03b125861c58a0692bf03c40844959941229dc0938a5692af43cc87a84d71ec125468998f6309ae4502498caab154e1efc53f466d8cda323233ac675149e059a09ec13d01ed0fb60ff83ec8e7f1cfc5788125163d1cfe0908123188d059e06f8cc50bc6059c06f82b512de07fc0fd81f50e7e321c5bc8b0b17ea3164513892302b21d2c4868c350fde296c8db8c848e7f202c33ac1f501be2e52323ca2702b21cfa0b3c16701be33120b3c1670a32037c3e081f50f7632343238b9482cf07fc06f81671989103648687ef236d059e28c816701be07d42068b9482cf037c15a81f5126225440b386751869059e49181670cea31624a8c2b501be07d44988b7916b60fd41878923267e2db2498cc870cea2e420b3c1671919146606f81fb1649103628c8c8c81bf07fc06f433d8f86334206fc931081a0cf406f85ff149e17da498c80b081920d62a2927a881b255c41a833d1262037c3dd82b508360fd40fa844d08962e7c1d783a912a22d945b992f7060605643768b49081a2d524a8c1f5175124ee8ea8b7290bb0fd458c447ba51a11ec33f854e906b0cf441a4557914e155a41ac93b01bd199e1f88b848b3f199c669433d81be1eec19e87fb0b3d0f5618a83d48bb3106c3b08b8507524a4a2cfc2b501be0cf42ec859f07f21eec2ff87af0d261edc36a88f302960f34392877f0ee6474a3d7ca5b0b25167e19e85d90c46037c15a895f19d2062c2cf81f516ae2da41c786010f7623cc3bf9018822f1edc1e188f30daa17e4283919524e6082c34881170e59176619e8f5300b9167e0ac815716d115a617591aa867b0ad42b485d90f5e0cf441a8ca9193a296c64a8c6102b21d2c5d787ef121a48ac36380f110f623c42838cfd18c601f4124443982b21d2c8db433d906a10e42b485d90f5e037c15a92130e56327461e833d19511036135831507d608541ea82eb260a213a19ec3eb0f2a31840ac838f06c20c54206874b109e215442892b311521b1c2ab859f12860f046018269067920d65fa85d88f5f037c3dd8647883215ea30bd1cf236d176621c85690bb2227c06f45d981be1eec15a83f510ba2e140c5860f07ea1eec5c28065061e15ec22783ff18e20e240fa8b550bb22d9c5a58b75042a0bac0ac8fe68bb307d43ca883516e62d945a4819b06c20c541758d8925e915a64ab880b0bb10cf6183833c89ab08546c2443981be1eec3d786470c0207ec15a8b15193a0fec06390910872074c64a8c3d023e135465485230b8e320c4a884610ad1135618680c70f761a4c26a83230c2e043400788af090d10e61fd80c7061a10e409e81d3126e04bc2d280f713012546426836112e91ebe06f89570f5e227e0fa89668f5f1eec185c30b12a1037e0ff80de8c6f035c16040df81be202c3d740df83ea18dc5c082b501be21744ab81f51ea61b045a483f503ea2ea435287cd170a062c5b98159208521760fa8b9e86d30da41ad46378c6e1ebe0fa80df149e2e0231bc0df0c6e21721eac4090f5d0a3614683d48cbb0fcc632463788360c2432e45ab87e60c243e692a881bf07fc06f4439818e0fec73f843903a605fc2d5812f0c6e33823d7c395113d1cfe3a5907082cf0fd48b940df81be32a4405896081bf25cc0b385c7056a178c39f897712b2261428980df0c0622cc8cf8027144e260a06fc0df0f5d261663d8c9b144e1d2c4918159121a30ec3f78a5b236e324a4acc5e30b8e2564289895f03ea180c5b48e79116525de39f8bf51261257e0fa8b7a92b307d45bf473f92e6059c0fa89771016178c2e382b50e7e144c4ac86031166467c4af4959856a1cfc1fa80df16a20c0c60582ff075e2d0c37686c112b22d7a06fc5130bc6171c06f473f98f62e74513874b12460564486873f0fde296c5d78b9692ef07d44b9816710160fd42f185c71752144c30188b3233e009c3188b5492bf289c5b942ff85fe257a4b9c95712e6202c654497392ee17844ab81670b8e202c0fd8b130a26180c459919f144e) (ReplayFast.packedGroup 6 0x24408087e306021b0495f928b000e1a8432883b5060203f43cb82c7059e08c421288010b5e0ff40e883688d431a848ce47e38366064c18880c711fd090604880fd04821a44057c7c9015e082c47942418f920904048830d25160c1c0808ced0e2a22c46be82350d991e1e135831510ed09063e4824082871b540a1409181221c8c0d9477d972607cc6444737a2863c2412790c880d31cc4034469b8d4241d2328c6510d3632ca391cca303e62e92350c9990d4207cc10a8bc48d4308545a2469b83263c240d0819b1f9240742be8587106919468a1913d094a3c220a6c54507050246328872301221a440a688f28ca3024436a87c90e4916c64d78004853700148ce84d91e923d541278ea084872d1410a8b6082871f2439287870efa1a3434887b30f620f341e785af0b621cdc35040918286090c18681b303260ed43c791d481170244045802484871b0439081430d8209063bf88f282871944180830d052e06cc04c81930522050c5fd864909221aec34d878b251a158c11a8a2b03163ffc80f8f411fd2090476180ff096e3dc471090168287194418680990366064c121814285230e6c1ce8c388487424447f41438602064c14d8143241e1f8c0e988fe8287064c14b829105361e5c36680ff157e26640e9839b0fc6010c04b814324f620b4210857d001628ac7ff82432035194636088b10e2a0c1c39086511afa158c6f58235031628ac6d58ffe935f41cc166906e8d8701dc03881048ca3162436083070e2a22c46be8235135e19448c986c2935f1b0452c87210e3e1c543c986cd01fe1cec28349ad887225ec91549ab81fa240a040c0ed010126a64d482fd05e2307a4d4cc0105e632822b6c5f3019a15b24d3cc0115ca07bc5a94261812a04320f2c3090c150476186872e81ef083c2d385a503ce07941e680e901ee098408e49a5811e083a4d1cca5167207bc5d344398bce10e24d0d23d03790b8618386d905c1267e1149300933b20a411d499ba186401c894461791ee03121b0c5e706c21d2c0ac8616933330e40f98b6090bf107c0bf81e310be04224cbd28b1052040a38ec71d234e30324cac995034e067476749959e16066c80f49938826057c3a59271245526361f78c2a9317308c1168c7890bf05e40624809a1ee220482c473d8f760c9a317c01d00224c7a235c46b09e113de1148a5909ed0a0e928862f05051b8621b9247080e308a310c5f901e61b82043c491010d033e2f980c90386131406786208dc31b8497844dd8a221372397c359011e262a2f7ca21024e49aa277d0690efa202475243c1862a1e545c583c10f3e21447b543e9800a136483a42c9860209b449241b3994606cc95782c885a30c04136885e859333540d984ef0f3a17dc02782c905a20bf45d28b3707d2130e5fa90790e5e31dc4388cce85a324dc1fd8769018e16a40e98129174a02f606380f70bde05bc05e42c9898613ba0d9c4ef009e263466a81b304da0c0449286d283671e743ed85f70d824afc0f78b3705fa448c74f800701e63e440ef90430366313c63383f92366030405b87050d520b44164873c83670e5c0d9914c931b13bc0278cd50f3a17dc26186d310b6101c6108c4f181a466410445df81da0092261c79d0fb617dc36092bf09850efe2f5841102be1d2c9158bcd121e0efc5c34359905e21ec1e7816902de083c0188ff485832134420919f0d9230fc11683590bbe0b041df80d706ba053c0f24871880e21c24c5c87b01e205a40b78031020513be2778ca292e71404082470581fa23c2277c04f09de1c1466c485f86f6108c4bc470590be1c12498c39116dd217e36983fb005a1da406381d30252205613787d9804a03b408247b98b2232ca33fc421256913be66c8cd509de478433f84ee8e5f0e4463b467f8eee15aa282c089004913be61084ef05ea141436092bf0eaa0c446d582352179141661084ef009e4afc3dd867f1a3e313c63b85050e0b293c5d245058f764afc1c885048da707bc59b450597c20f9c282886b03de22ac59b90a70152319a33fc3e505ea347c5f08c7704d60e2c282886b1156085492844ef809e35bc277866f83de2e92277d2bf0d82013c1d5831105fa43e41cb84ee8a0b110c21b82f5176513be59b8c4f18ce18442a744c386220bf4891437986f22a72149c42123fe0a4c33f87b8889b04ac09c802484df09bc7fa43b784ea1cb2027caa50af203540278aa5076e202c3ec830f089e1e4439686c70752162c2f692950da616a428280d7145a29c45a38aa0876f035440580d5009e2a9418787d9089e3d4c5bb843f152a2a8c5178a191536162c6d683a90cde1cbc5328147031629cc093815f1f2d013e02785791549013e06a8aa50986202c1848f8707e61f5c2c5892b1b5a160c226844f252a062c0a383cd079e169c08e804f006203b41db8464898713bc06a8aa50fae162c8b292950986035c0798a93154e1d6c50b8a4114a20fbc05690a91ede085a277c0d5154a1c142778309152a2aa455187d70b1624ac5f98aef101a062c5398a2f14a614440af82f320151c1606a880b01aa2a942c5880d0d822a4c5538aab0d1214443ad87b50ef645d206ac0d514fd1b4e1db85010e090ede47885950215035655283b701aa26342f8855b8fa6162c2bc8609026321ec07886a911e2497423240d5954a0edc2ad85f10262)))) (q (q (ReplayFast.packedGroup 6 0xba418381b919b202b44cf899d01aa0eac0ea411980d20c3404882e9060e06e466c80ad133e1eec3928723154a0eac3bd8c74815b1c5452c81b718ea0eac06a4091989e328c3e480ad061a2f8410a8397012201a4186899f028641ea056c397061a063c048830700d20ba435187150e421acc35684291a3e10dc43588ab17c213546104091861a2f8410a80910f3a02b206ac723154902b6034830d0d46267c00286e5099e1f1448b88990a390246034830d01220e2492c8291072e35f453d8bc50e321c5410a899f03a1024603480ad0f760c1c18682e919462e945f08c21031e08541358285107a212c0f78b370d5e166c1e3811f1202131c1998315012231dc38a86b3085102b6183830d25760da40ed82c707a2046496f899f05cd02460a1907480d30354034830917c101a662780d500d20c045f0406980d206cc14880ad01220ba4651872317ea4a741f286e110d2336466a8c21058231da06ac0ad00d2024413c86c1257e035418181e3189e09e495f86c1042a42c40a684450736013c3c581d08447336466a8ba50a7e30820e8c1d10b0208ea0f1c82910c60c9c440844504b50536858844520e9035613c92bf0d8206cc3ed8193052245341da80d52162085462740d5920222044148fe323123ce40cb824f20860dbc87740ad80d202443dd83270bed01a618680d5061a0244187830700d202b44408c4f17c21a340a6925905223fbc027414d85d22fd411a82ae815b0c3405680d597c2313c0348bf505d20c3c183809100d208541f58ca3072e1b84610840310da20dc434884d18ee36ac09b831506ba09940cd80d4826f130c66c40ad861e313c97080911982313c1868be107d601a418382e9015a05341148a59251620a4431813704b505360568091189e0c345f083eb042a1eec034830705d236c40a686a319b23084208826b078231dc14d86e50d9a35142d88725001e1cd20a6c0ad01220c3c1868be1189e0854034830705d2053483a40ad81220c3c6608c4f061a2f841f58069060e0ba40f1822914b24a2c285890110c602b409bccd9184209ac5fa8c21082231dc6d583c11a4a136c6f140ad99822f845fa83b51b563d747da90d521d602b429b8b37026e331a0f1c30f061a2f8418382e91946078c610826b19b210441f5821518ee088c1e092df1fca37443cf8dca83c70a1c186830f17c2085418382e903c60a6e07f92150015078e10a87bb0dca001439286c706720eac06a83e91946107c10a800507d6330426c8cd9184215a4208883903f2210459b8b35250e08ac06b817f0536078c0bc835a87d3428c1738d45001e423c1668f8086733f94157cca304470fac10a929d1b5636841118cd8850f0c341878be1060e0ba4351814d91622fd41f58215046a05346008ca518be4104135822d1b420f020a6c3eb042a4a746d58da51b420534111cc21050e31da0a6c3eb18461e1c63c4069861a0534440871f00d20c3c6278be10d26085497080051966088c08080ff00163d342c083e90efa0352111ced9010a1284027906d0b1220620a6c30f04460534080830d10520ce40348c4f25f641ec7a6872107d233020a6c30f029a088e6518397189d0536034830d060e0ce41878c4f25f61334114822304422404431861b09d613b400882af01aa053465980850a873c14783849f1e0105363bb857d02990abe2c08591091e0aba275c011002a3cec06a929b0c19133618386cd1a8a1b9483d90731db200142d8906f0e421cd402f80fd1e9a0fa404f433980d20c1c187830d0dca02441748c4f17c208540dc92e1067220a407f800b000a3ddc4d78d4512910ce6187830d00d213ac6278be1042a1eec2c081d50452296411085910e4a004492e82af8a9632ca0ead0731db2001425287b8837349640ea4069861e01a419c81bb076901a63c88307061e0c3404882e9055e150c0dc836f10c64b7c6a2822b19460d3c1d580d50712313c5d1818f086e21b441b8be1042a0994042878f0f12425485a8ffb00d242ca0dcc307055e06e47f2878f0e490ce619c83ab009d0abe0dc830d0a861564114928b0f1e0abc39284cd196515662a1878f08ad150e1c4830f01220ba4186830703aa0eac275c33901a913364b984c086730c3c39141d5989e07542de818f17c233645d28c2109d631da143c26b078107565e283eb0a8506e618781b907561c8c06a4191802a00440c841b9861e0ed42c0830f01220c3418383890e422964458823508ae0ed438a86a305d2164465981b90b120ce40ea80a901fa1c14283919708ee0f8c2a18be1099a0a1c2cc85a1107222942d78ba5199e31dc3a5815f0ab116be6288c23174e31e44c5826b0c39150e5e28c01194a30e45be8c5f1f1213ae13581c1078113360c78be1050e20fc43384cc83ab04140ea84e381da150a143d0a9050e2fa2266ccc109c6331a19cc33925d2268c26684eb134e09ac62783c1166e317c0f78b6e884b3c240d08fc88233096c0e88d730c36088a030c06102310da607f89028123293c04842c78e2a1c841194241861e2602048c0910f9a090212dc73704b609341318eea84b7438c1258f2c83a3074412d825704b23cb212dcf0904b6450a120c091061e0c9a0e8d0752146098c76f4091848206cc048829103a2348c16383010d824afc3c8869a858f024412087e283a309040d982910326) (ReplayFast.packedGroup 6 0x13dc89085e102ca180c2898aa689ef0cd443988b3233e13dc7028aa689ef0cd455544cda2422a4a265c24903a512161f4845b08d707dc53f445b945a0fa60fa827507d20cd4890816687d307fc0fa85ff06ee037c5bc43b98c3e186c3b640e78bae131407680e7018a11ac012431d8f2e17e4418428782de28b213cc27914fd09c65d487c31701085e00d828702de2e7c0fa81f1042e2a8442d8b32842f2e7c0fa81f115422ccc1d683f1042e0f3491d421798ce030405b91b3026a0eb41f883e881ab0354284401b8036133c2c084ca8037160400d40b592de3312045c319026a319c05b80c106b6033404481bc8037006c14383d102de022c30781f505ba21ca045c60f03ea0ad489081f105ba286405a86c9181a243c3f8808b141e15c440685150639022e0fa82b5224207c416e8a19016a30344888891104e243c42385e507e2231c15a85f3224202d40fa81f11432220c1dc848501ae039c10b81e108b6053c18480cb04e2043433d8ed10115006e14383d102de13345ca83ad06320fc400d82dd0b1215fc40684eb910a2ea45d588131731138628a8ac51576178c49c44d98612032c086826f09ab023c282401b8c660c3c22383cf0036023c0448025018a3fd2266c28702de0ad489082758f4228b207cc7c9098a252c36a85f911e61d5407685030eae09d407c8724898f176c10880c9125111ce065830d04c20a0a143c28702de2e7c0fb8c9c850f05bc143847308d1130e0fe8ac288e707dc0fe829d15850a1e14384698b020ad2143c16f170207c414344558d921c22222c0cb055110f62898970885b17cc7c14429819609821e8cbeb07830f040b783d1066a0ec46138b5503e22ba43d5813526e6183c42d8581080a304c0548c2512aa2ed460e8bf70d4a144c51384e11221101618b83f9026a319c30889a087fb0c3c8e283cd075a0fc491d43e98cb6040491d81bd0d521d4a1e8cb5503ee300a1e0ca5102de20ca1bbc29d11fd0da617d8a3085834aec0b485fd12061e5c0e2858d0f9a48a4410858909fa0b021b3ca6101be31220edc08901d2042a0b7c80b03b605bc61e435f8e2206940cf8f9c867302c4414875886673b4c78681991d7d076e52781da863b0bcc2164293874a1d8414941db8472076a160c5311ab90a6e3de824185de0a6a11cc3b1105e21ec12083cd07860abc0d6869683b705bc11c880b05822a044a282c103b62a02163c74b08a90b060b38287853a2c5211cc16f03f6202c53f42238e9225320b9c6c7262901861fe806082df0a1c11181fd15ee05b607885fb105e21ec1e1816902de0d6c1bb816d047102f60b989370ed204a42d480bc855f20bc1e7887b11123fd44d242919896037c5314287949e088c14882868537178c36486a511c10a460fe822305022bda143c16714c50a0e06586b7266a11ca0b8c41f062e0e8c0b84223949e088a13cc7c3154d087e10683b1043d09961f382ed235509061fb882f06b20f349ab423b87620d0a111c1ff03fa088c3e08b3d01ee2aaa111c1fd047603dc59e81fd044608ea119d0790465088e07b85810b122ccc5978fef10f6088c582423381e217ec43d816902de08ca11dc1ff155607f40ff81db942e184c52d8a9915422fd443d8a7112ee053c0ed40f7a366319c06080b701ed08ce36280c525e2146c92e4223829e078e3a581db944e25ec5d741d581961adc49e847283a344840b586c120c501860e28797084e08cc401890300c24aea0dcc5eb02be1d2c1b34183862a102496284f882d70fd46384137811e06d438b409194b22204393406990124164343882910c61d6201fcc4f007e202c01f830917c200fc1878069026e05ac0c18327087a111489092e906060c2417483eb18422e9466c822304d608542f586c925aa30340a98c771216243c06b88ab108e15a41dd80a90eca02420c1c03f061e33520b5c241007d05360028a5908d104de01f830f0e7900fe01f8ca2823334fc29386b881ab13142eb920124fa47b2067c16b063902464ce8104807f313c1cb83e501aa01a4174803f0122034c59b8a4f026e07e45524091807e478c01f806905020f9406a82e91842491c4348841233e21ac5f0803f0122335459b81bf149e336410b89431c0a035c0c1403f80d22e9408c82e901aa0f945d28405086e21a48cf809119aa01a45f081b30192176c01f8c21042a033c3ed8cd915ba1b1c26280f323da141c27b803d000a1bc485540cf80d2024406a8ba5080a0ba41f2843710d2467c0d9814d007f176c06481c319aa303466c8dc1098a08442fc91ed0ee2170493e92f101da039c2cd803f019e201a0dbcff50fb106ce3698ba4829b188461040d5989e02442fb87bb05d203540a692bb0466200c706814f0d8e1d245f08c770602225c6108dab10a6211c31b8902829b03540348be102322e920a1c5db019d04660f780d3166d035604885f70f7609e4056d1e1062102466278ca3061a2f84186818f015a024403482e901aa04dc552828103f22cda06ac30d031e02b4048830700d20ba45fa8cd9184209ac2018215072e31dc06a83150782212419981bf023e166c59b40d599b230846d58c77062a0d7a056cca3061a063c048830700d20ba41cb80ad0dc221ac4558be118422e9410a826b0506176c36940ad872e0c345f0821502321c64056858101a902b6034830d0122)) (q (ReplayFast.packedGroup 6 0x1fc4352810f05f2116216fc04b029a06dc08785dd17420f9c16f4241809606dc2ee80bf021e05345b2804b036e0f9c12083d087cf0fd4132c3b31815090605f840f18a6090462a404b817e06dc0a6810f03c6012c1f382d704c90f9e0f88b3b08ce0ecc0f885c709be2cf2025c04b0bc22e7a025cac30b8e133c27e804b17310b7e2678bab09fa2ea434c8b5483c7078c5b2404b809628820a6c1b7073e06dc0a6912107ce32fc0db912125b632f40db85dd036e448408783fd060a0c0c66285e51986304c16f92e687fb06dc8908c6b099a33121f3c1b7029a448426e414d836e0e7c0db83b3029a0ff4132841507ce07c41d98d4d167a2cec26fc591082610542f28b1b0a2a0b7c3018ae911660c0c6058823233e0f141e388fb1172035c3638a8a84cb06dc1d9846708361f3479f83031c3207c4132446783e2114e5998b05167a133459741758ec24a342ec837f02ea41321fec14d017e078e0f88af6829b06dc1d981e3082a05341f3c7610f9a4a3479f85d9101e05d41e2904d06fd0536087814d0b222e320a6c10f08a62e845618d4d017e2e545cc8ba90a2a180c45a881d0b9a02a41af814c83c706dc1d9810f017e16445b28b8d07ce1f3479f830316e60d7c0f18b5487cf35345d48ba10a2a0ff2198c467037906de2c083e7193a06dc2c48c94836f043c1f38b81036e4b9c29185e5017e30f42e3850f244a118445a85470a7614e4198832f000a08a447541b787ce06dc64643e783ee043c5a4858107cd1086447854709bd0f9e2c481f7021e2e7c27c8503036e043c4648421021e02fc35387c90bc2180c5b288bd0fea24ec1f382f70a09108627c81b70a06178408788c9017e13f41f3860316ca2ea445b88bd05f61a943f887f50e161b1c282842116e5141620092348a0706dc26e44f98b1207dc0db810f174202fc27c810f172a2e6444392e689f322f43fa83e717562d9420382f726c50d7e10a8b64836f0d7c046c6af078e166c09492c701921e8c7fa81b7011a131a275c4eb16a9136e8ba915909b63d9207cd18d01f11086210876111b913760878b9489a3043c5a444c983ee1012261c3970c290ca63528547111e1374230859d0b420ca429c44598e1e1a249734453821e02fc5b2437783ee2b0a1afc35f021e288c202435f821e07dc26142ed85da2d5c0f88aec85db07dc0fe8ab085b30c541c5928484cb2c1444d8ae883c70e3411682d8821f16240b68a4f021e078c0fe8265101641e4648426583c607f40878265101606fc05f8c3723c62fd45fe8c5b06be1ffa132c80b192d078e0878b3120f22ca40f1880b1619078e05f8af3159e0fac8f18bf515c22bfc176838b10e1043e1199325021e07f440581e304ca1e540b791e3105e41e45fa83ff190e2f0c5ff893518b909960f19079193d078e0df85e10a4632a43ca816f024e2fd443d814f03c631645dd8a211036207c40e85a3114222d42688602821f202c5fa91e3046605bc087882f20f221ec1ff8b0f15a22c04571814f07160c543e88869109a1d141ae410f82de03c4417887b07fe053c1bb810f10720abc05481e315922b6c57c821504c9043e8cf88a511721d1c363810e86ef17845938ad9160e2c5c575838b0fa221bc44888870b222c721afcbc11286316a0a9c315071a4a1205fc0bf0b9217142e3815308a60a740a983770bfe23fc192835e88a719d45068a5b15210dde192837702a7162426480bf88a6054c33a80bf145a114c1928377a3c60fa20a9c32508a60fa40a985ff23c60dda229c32502de11641fc845309f20ec491d83cd1be513e605f845914b61eac3608591101a120c5a48b950a1e2ea427c8b9888a7116413987ab017e16442c0880d1742114c301850f172913f65d485131729116605f8153080b130c5c043fd88a6180a0a9c32502a60d7e1af83e8878319d45164153864a05bc19a80bf064a30241cf8589078213ac97340bf83ea07dc0a98a7f07fa319c8d985a5026a296c0a9829d07f202fc0fb8c95191a09cc06080b718c20ec42c08c9d08ea13f465387c9080a48bc97687530112116227ec5230bca144c30188b3104622946c3855501ae11dc23243fd956a054e19a80bf83ee07d405f8a7f02a6296c05f81f7192a054c05f83fd0b0209cc0fb8c61099a32721fec1f71951054e55a80bf864a0fc41d78153017e296c2f281dd064a0ff43d58c0904e616441e08217101a120c27e82df18f6133466444fd99961b045f28cdb198a145427cc6a5057f11848ad40bf87e20c941d780bf02a7302c1f440bf873e07c42c48b2f064a30241e0821703e213e405f82e9167a4d7c13581531675088e5d684f282a70c941e0840f042e179461f86c9121a243c0a987ef108e077c15f8223175d13e60f88b0503e2133459e431d838e14a418e44cd82be078a23dc7cd08f513266cd8d4c88eb32740af8c6088a722cc8cf8b731756289c5cf44058f921b5a139c3a30809095e12b86e31e19095e12b926f20f5095e12b8453215503961dc84748177133464a40a784e6039426480bb014d13de64187c1197113b659e87c1162913363e08cca890b2514555435f875e1fe2052c42301490cce1af833288b7192c4f8445989da21642dd40ab81de108c0e2830104da0fdc22c80cb1a2202aa1f4c21707a205bc242860f08b607c41f48a17090a0fa419a8873099a) (q (ReplayFast.packedGroup 6 0x32a460180af0756052c0ad8611204a173c07680fb0661052e10a80050452218c4148a591102136c868824f1e2102be0e0854d18c211d43a589430aad015e07c862300ae293c10e8a2d03ee015c5278623043a29fa02bc591149e015c2a687bb0daa1edc0a581170eaa0f0c24780ed11e246cc638860103ee00141af8b4880af293c3118b810c461eec6c787b7022e0f0c0eb85910f761d5447986010a9a203402b8385091e0044076846f015e1a440ef8ec92066128c81241df83be057c32b8f8c841b1eec8f0820c843b037c1f64217860e0b8407986d90a0e1a3c472420d8f7621742a6891905c203cc18386d912d208c41db850682cb05940b740ab807602ac05f4165949e00ec140880b0506006c21581fd17ea21ec0a7816483a307d413a41659412286416c8a06829b29fc0fb8a2c807700ec10e814d130609920a6c01b04de0a14531826f00362a4c10e801b041a00ec0a68165050a106c13787cd25ee05ac3608aa714821d6c456416583e2085a0a6c03b1ea6087201dc01b056a09bc550821d04de006c0e8826507ea0594181885d05be4cfc3bc83af05fe1b040a68a6514aa198401d414d87120834137801b029a2a5446b8a6a829b08740b58389041a09bc00d82871552290c3ad814c850f1b0413782c911ae1d6c4b68a3482cb006c1378a9303a209bc00d816515560834137801b08262944520829b154d059613281d1043a0834137801b125642441558aab04de05942f282c7102e3812132c20d03e209920e8c20d03e20874137801b061e1f542278da907120ea416582ed02d618e41438a6507a22954519822d0e960742143c389050d0b2e50c8a0511ae281a164c26f06ce235c53742c794de133454b42ab94a6291c2668a4c850f0a1c46b8a4711da28d2143ca5311da290a141c01b14fd099600d8216843b006c137846b0419085e1378a16841b006c1378a2d1016085c527801b04de0a1c13782b510f62fd40a7820c842f006c1e0420f946e07f4500420d94e22aac53f82d91541026e2eb830907e60ecc22383cd04120f3c06582a509b2131400a82ca8037164400d81f10096026c18483f30cb20e7c1328f85101a1624275420b887a322c2878c808137006c0f883e90135039e2fc80cb0bae34fc17589d10d62039c10592f10dba0d9408c83d70779026e04d8b8084130fdc21d409b83fa006e025801b061a026c0b4c02d24c504fe35b8d3f050500c6186820d12064aec07480e30d6a05a410780310439026e2c8801b073e026c58a41298b120d2a04dc01b073e012c186872f027e04a404d8b1b15d2143c02582f1222e07dc1048ab1072e1e3c87a42098b120d2c9568aba827f0c3413686d901e6464420e8c0e82531624239401b809604fc18483f302522cec09f804b07e60c2400d8129805a031c0e98739020604a40134153861247741e78924804f02e42ef401b809604fc0f28b050036012c09f83f306123e1432c820915862cf4013890d10a2054a104c20915d1006e57b804b027e0794582804b027e0c241d983f3088e0f3421d82090036085c32c82ab0a26171c1e8816f03ca114c56286c9058d0aae025813f03ca2c1409f820907a20b2409f804b07e60c241d98659088e0f341558b2715e2085c21d84cd163d0aae025813f06120fcc1d98447079e0f3432c81e501960aac152810d115e006c21d84528593012c0b783f306122ac455c91c5066a032c1e682610876138455b420980961d7409f4153862a103c1c6822d25f2201209fc15307d20ddc10482c9194e1794025802d0ed2031c09f893707f6074c09485a90b4a323402580b9004a03b4081851b05d220342898c95244a118434488b7111a1fc425390af0e190b261f48b8104130ddc1f4815303ee2ea40258769018e216c164813f07f6074c094811f126e170c0fb83fd172a012c5aa840301720094076851b101a082428981f710d621bc2a38891173211842cb860287fb07dc5b24377962a0ddc1f4c04b06b2023c07880c30209054e02584cf01a6054a10fc139043d045e3e4811687cf179c323437b861216e218ec27915490c2e1f28504860b075498142ed8faa0c2a175c5d7063909ce42d827285bf0fd4605401b8a9a006a168c0ed085905c61bd817083cb0fcc0f2416582ca013a142c32507d1085e192821682cf064c0b3426f832619d206fc4cf01bd02e605c826e836f064c28c41538bfe06dc0fe82850a42054c5278c8e82a705bc5fa80f125b241e462c814f02a6321a142c1f103fa08cc5c041b7809617fc0db828505be14845858b2305a22b7c1758027149e2c9a175c04b05a22b7c17a83e512261fd42828bf515f90b7e58a81f704662b0a142c16f05d906de192816f09922c5206ac5f9098a175c18e80e701a9012e2c4804b17b20a141cf81b6850b012c5f1804b050a179416f81b707660fd4605912105d62f5428985c50c061fa45da42eb80960b7c0db85dd17c90b7e025935f0509043e0878c0a850b012c268410f878e043a120cdc710ed012e2c0804a83a30bac4cd410f81e62a2a025c1b7073e06dc02585dd021d053610a82f903a1043e08781b700960f9c16f85e5038209041f5814d0b8e336c6688cc9184a1e54266852318f60c141748215050a221c2c88cb6850b09ac45988b50b4622ac14284d30ad1043e16f85e5029a171c2898603116e) (ReplayFast.packedGroup 6 0x17dc6278b370cde006c6678cd90bce0f9437282330e5e478c66092bf17c220ec61040318036163c08e8b3719aa19bc3e4803100c1047600d858f0b1204746278ccf166e336466a8cc1198e049c337801b189e00fc0ea8be103b605bc18282f7042a0eac7d08c77036a1d2c277411d803616242c7803f189e2cdc66381ef174a3fbc3978c77023a2f820b7c01b189e00fc0ea830509862f820b5c2f710e1059e065857282cb006c5d2414d803633620a5c01b17c103e600d8bc5042a30e206fc01b048503667bc820481ab006c65940b580363c6a055c01b189d012e00d8215177d00ee00d8ca280730c9c00dc039003607f40fb81ff016a00ec025840701be27fc0558869233e05cc45c40ab803607f406f81ff016a07dc4ff80d51422036450180ab140a485407c8a07007200ec21587d10616083c17a81d51429037e01c803b050200e401d86af0796166c06a80b5003607fc0fb80de809702d400d81ff0095035601c801b03fe10ac0b280d48037006c05a814b1016006c0fd80b514fd052e0e5817481430e3446b401b8072028458a801b12b9050e07985f305a2131430b81088143028401c801b00760a0449940ab8072006c055828481f30e644b040b58072006a025caab149e02d40ff804b01a9037e0a18a2881ab00e400d814c817f050c2cd40b5949e00e400d89330097452c40580a102ea3db440587cd0095028601c80b4809700e402580bf08361e5c2fc8bbd23aa473436d80d503860fd405083e117a21d3401d40d58072012c0ba40a187ea028413b935d2586074a05ad12100750176037818880af064411040398072017402b80b501aa448447181b703f628ec43940d588d2015a05ac03900ae0e7c15a9121061e18046d481d501aa0c140fd800514c60854520405780ba015c2cf805700ba00e41cf8aa102ce4484340405d816a00e402e912105ba015c34240b580ba00e420d82dd0f760e7c79f83b31e6e112c1e283e302de1eec01c83030836386402b830905d2448440580b480bb00e416e805700ba32fc06f8aa080bb00e420d82dd00ae1eec2ff839f0bba3cfc1d98f3705d20c24181844b078a0f8c0b78e1900ba02d659981f116ca2d440df8b9c80bb0b741604039816a01743dd85ff0bee015c0a582e5078600e413886af03e203e205ac05d00ae052c2c080b482970cf464e405d82d6052c02e848503f613b20a5c05d02d6121444f814b02d60a0415a411d87d6085408e416b8b02052e02b805d193a1f04669405da35a017402b81f7231a2e7a02ec057231a327202bc7bb00ae052c0c1816b00b9060e20b83031632113c1e383a912f105ae6788057830605ac02b817583a2256a02ec05d00ae06da0b5c14b02d6017402b880b036d05ae3dd814b02d649d440783c502df0e9c20d817482d71eec0a5841b1e6e015c0b5816f03c505ae0a587bb083638640b580570306077c57481f116a9077e3dd841b0766112c1f18f3f06120ba479b8057037f077c0df81f116e62d24116838d062a10241af826b1bbe21dc3748b8a83bf2b0c5828ad7045a0e345ef41b791c607c444241839016052a0b5c14b00ba05ac0f8880b175105ae02e80571675054e1e282bc8297017402b80f90bfe17dc0f88a4f04e103e658a87c31675017602e839f01f209fc142411d862a0e342f740f980ba0e7c02b80d503e207ec4a740d58c020e7c50b81b7060a00140ea80d481772564057892680bb017402b84ed017607ec24240bb80ba015c27681fd00ba015c27680bb03e2259a05dc233047230f42c4805d191a015c276854d0176047439582171952300c3ca841104d6118c7f78c60815f04840928b0c80bb02bc07c81dd00ae017207cc0f900ae02bc3dd81b70ff628b206acad7042a2bda057c0af03ee015c51180ae818301e408140af8f76015c0578057080902be0b78031064a018202bc5ff00ae030406491210bee02bc07380d4815f02bc02b80c1224209e42ff85f7041a0a142a687bb029607d4138414ba57638342cd894724f5030605780570182059c43940c180ae02bc05a83f5041a0a143dd841b051e4bdc0b586c1016a0a440608b9503ea2a4a060c54d0f76037c5538a2d14821d6c5c28215031629c40af8ff2816b19b406f8278815f015c10687bb015e24644aa912107ea1fcc407815307663cfc05a83cd07fe1064360923f05d222140b581c101821ef462a8c7d17ca0fac10a831504d61a9412040c18382336c63d8c5317c61e543a5815f071a060a057c08d0bba015c0578a5b01ee216c2c883b1265209c40fb86c10cda32545e3820b1906258c15f40af8b12164402b8a4f04e207dc02b8a4f04e219b42e3820d0a9a30f464a85231b1e17e46418461015e2f1c06383fb03a6047c29d889d109a300c23a8c61081e22fa057c66d192a07042e3854d0f76300c653847518c209ac20782ef0652210c4538baf0e921ec4363884480af015c05780c122421214140889e8183015c0b380af0f76121418783f525520bb4106828502d6113c3c88dfb0c02121a057c057015e0e7c0fb816d12cd02be0468591073e015c646854d09ee143c0578c672366296c07b827307624ca405b80c10176259c2308ca918c211d43a5902522ba1aa43b98766815f1624057802d061a498a057c39f00ae323427b80bb08c2148c61e816d12ce143c10685e10e56))))) (q (q (q (ReplayFast.packedGroup 6 0x4a47e481971e1104a60cf81991d79049e5f28cdb0d4a331208ec6ed1729046656a89531645039e0ab815916e10366021804126e5020621281a703463af2029c061076900f63609112805b00b4029872f02d20152016c591007e216c1868053005a17dc5278054805b00fc1868053005a1f6c527885b00a900b601f8301061a00b404d803d0252039c1ac80d901020a5407e85bb1a8a19e46fd85070d2a475494040d982320364406913309463c32040c03d061a32bc016803f0252039c1ac809b101a04742dd808104360acc224411d87ee1ff415687851a9d0206016803f007a04a4073835910b6014c1fb8301061a160404d80b90b76086c34a87550cee1e1408e81ad0102113208ecff1068e0c4c08e829103de0e44132411d83aa082c121822103a208b40dc411981b2451a073c0c326a90366406850d04ae35140bb402d805a014c047835900a9014e2c0880b02ca0794120803d07e60c2404d8447079e1644153839f08360f342278c0b03ca202c05c811901ce014c0df874b03b5014e05c803d0136202c0f2830907e6302c2278447079a106c1cf8591079e0a9c08c80e70f7603646a28cf5046a19e406a822d00a6152c179835102390366184809b089e03643c5875881b30c242c8839f07e6026c22383cf079a113c01e80b909aa03643c08caf24361bf206cc0b909aa023c044809b06120fcc605844f088e0f3420d839f0b220f3c058812701b2089c07d861b2502237a093c12b11cd047610e81b90395039e07381748233401c1dc87750eb202c4044808f044e113446840e7901a039c6a28cf5046a19e42a5805304ba097c79840e7845a4334860838d04ba097c1798eef21ce314c04482530f020d1a068c3b10239026e2c0809b07620ecc0b4811c819b18ac37986f70e0e461204dc3b1007d00f605c80e7024e022404784d501360c8401e80cd26563fe201ec4c50172049c26a809b0a5e1e64065803d07b6039c09f80d1023217040448321026e18b4313808d091e49cc08e83f31236111a08cc4d50a5e0224190861f011e16948f692ff025a058204dc0e7007a032c04d86b91b3a046204dc127011e039c06880cb011a186c09c91ed25fe15d404d811c835f0f147264137835e04da09cc0b9098a049c04785a70272032c01e80d10c36089c046811d07e60a941d983de827312242b6867b1ca9049e01e81268233032c1ed81190d72032c15f84f281cf00f421440d1807a032c08680b9019600f42628095011e135413080e71fda0342073c0b9019600f408480ed011e1d4c10440d189e2169c0d89306807b032c05c803f007a04e409584d5102900f601f83b1007e00f411980e707ee0c2418080cb01720a34068810503d21b14044808f0b6617e416140d1807e00f411980e707ee03b407f81bd01a20a5c6f78f3a81a300fc14683f7019634fc27980d10b2223ba073c3f701960c5c1d18343052e086443f846501fe4c3c0134055807605940f7826e807b00f414b82bc807b0b0401f83f7019602e40738105007a03b402a844d0ea608ea073c0950112023c07f84d504a61d4c101930706da0d0a01ec30d007a08cc065830106120b046a2803f07ee02e408280ed09fe113416380e70cfe0ec42c88f3b051a005447742c78bee1f6c22b42c1807e032c05c8501020a025404484d50632497215ec2bd019602e469f84f31b3a1b14082810909aa12c418c803e857b0af4130c0cb09e634fc13082bf86d6111215ec0ed017200fc2268d3f01960af42c88892857b0ec466e42b58b22162406a846104610aae044920e853712f402392fe8037006c4d4403f803600fa148c01b1261013e00d804e813f006c04f428f80360b32143c01b14550a1600d92588507006c95f427f803637aa13cc01b1b5509de00d8bb284eb006c5a9427180363302137c01b166d09b600d87c684cb006c581424f803630ba121c01b18bd090600d8c768473006c63c42318036331a114c01b17b5088600d8c98843b006c666420f8036333a106c01b16dd082e00d8b7c840b006c53d41ff8036297a0fec01b189907ee00d8c3883ef006c53641f580362a920f8c01b177d078e00d8bc483c3006c57a41df8036145a0edc01b1835075600d8c0083a3006c65241cb8036335a0dfc01b184506de00d8cb0836b2c4c0f98ac08367004c0c8c1f3026707e456140f584da4af48df40138036328c00985791939004e00d8ca300262e042f8854d0266163c2c18a7f192a148c0988bf5149e18246308ca90f760f9a009c01b1946163c53f80f50036328c0998c830b06004a099c01b0b16328a07ac1ed1629004e00d8c9519463e1c5e38013092204cc646846f08c203d44618ca68267124400984c681eb1b9428886a50d82456a009c01b01ea2e040c88c9d0bd2004400a8013194617541ad832b0b7e42644158c3d192a010c09983c50786041453f854501ae055c8448ca906c2078463088250fde46dc3a483810f1e45920c8c01b0af2328a07ac01b1946162c64191e31806163c2c1857914fe325464e852303221eec3e587d30f1e03d46548ca7191a1aac2888e050b961184485912d0a8e068c29d41918036459465140298f321e6c01441638786058a0c1c073091d05d600d8c2082e7006c66a416f8b123922093c0cb0219047601d80618036163c0d98a4f003600c4372858f007e) (ReplayFast.packedGroup 6 0x246120820f0326024452d82310f5e0c8c36389ad0ff60532048c20f048200ec1c9819301560ed418a80a501d2240c0a68361256608c436390910122130c0a540a58482076c0ba82d303d603bc05285a510f206320edc2b105e247e454e40f180ca03c40b2417783c201940b281db0f76090401d819301e2083c0ac89230e9605dc055823114b606e20f0c06510160592032c17303c20194124422f904a214413c835c80cb0704120840b02aa0cfc0558315071e07b413780650af6188c0ba83cf029a09e41ae884f12860dec0a541e183c2088e0f9801283c31f540b9417d8f761d243b787a5068a474c48582130fca22ac111411b83363af2014c029045d0036006830302360dc419b411b8c620f1c20b83032105043e0f681f481d7052c0b986c1050625b206fd1190dd6446a067c0f306060422006c3a90606003408740a78f761e4a006c303089e0c0c00680eb083a196c1338c0b078a0f241e583f306fe0e0416d825d014e046c067899710be042c084804102fa002c06f8629042a07840f681fe819f0df406784d50205046e08480c50236097e2e984c5056d09763eb830318160fcc29a87d50506099c20e83c506fe0b6c4cb878b04b3097412c906304be428a12cc25904a2446212ed0f92286095483a40eb883a03aa006c2d50019095e0b9824904a7028c0b2424983e600ea05dc1f302c902be05d80af15d9049687a81a31f7904866298121024907960f288fd04771bac3789188843b44b489a84971e09086e1c98399049d0606203814c81e3086c2c0880b007e06e4078887b0302042210dc80b0c2616040dc417b8f2a05320b3c39703fd028e8f181db01e2202c0df8175043600ec372879d0f7e1b243ed912517de087411d9079101600ec372821b037e1efc3ce87db02ea1b24892928117de03c410e823b037203c4051828102f608c423682710c4a059a11dc2410f3a083c6e9874b2251087610d880b241a11fc0dc421b804e1b9446c4209804e471a0edca4f029906de93f81b722921bec8a241b7a4fe06dc3789142836f1bac93f41b38fb617e41494167829e06da097c21b157207e45bc40ff92ea299c52b4027804e17b4097821d03b60c3418085790b16059c11d82030366082407f892d044218243c78777070608662a292a4841320340f4c1e90cbe0a7c15041b3804e076c7c3821d061206cc3c7820883670864246812f0ec60c046a2830d004e08ec10181b303b6162c2bc821d0706151411380970d990866013858b0af23e1c10e81db0612123c0768073020a032c10c423b82ce04bc013864f0b1615e40d98f87043a076c18683010c364a0411d878f252a138c478423b8b1615e411d8d45091e122c1c180ed0eee1b2a11dc583028e162c2f6804924e6141c027860901fe1e2c40680850a86068c1a94167825e009c327858b0b0615e42f6821d03b60c34180823b0c364a0432981670aa211bc93980110a8a1824907878f236908ee2c585830af211b497f88cb002215143c787770706351482680488407162c2f6878b0d2a078c46a41b3825e0c5c1fb80271f0e076c1808583074a08ec0d980c3052a0a8c1a2924124621e0c1c18203252908ee10e802703b60c247c387770413232c10c41b3843a009c2c5880d025e0e942c1857903b63e1c18081b31a8a0e0c2a292a5246211e4367846f009e02142a181a303a73ad475c849f1d7506ce10e80270b16203409783a50b0615e41fb8f8703b606cc1c18545254a48c4367846f1fe20d4c02787850346152a0d9c21d004e076c1848f870d8641340248218804f08740ed8309007e009c47f412f843a076c18481b311fe06cc01f80279cfe0fdc06381d3025e009c104422181fe11942ca88f08417203428881b5836a07e40f68b7e8367082c18481db1f0e013c10e81b284170c046fd80cb041617b446591ef0ae61eec3c78653052e1f843c586cd09761ccc925420b81a60874105421b83e6086a10ec82f078621ec05c81db0612087401f81b9126e031c35484ca843b076c1808bf510f62a2407885fb0af2162c4a38131254a1824082878b0f1e0a5436642098412041210dc1ed161508660d9804e8417076c18488fe84130fdc05c893703a60924039846484073514826927283d3197c0f484a109263c720f4cf13093645420f2d18f23161bec8c141e38b5220420edc58f005907561ba8a8883a3113c18486c105062bea0e7c1f3039e07b40b991651675049662981251659073e0b987d7194d072e17e82f903c506fe01d82f502e906f61f8827c837300ec13781f903e906b63c09342829f293c65c80d5035a1b245fa887b029e06e40de8a690af2160c5438a8524561d2c2f3840c837b06fc0de8cb90f7e03540d68bf508060bd48de81cb086e21a46348861179d072e0de8bf5072631a20dfc0d51f0e2c6c0fc81bd9016320a0dcc58f01a906b6405858f142606b40dc8a4f0b0630645268bfd182a06f45fa8bf0837b1efc2038393144e244c3fa81f908862b847c38bb0837306b4509856f182d06b60d68579142630720d6ca4f0026163c5098a510a46284c61387bf07ce284c5fa8bf6834b1f5c8b241778bce10348424169860605d20b0c3ef039e0a2209fc3af007104e626285ed12120dcc28441378c363402096c5d3212d04ae819913b03323f6a094c1291f3640740d28ecc8253)) (q (ReplayFast.packedGroup 6 0xfc40b483a1081e05dc13782730cce0b5c0a686c9181a11544878687108e2cd411585410056096c468806f022505de4c6847b02f9043e187801281df094c00f409f81de027c009809f02e209c41208177072205c401386c10506043c299803f0762164499480f72261027e0bf802702d20c3c0b980a302ca027c0a581d984821c740a6417d9072467c606814c82e305fc01f802705d2052c0ec817102ca07ac0b4830f02e605f4120871d066a05320bec14b075a0fc40b881650f5609bc1f78415101e0cd418b8173029609ac0a6817d01e107ae01f81d902e21eac02a4171814605c400f41d9807e07d40ec829d03710766187912102e609bc051816183da0592087c03f02c205cc051823114b61624137810f02c9058618780ef02c22fd447f85890461058601f8a5b0461048e091816082ff057c1878053007e007c0f5813d82e206e420f817f03b216940f391a302f203f409e41eb82ca00fc0af8053003e0c3c00981eb047709cc0f981f483d7057c1878054829f03dc0f5814f111508ce1e788f902c508be04c80cc843f443486c823d211908768699107047a420210dc2150155084e248868a840b124424041f78922498206ac4a901a907ae25580d483d31a2406a41e1894603520efc4a101a9076e24f80d483af127406a41d5893603520e9c49901a9074624b80d4837f125406a41b3892603520d5c4a501a9000624c8000815f02bc4ac418d8dea08ea0c4c3f90995061e326829a82db06540d19018826b175484c8043117501a62bc806881f3086c09a4069a30e17d416e806901f200b40bb40f98dca262400f40698b020b74034876b02ed01a60b682dd076a0a1401f918d02e6006c0348213006203e40ba8a9d045a3f9411a8cf51b8a43ec09b86e7095d05b68c6816c82f70bdc178827682db05b41d8857905ba05de12b81f482db461c0b687c905ba05ac0bb817b0a560d940b685810af21f2416e818703663f94058418782e619540d9801b04fe43d487c86fb21ed05ee0bb85810af205b43e4817305ba24bc0b5801b04fe47220bbc78b02db14ac3af856305ca0f341e183650c9634ca0b5c0270621057e02981728227044c0c387652505053e2e58420827f18ec02740eb823a2ea206fc93f06d1033606686f301be1bcc37886fb223d02f608b85010e59007600a801d012d02b60a780d4814b048417e80ae8137144406a405b81aa02f446d835280af004400a891d0311014e372805b00a6160409f40538dca1eec02d85f723aa02b4052805700b61b940b580a304820ed40bd8053041e0bf40b2815f013602ac440814b01d608542cd81ab1fcd02b602d86e5015a05aa02bc16b00ae1b9402d80ad876204fa052c05b0dca1eec2fb80270159015e02b817702d6016c05283b480af05dc0b5805b076a1b9401f824102da028c2a6817b00a605940af80570df2403401681ab0b360a0a02bc17704821b94051816d02f605940af80ab02d6016c1da854d00a600fc016814b042a015c2cd81ab12023f9a02bc0ab0d8203ac02b900e82f7016c009416d8dca1eec02d85f723c2016c0df416b82d600b437287bb00b617dc009814b05f605b40bb85f9048205d4009831106f105de37287bb00b647542fb416d8dca1eec02d91e10bed05ae372805b027f095c18e409f866a00fa02dc6e50f7604fc3dd844f0f7600fc1d783f102d2112c3dd86e50072106c1d7841505e60ac4051824104f205340b286c9077e083c019805b004e027c0b3c58103e9027e15886e504820bcc0a682790146059436483bf041e00cc0aa839503da432c0e8826f254e084202dc7bb1e7e42dc1ca81f48003077c04f88950002016a057c193015d053e10e91f51e02126c8954085810a0352045c08b02ce081209ac1f7071607fa08bc4c103d2035207bc46101a903c62f581c10d92303422882ef121e211c1dd40ef8dca007a074c53d0b6d02fe35783cb017d035606a880b10190356641880d01aa053c65b40e39196013a06ac0d5101a036c07180e58b1e013a071c0d5101a1f4c0fc82bb163502f60e980bd1fa212947e940bd894612847ed4091872a30a2045c39d073607ea032cb7b03da2c3a030c0a311fd012e6ec801e8063012c127401f82e601843e4814d0f76024401d806503ea022c00f803120f2015200fc0ab07ca09041c880e302ca02f400f814b02d6083a071c24101560e4446b80a4811700ec1208391029a0ec44b480e301ee022c0b240e381ca0152045c85b011648fc107831325c50186048806503ea05cc03089690076038c3d58271048209e41c887ab026a0ec42c882b525da120c86240e380aa039448180e3043e1742072c589029a0714120803b105e1604119887b079a0f0c1e783d3041e09c415781d50e9609e41c883b1056a4314866925301c90186032806103ea02962c0820e80c309040558315012200ec05a803f080201940fa81730a9a01840b6816502be0294074822f0a9a361c06b868f022e23cc1c2810a81d3153410b40a582be17a40e0831507ca10040a6817b0e96264c94f86c7109e21543f38827115209a46c391b701ae0ae4118817503ae0f0c171409180ca07d41cf817280cb07840328165032605cc0bb80f10372083c120803b07260244183803f04f20fe452d8231014a05342fe8427120626ac74380e30995029621c91cf06c5) (q (ReplayFast.packedGroup 6 0x32401381048057160c013802b01920412015c58b0056175449b80270d5600f465f809b01ee441417d8bdc807b1b945eb8cbb05f61a9404d803c8057230c66840278102004c015802702d62e7c0f9809c80cb01940f981f9157903e675d81d31d6d039607c80e503be076c78340f9a25a3c140f0913a81cb3c040d5912e805715e401540b3a066077c813402782e202740b581910056230c01340938f22024a013c09d004e020411140278102039405980f9002605ac5b28027175203f42f3809d00560ba4203818f0f7e0e6421b886922ca467c3c7878b1c0a1e9c5aa86c701e6297436081b681fb00ac0b5908b175503e60b58ac28167039404e816b004e00ac5d48ac3053a426c0758b950202162c05940e5813a07e40b8409d8056163c07c802b01ca232c07281990056174c013809d23de27442b985790b16043c48381370022123c024409d81ca0664262802b0f3a009c07e810114ba068409c82cf013a1afa0d0c02b0bda039407e86c50202174c84b84ad0af2160c3c7878b11ca0dac3664199898a00ac2f688cb0e421c6c2b980fd0a110636813902f03a23b2a0c3c1870366075478c41879e46077c8ab417fa2ea077c796417d83b6078479340e581ca00aa0bbd13d1e12077c898416b805617c42ad808123c605aa059c4cf013607a40428f271e4a02cc5fd411982322b5c3528b2482e30204009411b823606840ca8ecc8237046c7cd416f973207b40f98b0c82d3056c341810c82bb2fd402a40a39bb205cc051805482a31b041419122829f0ac40b48634827f44ec89681bf226904f6187852c825305940aa8240824f07d413781ed01dd016631680591b2d048e884910f03a23bfa08ecf2b03a245b2089c13f03e904162e98583012d037e49f80df149103e655580a983ea1f2c0714097a3da2744925810c812301ec47b408787864bca041c2f9042a000203fc0f904860e3c0fd406b86361d0422d405f81fe299c04840379e2e06cc790400fa2ba45ac0e88f288017010402281ae80071cec03f4001806e162c01b800120ba12d476b800320c23a94131905902160014007834102e61e3c396400180be416c002800308ee045c041800b000203ec7a540018006418426b806b001e0d04000406b800641840a888752486199401b904500d607da041c57d006d017e01b800320c212ec76b805f04c6416202fc083006e12ec76b84ad20ba017c00190610cca00143bf85870afa1e243c79069010e419c835863d0e06084c4629243040a154c7f387511d49021e0028f75051e041c37d8d0520c5020e2c880378006418401b808320b600140e981ab20ba13d476b4083806e160401b800320c2078476b81bf20ba06ec82c88e5169d01fe472838280db16042a840378006418401b8ed70356001201bc00320c200140ed81d320b6057482e400380fe41740018ed7097e00dc00281b320b6061c02385850ade002c0368096806f1e440018ed7097e01fc82e80050366416c955906718863e840c3803720b20d24197858903fd00de0018ed7097e01fc82e879120b200140d9905b18864b4c7d081991fcd000e002807f20ba075425c905b006e017c041810b000602a404387df0fed02a6335867120ca003c822407f896602a476b807f0af21e44472905904964112054c07f0af2045203fc4791fce19dc3c587910ef61e14835905920d2419c0af805306ae1cc40549065003e0e0c03f8cf88153014c0af86690f3e23cc3a7823911ea0e0c48a807f1a8a09b498b87a9073a263a001ced7021604340d0819b1f42000c7f3408185d2009c187808100561f5c2c18be3015209ac8b2880b1196163c02792950b86073c6618b97158203ac4748122810300ac2c587d7061e009c405811311964a542bc86c1023a0204365927309ce07940938e9c810300ac013830f0b161f5c21f916511964a542bc822101020c0c940820308da045c33e8501091e4d4c08240818b1e013c3eb87b5066a1dfc0a38080822700ac3eb88cb0225049e37a87030dfe4612089c0a90252049c364830f004e044c405802b0b161f5c21f9165252a15e42c78221009e04f41f88667075e4ca4225818b079a18bc0a7811724ba26520a7c78508b504f6027814701020ea40f68b0481031b040408661010a0e6c78286ff1e1904a618780270d82202c015858b0fae1ed403486630b060cd494a82210b1e013c1a681470efe0f7409486ff0665049e18780270d82049c09e802b0b161f5c18192950af2163c110804f03d202147968f352502080a09ec02b0b161f5c36392950d9649cc2bc84e7031a2e6c0f24113805615e401580270fae202c089814f069e162c054822d027a026c4658b94829f232c08e413d8056162c0f4814f060604f20a7c02b0b160c3c1818027026e044411a90da827b45d44bf90dc82270d3c405802b0b161f5c054830311964a541108dfb0b1e062c0278155045a021476040a9861e0c0c61281130056162c181912107ea20ac54180a9023e163c02785831826305c0f480850136053a089c30315d2202c181802b0b1e2d540f68a50821f160c2c58fec813b1f9404e88d323b1027e8fc816f25d900fe0f78a1a805700ac215809f007e04f4015809f007e01be0b2842b04760152015c0270296009c0b8810f05061b040b980a3007e027c18b817f05d209c40b280130606) (ReplayFast.packedGroup 6 0x1aec34e8619079a2414014819301de113c0418103030a239a041c029032603bc94d818b1cb24a8a035c017018e09bc0138905007200a454483af00c307b402ac029003e05cc077802704ea21f41064053803e014c12b802880a70ebc890826f002e032c01c80270212241406b805303da00a2029c029003e05cc077802704ea08341798d78807702e400b4039829e02dc00b402d832a3f7200bc01701e6009c08480390192005c0168029032600ec00681268073005c000801f02e6009c36080cd0dbe00d420b803901e6014c3c78017181600d2029c017001a009c0438e15021500e600f802701c200e201ac02d0025005e0168013005203bc00b803182c209ba00bc175002e009c00f91210506057c360817302960bbc89187cd07ea4cfc0ec402d817600a60fa8031011a00b40148001003e05cc01382830d8205ac88c859103d100a60189121009e0ecc1fa8c0b003e44840168283004e182c0144031806207d40ae80270cb20534013860b07c600b479f800d082a0eac00f815f02e603bc0b2814b02ea1ddc078403182ce07d400f815f01de009c018805300aa19640168c09006a01840b2814d014202aa030c001003e05cc01381f1049e0ce47be8082806b000401380351efa0ce2029c3b300a900c601883b301a100c60168001003e009c018801b0b1209e4029931919ea32d47f2810680a7000400f8173004e1d6485d809503d100c600080271e7e00c419c875907e2471404a8089079a4cac4734031846a027c30d83f1238a1e0c09e40298002007c0138029046a47e430d81370022089412c40298002007c0b9802701621d6404a847d03d2438c88c82452285005e07781648003000433c801f004e005c047800d1ae600a43c580388053147c3ba8236802f00c4051802901161e440008679003e057c013877b00c244040b581b907f6031c02980d301ea005c3d94061803e1dec018856b0fb500c6051802901161e4400f815f004e006c3c591008053000433c801f004e00a44bf9341241e35146b9854f0fb6219405a40298146007c05b816b00521e043ed806902f61e4418b803107f2116a014c01f016e05ac3c880a3000219e40af8173004e0184713910107f209fc0358317083a192c01440b7a096014a05ac0010cf2007c0af802700361a5432681228147028c07980a3143e0002051c0010cf2009c05182ab0215028e047800d19ce014a047c0010c8234840254001811e054400082c5004e0ebc5c44001803e023c05a80010f1a00e2000c0b50146000404783f302a2007c01388c1041208cc08780fb019619cc65784b70a0d02d60478027037a0ebc0d6844e814700044c2808f800200b40d24035803e05cc0138229010607f2018c01f01461f6a000c78b004e00d400f815f000200c404791011e7e0ea40934035803e05cc17c814a800300c4000825102a2191400f8035012a02d40888190816b0544322801f02e61c040024035803e05cc07782f90c5100060a88645004e00041c4808f003e057c11f90c30f0242fc19680ab07e24d0c2234031811e0544322801f004e44841fa82830d824cfc05a8389089e196c3c08775268600d40c88001217a0d5401840b5803e023c89086c105060544322815f016a02dc3c690ef047a42c205bd075047a432205ac01f02be009c891878d21f1023e0a8801f02be03bc013816b0302014c034819b011e02dc05a828703161e3480440b7803e057c0a881810336023c0b58645004e06ec8808781234a0662047c27f050a023c0448c67016e04020cdc1510c8a009c00f816b0002057c0cd823f0f16430a0cdc01f02a205ac3c5801f02be05cc013819b00c106060a88645004e007c0b5800102be05cc0c080a30fb6430c030823f033706ec880418182a206040cd82108333007c0b581988337176c064801f0c9204dc35e86950d3a12f4278419982a219140138198830305443228027003e05ac000815f05061b0489190bd0f1a08fc87c417b803e057c3c580b482a3007c0af80270f161e44123404b804e042a00fc04b003e014a09ec3cd13e1007e372813d003d04061d88753247d02d60778027050e261a037c8db00220802029c0ef004e004c0b2814d030207042f5806f015604040bd801f048202d43728053062a235c0f9820f03ea00b40a5844308a221a40ba919f01e605441c38adc82f701bc0558013004e066c02a81a5005a02341388581042e05ec1d585890462164407b8169072e43ca0d2c1f5002602ee07780ba80ab03bc02a419b81de015400980ef02ca009c0f981f5005a02340a8406f81de004c03780ef00aa007c37280ef02ca004c01381f3053a07d442d8150830f3fac062c027008e066a048c5d3252a1eec26285ed05a215dc04880c482a3057c3ed816b02a104760c3811c8343069c762419b809a04320b8c027089d041e08381171a0a05c2025c6e5009504061f2803a80bf0e7402f409d813a0402077c1dd17ea03ba0ccc0010436052a0c8c24504a241420c7c027021905c639480cd02e505ae0e58172827304e40b5916f036645d20b5c1db037e45a209cd16122a6074c8ad4105820a441208ec11d22bd043e1e18b6a820304048ad41059df207448854101a2d2074479340fda06a066c793409d813a06cc0ea8f14813b454c0ef8f1e810308740d9821e805706940158012807b)))) (q (q (ReplayFast.packedGroup 6 0x1f7404240a983624a8c020805523d902360468023890e190c011408d815202141b78081811a02040ed81d320f902a621781a304a228240e680a881c3041c07040df80a6062a059c0df016607840d5902481d307540eb9032813b3c1478181d31e0d0216042813e805b009c01681048137009c04e809a81af009c085810900e62592054cf5503b63d3a04ec0f50366076c886408d84aa0202036c07300d9021604281b303b644da045c0c525fd021689781d3225501be07d80c880db009c08a8067a4ba1cb2025c05900c100f602a8060805b00b40d981df1ded00b677a81d52205001e076803c800300b4000809d000e20647f5804d0061001e000809d005a001c0258e6b00cd012e0168001013a012c00381d51cf6019e054808d030e063c062853d09d20802025c02d00961e2c79c404b80960004685802d013a001c03387bb009601546ce806080cf01347f580e9018d012e000809d005a00cc40c402d800200b478f8f2703a63cb2016c02d035607548b7402da2ea075c8b44001800200b40be817e800300040258eab010e139a025c0d700950006016845f0002077c23c80fd00cd018e3c5801e805b001c016806d00c60004262808300aa1b442b0808880db3a2472b864d0675019e029804e80c7019c031802d22c211e48148053009e067c3c8817680cf019c03688e500de0b9a036c063005a1224245808b0a9201b440c8fdf032e40e2031c02d1e2a3cb4326808508da11c40088062810b193468580070062031c026853d25fd00b60168f15010a15940878549023601b2087c0850aba342c00380c6810b342c3438007021e239403382e6805b00b404281ab000e01b473d81110aba031a088c00700da39ec087c0890a7a031a044c031018e013497f861f0c361f3c298406d809e0224036402d8356456a00ac04f028e00b408d810f1f36048400a84bf20721c1c013900e821f013c0ca819d1f921e447ef810d1faa00340ed410d89761a0a016c02d206900ee039803a820f041c0e981db1f9d041e7ec81b31fa503e67dc81b31f7500de07c8eb8801f003c01b81df03aa455204dc02701364442081c1d703a63ae2080d02b036640da07fc06b02620182075c0eb03da0462021c69f0352010c20f81790a4903d6882910703a6440a070c0e11fb503ce00d84d7204603c60e9902681c73d0c7a381b31e89037e7648ec503b63b2a04dd10b037e441203cc16f01de04bc07b8fd1032a409200ac12101361cfa005c07f004e02640058087091e01cc03c810a8017037c01386c101220264034808700a61e3c3c5808d0eee013c08b80f1002a004402180410882002c07980e300ba251c8f1813a81c7038c0f380ee81e70f0c11940f181be1e2c08b8777011a1e3c0198053004e021c360809100d24b2435d80f1254a1fac96c83c3079e03ec49040f1809e04bc032816f01de03dc8ae914f225a154c0d1902524623f42077c20b025d038e095816d01c33f5c0df8fd081bf03148fe40db804e0454273810a81a7088c0754001825a0002015c02b000103460718000819704d400040c9a4b60002063c25f0001030e0f1800081831aac00040bf8d9e0002010c021000102ee8b280008173422400040b785760002024c049000102d648480008157036c00040a9887e0002051c64f0001002600480008143232c000409f9506000204bca5d00010256415800081233e1c000408fa1320002046c6050001022e2b780008113161400040878af20002041c5ed000101fe3e9800080d717c400040698fae0002030c6090001017e303800080b3175400040558ba60002029c58f000100d601a8aa6807f00ec03980588077000400c805523de016407d803a807b000400c85ed0ba6009c07981430e2500ee92e8a5c807300f400040358002013c2e98027006a1abc06483cb021a00e402a91ec807302fc02740358002013c0138053021a02440008113009e009c029810d0196042c06b8d2f119603cc01d87bb007200d40548aab0d922aac2f3828b146e00fc56b405380a6013c25d84b500b300042e991ed01f62422029c001009e174c01380530ade024404b4053809e014c00c80558002174c01385ed00aa242407d82070da2025a02ac0010bda01cc25881450da1014e000804f0ba6014c2f691ed098a03ec28485950d89014e02780010ba602448f6403b8226284453c81ef145100e64c88a48806b1b9402780cb01bd00ce2c18000806315cc0004019800201ec3dd801880533f84000401fa52a000200dd025205a06fc819401780be03fa006c58b0003007c00b8001006a0fcc00d8417001a00a40e180c7224200cc9b94029805203bc018401b82ea00d400d8001002e00a400f815f02e603bc0b280ab029a303448688511256090409483d4806701644b5401b802e006c2d580348037005c013865d002e412c03480290326000403f80ef03160a1c00f802700360ed48044001806a0ebc013801f037a24140358053007600e400b80290326113c0008163013208d402a81ed04de05040c489370b4e1694019891f10ca164a019c02700e60302000c017018e09bc01381bd079a1d0c48280390052018400b806b004e2414061801f037a014c01c8029032600040b980ef19ea47e4993803310ca0a1c23881e9031901ae1d78017004e007c0de806b02c6014c1e783f71242) (q (ReplayFast.packedGroup 5 0x5e0038053000a0034042804f033a006c034801700fe002c09c801990f6034c04880ee802f020c08b804f01860184064805901f621ec07180f3025d001600b8087000a1a7c0358042800b009c00b8053009e001c034800d00660014042878b119e0064049808f004a02bc39f8951086a255a012cfc51f8206cc7e14005804e005c029804f000e0034012812503460384467825100090096013801700a6013c003800d0346038407c88cf004a09447d24025836609447d340198f16030c0374017801a001c08b878b023a02b4034802d0862004a008c04b1d8d0026074902f035640b2003c00d000e01ac017800900624aea004c03300a6021c0068011000e0024012806b005e01ec1b580690032011c4a3805703ce0f341e18343002d00660198053010e00340038025003201ec97f846f015602fc02a806b09ca1eb4211928100910026035801906d6014427d88cd25fe3fb430f8009100e13a2004c055214200241e19343012a051a012c00700d600bc0068024805f0034019878b007a2062012c06b083e01040f34007801a00cc00380390181001e0068033004e05a402a801f004e0034019816900aa02e40628fed0116061c03d806900a601fc01a8007019a06d2003d281000e02d2008c08700a607140e485ad0b6a071c14c8011031600bc0628061004a01fc0389237006900be2da85ad005e1e2c030402f801a00cc1b58027016100460e381c5001a00cc1b5808700a600442a2805d1fd609ea008c1c7039201ec006803326d20044012804d004e00ba008c01100ee02d4237407b811a02040438033001a154403d801125723fac7f687930ace022203dc081010e00cc006855100aa236c247925d0c4e186c04b863f01ba0c7c03d83d9014d0236006803306d6021c25888e510ad02060438033001a15443bb80a080fb0404818407583b606cc817406980d205c202dc0f10035015e04e8057226a06ac89b405783ae075489d404b9d96074c7644037806e012c7ec81d51fb5012e01b810303563f5a018c0a3010e012c011803300a6251c2378fed0061012e0118033009a056c97f861f08ba0064043804b09d201ac06f404b838a037a020c02325a600cc0c7804d25fe187c22e815b004e042c00c8075158e031a011c033004e008c08b8565269e01f447280831a5e186c02080532506015c02d8045138e1e3c1d482270096250401a80a51d49011601388e50eb1010601181170aca009c69780de8047009c0d892a30082257c0d880a9254601140138041262200cc10c85650abe026c011931101c2007473492a3008a0104065808c8047038404d804f004e033c0d180230102) (ReplayFast.packedGroup 4 0x13c00c8195004a3f1c0ed8fc0804b01cc92e804f227e450489d86ef00da04c40104019833a039200bc0170eee007a00bc063001a021c00288e5002e0034043800511ca004c1c1801900c6002c029804f10f60084013807324ba08bc0c1402181ce31cc0aa8b9c803301fc00f4017804e1d62009c00d000a11e4020400b8016003e006808701b60012005c007001a02cc0068005010e01cc92e80030e76003c4728069001640640ed901a8017008400680330016004c00b81db200a40f481d83550f3e31bc07b8c6c802740dc0ed903e8017014c027800d00fe002c0098017a0660934801401383b6006481c400f801a021c00288e5000e4054800800f049a409a007c08700a6013c08a81a0800b003400b8005000e003c3c5807d004a10cc0348012804b406480b81b32029003e029804f00d2021c012800f005200ac032402da4824caa015c157026500a6002887a801f005c3c58053009e00340438033016e00ac0ab8b99001e03dc5ca400f802e1e2c05b8053009e021c0158157000a2e54003877b010e00ac3c580b70066055c5cc8159001a172c5b985230d0e0e0c0a9802d0a76228c446800f0fda00a2007c0ad001e067c2a980d4805b047c0144025800a21ec029804f00d200940ab8b80804b01a40438c9c8037006c03a805b2045))) (q (ReplayFast.packedGroup 3 0xcc0168011001600ec03c401380061e3c05d400f8002000c3c78791001a021c0298033075e008c00e92dd001e03640a4809e801f008c0a380110076003a008c01b032a0382007c027001601cc0c180d7013225f407d82a901d60052000c0030f1e1e44006808700a6045c013810b1a5e028405d80ed017a1404004804f091e02640598001019a03ac0da892b0041002e013807300cd00260018791001a0102003c0090021001602a80030f1e007a001c003000a1e2c0504005801a021c0038005008a045a002c003000e0034043803e8007001c006808700a6013c00280130016005c02f800f003201cc001932b033a) (q (ReplayFast.packedGroup 1 0x23340048037032a001a005c00100061e3c01980a102190006001878f00a60344001800d0f1e021c07f80130012003c00080030f1e1e44006808700a6) (ReplayFast.packedGroup 0 0xa6000c3c780d10002000c3c8800d010e00cc00580050aa2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34813 : (runProg 6 (evenMask 217) (s34813,get4 s34813 0) p34813).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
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
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [12] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [12] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [12] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [12] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h62 h72 h80 h84 h103 h104 h108 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34813 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3372,Z7322,(R u1 Z3 1)⟩,⟨(R u16 (R Z799 u8 8) 16),Z4906,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u29 Z1554 29),Z5537,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u16 Z2455 16),Z6446,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z139,Z3644,Z7525,Z139⟩,⟨Z1114,Z5011,Z1114,Z1114⟩,⟨Z1789,Z5713,Z1789,Z1789⟩,⟨(R u113 Z2615 113),(R Z6620 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u72 Z391 72),Z3866,Z7642,(R u72 Z391 72)⟩,⟨(R u72 Z1230 72),Z5132,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u103 Z2022 103),(R Z5998 u104 104),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2856,Z6829,Z2856,Z2856⟩⟩,⟨⟨Z556,Z4218,(R Z7811 u104 104),Z556⟩,⟨Z1409,(R (R Z5266 u62 62) u126 126),Z1409,Z1409⟩,⟨(R u124 (R u108 Z2278 108) 124),Z6224,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨(R u124 Z3089 124),Z7090,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3456,Z7352,(R u65 Z27 65)⟩,⟨(R Z930 u84 84),Z4925,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1592 93),(R (R Z5579 u62 62) u126 126),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2509 113),Z6482,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3710,(R Z7545 u104 104),(R u65 Z226 65)⟩,⟨Z1140,(R (R Z5045 u62 62) u126 126),Z1140,Z1140⟩,⟨Z1831,Z5743,Z1831,Z1831⟩,⟨Z2731,Z6717,Z2731,Z2731⟩⟩,⟨⟨Z471,Z4056,Z7680,Z471⟩,⟨(R u93 Z1299 93),Z5160,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2056 u8 8),Z6038,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2881,Z6854,Z2881,Z2881⟩⟩,⟨⟨(R u16 Z576 16),Z4396,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1440,Z5302,Z1440,Z1440⟩,⟨(R u45 Z2309 45),Z6349,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3232,Z7203,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3536,Z7390,(R u65 Z62 65)⟩,⟨(R u20 Z992 20),(R (R Z4964 u62 62) u126 126),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1645,Z5608,Z1645,Z1645⟩,⟨(R u49 Z2528 49),Z6522,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u72 Z284 72),Z3767,Z7576,(R u72 Z284 72)⟩,⟨Z1171,Z5069,Z1171,Z1171⟩,⟨(R Z1867 u104 104),(R (R Z5809 u62 62) u126 126),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2784 u126 126),Z6766,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z504,(R (R Z4116 u62 62) u126 126),(R Z7711 u104 104),Z504⟩,⟨Z1349,Z5211,Z1349,Z1349⟩,⟨(R u108 Z2176 108),Z6084,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u124 Z2976 124),Z6921,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4520,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1483 29),Z5457,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2328 109),Z6378,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3274,Z7238,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3594,Z7506,(R u1 Z99 1)⟩,⟨(R u20 Z1008 20),Z4987,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1723,(R (R Z5661 u62 62) u126 126),Z1723,Z1723⟩,⟨(R u49 Z2576 49),Z6568,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3826,(R Z7611 u104 104),(R (R Z325 u8 8) u39 39)⟩,⟨Z1197,Z5108,Z1197,Z1197⟩,⟨Z1948,Z5958,Z1948,Z1948⟩,⟨(R u103 Z2833 103),Z6802,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z533,Z4170,Z7754,Z533⟩,⟨Z1383,Z5242,Z1383,Z1383⟩,⟨(R u108 Z2220 108),Z6170,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u124 Z3032 124),Z6971,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z750,(R (R Z4616 u62 62) u126 126),Z750,Z750⟩,⟨(R u93 Z1499 93),(R (R Z5501 u62 62) u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2383 45),Z6408,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3319,Z7285,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3382,Z7332,(R u1 Z10 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4910,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1564 29),Z5545,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6454,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨(R u72 Z172 72),Z3651,Z7530,(R u72 Z172 72)⟩,⟨Z1119,Z5016,Z1119,Z1119⟩,⟨(R u103 Z1808 103),Z5720,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u20 Z2647 20),Z6656,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u104 104),Z3881,Z7651,(R (R (R u72 Z403 72) u80 80) u104 104)⟩,⟨(R u72 Z1241 72),Z5138,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R (R u103 Z2027 103) u104 104),Z6010,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2862,Z6834,Z2862,Z2862⟩⟩,⟨⟨Z560,Z4240,Z7836,Z560⟩,⟨Z1413,Z5272,Z1413,Z1413⟩,⟨(R u124 (R u108 Z2284 108) 124),Z6245,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z7107,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3469,Z7357,(R u65 Z31 65)⟩,⟨Z934,Z4931,Z934,Z934⟩,⟨Z1604,Z5587,Z1604,Z1604⟩,⟨(R u113 Z2513 113),Z6492,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z247,Z3719,Z7555,Z247⟩,⟨Z1144,Z5053,Z1144,Z1144⟩,⟨(R Z1842 u44 44),(R (R Z5752 u62 62) u126 126),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R Z2756 u62 62),Z6742,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z486,Z4070,Z7687,Z486⟩,⟨Z1316,Z5172,Z1316,Z1316⟩,⟨(R u109 Z2116 109),Z6052,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2889 u104 104),(R Z6861 u104 104),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨Z593,Z4426,Z593,Z593⟩,⟨(R u124 Z1446 124),(R (R Z5308 u62 62) u126 126),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2315 109),Z6353,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3237,(R Z7207 u104 104),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3563,Z7491,(R u65 Z66 65)⟩,⟨(R u20 Z996 20),Z4968,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1654,Z5621,Z1654,Z1654⟩,⟨(R u113 Z2549 113),Z6534,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u72 Z288 72),Z3795,Z7583,(R u72 Z288 72)⟩,⟨Z1178,Z5090,Z1178,Z1178⟩,⟨(R u109 Z1906 109),(R (R Z5848 u62 62) u126 126),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2796,(R Z6771 u104 104),Z2796,Z2796⟩⟩,⟨⟨Z509,Z4130,Z7723,Z509⟩,⟨Z1357,(R (R Z5220 u62 62) u126 126),Z1357,Z1357⟩,⟨Z2182,Z6106,Z2182,Z2182⟩,⟨Z2999,Z6946,Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4538,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1487 93),Z5464,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2333 45),Z6384,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3295 124),Z7243,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3614,Z7510,(R u1 Z103 1)⟩,⟨Z1042,Z4992,Z1042,Z1042⟩,⟨Z1751,(R (R Z5670 u62 62) u126 126),Z1751,Z1751⟩,⟨(R u49 Z2586 49),Z6582,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u72 Z331 72),Z3843,Z7622,(R u72 Z331 72)⟩,⟨Z1201,(R (R Z5113 u62 62) u126 126),Z1201,Z1201⟩,⟨Z1968,Z5974,Z1968,Z1968⟩,⟨Z2842,Z6812,Z2842,Z2842⟩⟩,⟨⟨Z539,(R (R Z4184 u62 62) u126 126),(R Z7771 u104 104),Z539⟩,⟨Z1388,Z5247,Z1388,Z1388⟩,⟨Z2232,Z6186,Z2232,Z2232⟩,⟨Z3043,Z7026,Z3043,Z3043⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4668 u62 62) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1503 29),Z5516,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2395 45),Z6416,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3326,Z7309,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3390,Z7341,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4915,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1568 29),Z5550,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2498 49),(R Z6462 u104 104),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u72 Z180 72),Z3677,Z7536,(R u72 Z180 72)⟩,⟨Z1125,Z5022,Z1125,Z1125⟩,⟨Z1818,Z5732,Z1818,Z1818⟩,⟨(R u124 Z2665 124),Z6668,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u1 Z408 1),Z3885,(R Z7661 u104 104),(R u1 Z408 1)⟩,⟨(R Z1249 u84 84),Z5143,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z2042,Z6018,Z2042,Z2042⟩,⟨Z2867,(R Z6840 u104 104),Z2867,Z2867⟩⟩,⟨⟨Z564,Z4314,Z7846,Z564⟩,⟨(R u20 Z1418 20),Z5279,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u124 (R u108 Z2288 108) 124),Z6256,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z7166,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3503,Z7369,(R u1 Z36 1)⟩,⟨Z979,Z4952,Z979,Z979⟩,⟨Z1624,(R (R Z5596 u62 62) u126 126),Z1624,Z1624⟩,⟨(R u113 Z2517 113),Z6500,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3756,Z7560,(R Z269 u8 8)⟩,⟨Z1148,Z5060,Z1148,Z1148⟩,⟨Z1848,Z5779,Z1848,Z1848⟩,⟨Z2770,Z6751,Z2770,Z2770⟩⟩,⟨⟨Z492,Z4086,Z7692,Z492⟩,⟨Z1327,Z5177,Z1327,Z1327⟩,⟨Z2133,Z6064,Z2133,Z2133⟩,⟨(R u49 Z2895 49),Z6872,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4462 u62 62) u126 126),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u124 Z1455 124),Z5424,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2319 109),Z6357,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3258,Z7216,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3575,Z7496,(R u65 Z70 65)⟩,⟨(R u20 Z1000 20),(R (R Z4977 u62 62) u126 126),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1658 u80 80),Z5646,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2553 113),Z6546,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z292,Z3813,(R Z7589 u104 104),Z292⟩,⟨Z1183,Z5096,Z1183,Z1183⟩,⟨Z1925,(R (R Z5858 u62 62) u126 126),Z1925,Z1925⟩,⟨Z2818,Z6777,Z2818,Z2818⟩⟩,⟨⟨Z516,Z4142,Z7735,Z516⟩,⟨Z1364,Z5229,Z1364,Z1364⟩,⟨Z2207,Z6132,Z2207,Z2207⟩,⟨(R Z3022 u60 60),Z6950,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z714,Z4554,Z714,Z714⟩,⟨(R u93 Z1491 93),Z5472,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2356 109),Z6393,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3300,(R Z7249 u104 104),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3619,(R Z7514 u104 104),(R u65 Z117 65)⟩,⟨(R u93 Z1077 93),(R (R Z5000 u62 62) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1761,Z5693,Z1761,Z1761⟩,⟨(R u49 Z2591 49),Z6596,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z3850,Z7631,(R u103 (R u72 Z335 72) 103)⟩,⟨(R u20 Z1206 20),Z5118,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R Z1972 u104 104),Z5982,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2846,Z6817,Z2846,Z2846⟩⟩,⟨⟨Z544,Z4200,Z7786,Z544⟩,⟨Z1395,Z5254,Z1395,Z1395⟩,⟨(R u108 Z2270 108),Z6196,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u124 Z3080 124),Z7057,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u16 Z781 16),Z4696,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1527 93),Z5525,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2412 109),Z6428,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3335,Z7314,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3430,(R Z7345 u104 104),(R u65 Z23 65)⟩,⟨Z926,Z4920,Z926,Z926⟩,⟨(R u93 Z1582 93),Z5571,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2505 49),Z6474,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z194,Z3694,(R Z7541 u104 104),Z194⟩,⟨Z1135,(R (R Z5040 u62 62) u126 126),Z1135,Z1135⟩,⟨Z1824,Z5738,Z1824,Z1824⟩,⟨(R u49 Z2682 49),Z6678,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3958,Z7673,(R u65 Z446 65)⟩,⟨(R u93 Z1286 93),Z5148,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2052 u8 8) u39 39),Z6026,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2873,Z6847,Z2873,Z2873⟩⟩,⟨⟨Z568,Z4350,Z568,Z568⟩,⟨Z1425,(R (R Z5296 u62 62) u126 126),Z1425,Z1425⟩,⟨(R u45 Z2303 45),Z6272,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7180 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3527,Z7383,(R u1 Z40 1)⟩,⟨(R Z986 u84 84),Z4956,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1637,Z5603,Z1637,Z1637⟩,⟨Z2522,Z6512,Z2522,Z2522⟩⟩,⟨⟨(R u72 Z276 72),Z3762,(R Z7570 u104 104),(R u72 Z276 72)⟩,⟨Z1164,Z5064,Z1164,Z1164⟩,⟨(R u108 Z1858 108),(R (R Z5788 u62 62) u126 126),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2779,(R Z6756 u104 104),Z2779,Z2779⟩⟩,⟨⟨Z499,Z4102,Z7704,Z499⟩,⟨Z1344,Z5186,Z1344,Z1344⟩,⟨(R Z2157 u44 44),(R Z6072 u104 104),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2946,Z6877,Z2946,Z2946⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4506 u62 62) u126 126),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u29 Z1470 29),(R (R Z5441 u62 62) u126 126),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2323 109),Z6366,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3263,Z7228,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3585,Z7501,(R u1 Z89 1)⟩,⟨(R u20 Z1004 20),Z4981,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5654,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2557 113),Z6554,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z314,Z3821,Z7599,Z314⟩,⟨Z1192,Z5101,Z1192,Z1192⟩,⟨Z1940,(R (R Z5868 u62 62) u126 126),Z1940,Z1940⟩,⟨(R u103 Z2823 103),Z6795,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z522,Z4156,(R Z7742 u104 104),Z522⟩,⟨Z1375,Z5237,Z1375,Z1375⟩,⟨(R Z2214 u44 44),Z6146,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u124 Z3028 124),Z6957,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z721 u80 80),Z4602,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1495 93),(R (R Z5492 u62 62) u126 126),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2362 109),Z6402,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3310,Z7259,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3635,Z7520,(R u65 Z127 65)⟩,⟨Z1095,Z5006,Z1095,Z1095⟩,⟨Z1774,Z5701,Z1774,Z1774⟩,⟨(R u113 Z2605 113),(R Z6610 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3855,Z7638,(R u103 Z346 103)⟩,⟨(R u20 Z1214 20),Z5127,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R Z1976 u104 104),Z5990,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2851,(R Z6821 u104 104),Z2851,Z2851⟩⟩,⟨⟨Z550,Z4212,(R Z7806 u104 104),Z550⟩,⟨Z1403,Z5259,Z1403,Z1403⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6210,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R u124 Z3085 124),Z7085,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u16 Z789 16),(R (R Z4716 u62 62) u126 126),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1532 93),Z5532,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6436,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3352,Z7318,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3373,(R Z7324 u104 104),(R u1 Z4 1)⟩,⟨(R u16 (R Z802 u8 8) 16),Z4907,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u29 Z1555 29),(R (R Z5540 u62 62) u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2456 u44 44),Z6448,(R Z2456 u44 44),(R Z2456 u44 44)⟩⟩,⟨⟨Z141,Z3645,Z7527,Z141⟩,⟨Z1116,Z5012,Z1116,Z1116⟩,⟨(R Z1791 u39 39),(R (R Z5715 u62 62) u126 126),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2616 113),(R Z6624 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z3868,Z7643,(R (R u72 Z400 72) u80 80)⟩,⟨(R u72 Z1235 72),Z5133,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z6000 u104 104),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2857,Z6830,Z2857,Z2857⟩⟩,⟨⟨Z557,Z4220,(R Z7814 u104 104),Z557⟩,⟨Z1410,Z5267,Z1410,Z1410⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6238,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R u124 (R u108 Z3090 108) 124),Z7092,(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3460,Z7353,(R u65 Z28 65)⟩,⟨(R Z931 u84 84),Z4926,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1593 93),Z5580,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2510 113),Z6486,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3712,Z7552,(R u65 Z227 65)⟩,⟨Z1141,Z5046,Z1141,Z1141⟩,⟨Z1834,(R (R Z5745 u62 62) u126 126),Z1834,Z1834⟩,⟨Z2734,Z6730,Z2734,Z2734⟩⟩,⟨⟨Z472,Z4062,Z7681,Z472⟩,⟨Z1304,Z5161,Z1304,Z1304⟩,⟨(R u45 Z2084 45),Z6046,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2884,Z6855,Z2884,Z2884⟩⟩,⟨⟨(R u16 Z577 16),Z4402,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1442,Z5303,Z1442,Z1442⟩,⟨(R u45 Z2312 45),Z6350,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3233,Z7204,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3538,Z7391,(R u65 Z63 65)⟩,⟨(R u20 Z993 20),Z4965,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1647,Z5611,Z1647,Z1647⟩,⟨(R u49 Z2529 49),Z6524,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u72 Z285 72),Z3771,Z7577,(R u72 Z285 72)⟩,⟨Z1172,(R (R Z5071 u62 62) u126 126),Z1172,Z1172⟩,⟨Z1871,(R (R Z5812 u62 62) u126 126),Z1871,Z1871⟩,⟨(R Z2785 u126 126),Z6768,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z506,Z4117,Z7718,Z506⟩,⟨Z1354,Z5216,Z1354,Z1354⟩,⟨(R u108 Z2177 108),Z6086,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u124 Z2987 124),Z6922,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4526,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1484 93),Z5458,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2329,Z6380,Z2329,Z2329⟩,⟨Z3284,Z7239,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3595,Z7507,(R u1 Z100 1)⟩,⟨(R u20 Z1009 20),(R (R Z4989 u62 62) u126 126),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1735,Z5662,Z1735,Z1735⟩,⟨(R u49 Z2577 49),(R Z6572 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u72 Z328 72),Z3829,Z7618,(R u72 Z328 72)⟩,⟨Z1198,Z5109,Z1198,Z1198⟩,⟨Z1949,Z5960,Z1949,Z1949⟩,⟨Z2835,Z6805,Z2835,Z2835⟩⟩,⟨⟨Z534,Z4172,Z7758,Z534⟩,⟨Z1384,Z5243,Z1384,Z1384⟩,⟨(R u108 Z2223 108),Z6178,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u124 Z3034 124),Z6991,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z771 u80 80),Z4618,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1500,(R (R Z5504 u62 62) u126 126),Z1500,Z1500⟩,⟨(R u45 Z2385 45),Z6409,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3320,Z7286,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3384,(R Z7335 u104 104),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4911,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1565 29),Z5546,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2490 49),Z6456,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u72 Z174 72),Z3653,(R Z7531 u104 104),(R u72 Z174 72)⟩,⟨Z1121,Z5017,Z1121,Z1121⟩,⟨(R u103 Z1809 103),Z5721,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2649 u60 60),Z6658,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u104 104),Z3882,(R Z7652 u104 104),(R (R (R u72 Z404 72) u80 80) u104 104)⟩,⟨Z1242,Z5139,Z1242,Z1242⟩,⟨(R (R u103 Z2028 103) u104 104),Z6012,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2864,Z6835,Z2864,Z2864⟩⟩,⟨⟨Z561,(R (R Z4246 u62 62) u126 126),Z7839,Z561⟩,⟨Z1414,Z5273,Z1414,Z1414⟩,⟨(R u124 (R u108 Z2285 108) 124),Z6246,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨(R u124 (R u108 Z3095 108) 124),Z7122,(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3472,Z7361,(R u65 Z32 65)⟩,⟨Z936,Z4932,Z936,Z936⟩,⟨Z1606,Z5588,Z1606,Z1606⟩,⟨(R u113 Z2514 113),Z6494,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z255,Z3722,Z7556,Z255⟩,⟨Z1145,(R (R Z5056 u62 62) u126 126),Z1145,Z1145⟩,⟨(R Z1844 u44 44),Z5757,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2757,Z6743,Z2757,Z2757⟩⟩,⟨⟨Z488,Z4074,Z7688,Z488⟩,⟨Z1321,Z5173,Z1321,Z1321⟩,⟨(R u109 Z2121 109),Z6054,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2890 u104 104),(R Z6862 u104 104),(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨Z594,Z4442,Z594,Z594⟩,⟨(R u124 Z1449 124),(R (R Z5312 u62 62) u126 126),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2316 109),Z6354,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3242,Z7209,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3566,Z7492,(R u65 Z67 65)⟩,⟨(R u20 Z997 20),Z4969,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1655 u80 80),(R (R Z5623 u62 62) u126 126),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2550 113),Z6536,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u72 Z289 72),Z3799,Z7584,(R u72 Z289 72)⟩,⟨Z1179,Z5091,Z1179,Z1179⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5852 u62 62) u126 126),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2810 u39 39),Z6773,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z510,Z4134,Z7725,Z510⟩,⟨Z1358,Z5221,Z1358,Z1358⟩,⟨Z2187,Z6120,Z2187,Z2187⟩,⟨Z3018,Z6947,Z3018,Z3018⟩⟩,⟨⟨Z671,(R (R Z4546 u62 62) u126 126),Z671,Z671⟩,⟨(R u93 Z1488 93),Z5467,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2334 45),Z6385,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3296 124),Z7244,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3615,Z7511,(R u1 Z104 1)⟩,⟨(R u29 Z1044 29),Z4993,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1756,(R (R Z5678 u62 62) u126 126),Z1756,Z1756⟩,⟨(R u49 Z2587 49),Z6584,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u72 Z332 72),Z3845,Z7624,(R u72 Z332 72)⟩,⟨(R u20 Z1202 20),Z5114,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1969,Z5976,Z1969,Z1969⟩,⟨Z2843,Z6813,Z2843,Z2843⟩⟩,⟨⟨Z541,Z4188,(R Z7774 u104 104),Z541⟩,⟨Z1391,Z5248,Z1391,Z1391⟩,⟨Z2235,Z6190,Z2235,Z2235⟩,⟨Z3044,Z7029,Z3044,Z3044⟩⟩,⟨⟨Z776,Z4670,Z776,Z776⟩,⟨(R u29 Z1505 29),(R (R Z5519 u62 62) u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2398 45),(R Z6418 u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3327,Z7310,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3422,Z7342,(R u65 Z20 65)⟩,⟨Z883,Z4916,Z883,Z883⟩,⟨(R u29 Z1569 29),(R (R Z5557 u62 62) u126 126),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2500 49),(R Z6464 u104 104),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z182,Z3689,Z7537,Z182⟩,⟨Z1132,(R (R Z5027 u62 62) u126 126),Z1132,Z1132⟩,⟨Z1819,Z5734,Z1819,Z1819⟩,⟨(R u124 Z2671 124),Z6670,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u65 Z434 65),Z3886,(R Z7662 u104 104),(R u65 Z434 65)⟩,⟨Z1254,Z5144,Z1254,Z1254⟩,⟨Z2044,Z6020,Z2044,Z2044⟩,⟨Z2868,Z6842,Z2868,Z2868⟩⟩,⟨⟨Z565,Z4326,Z7848,Z565⟩,⟨Z1419,Z5280,Z1419,Z1419⟩,⟨(R u108 Z2290 108),Z6258,(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨(R u124 Z3100 124),Z7174,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3506,(R Z7371 u104 104),(R u1 Z37 1)⟩,⟨(R Z983 u84 84),Z4953,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u16 Z1625 16),Z5598,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2518 113),(R Z6502 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3758,Z7565,(R Z270 u8 8)⟩,⟨Z1154,Z5061,Z1154,Z1154⟩,⟨(R u108 Z1852 108),(R (R Z5781 u62 62) u126 126),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2772,Z6753,Z2772,Z2772⟩⟩,⟨⟨Z496,Z4088,Z7696,Z496⟩,⟨Z1328,(R (R Z5181 u62 62) u126 126),Z1328,Z1328⟩,⟨Z2136,Z6066,Z2136,Z2136⟩,⟨(R u113 Z2933 113),Z6873,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u108 Z601 108),Z4466,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u124 Z1458 124),Z5426,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2320 109),Z6358,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3259,Z7221,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3577,Z7497,(R u65 Z71 65)⟩,⟨(R u20 Z1001 20),Z4978,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5648 u62 62) u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2554 113),Z6548,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z293,Z3816,Z7591,Z293⟩,⟨Z1184,Z5097,Z1184,Z1184⟩,⟨Z1934,(R (R Z5862 u62 62) u126 126),Z1934,Z1934⟩,⟨(R u103 Z2819 103),Z6778,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z517,Z4144,Z7736,Z517⟩,⟨Z1368,Z5230,Z1368,Z1368⟩,⟨Z2209,Z6136,Z2209,Z2209⟩,⟨(R Z3023 u60 60),(R Z6951 u104 104),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z718 u80 80),Z4556,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1492 93),Z5477,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2357 109),Z6394,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 Z3307 124),Z7251,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3620,Z7516,(R u65 Z118 65)⟩,⟨(R u93 Z1082 93),Z5001,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1762,Z5694,Z1762,Z1762⟩,⟨(R u113 Z2602 113),Z6600,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z3852,Z7633,(R u103 (R u72 Z336 72) 103)⟩,⟨(R u20 Z1208 20),Z5120,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R Z1973 u104 104),Z5984,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2847,Z6818,Z2847,Z2847⟩⟩,⟨⟨Z545,Z4202,Z7789,Z545⟩,⟨Z1396,(R (R Z5256 u62 62) u126 126),Z1396,Z1396⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6198,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z7082,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4702 u62 62) u126 126),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1528 93),Z5526,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6430,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3337,Z7315,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3451,Z7347,(R u65 Z24 65)⟩,⟨Z927,Z4922,Z927,Z927⟩,⟨(R u93 Z1583 93),Z5572,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2506 113),Z6476,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3696,(R Z7542 u104 104),(R u1 Z195 1)⟩,⟨Z1136,Z5041,Z1136,Z1136⟩,⟨Z1825,Z5739,Z1825,Z1825⟩,⟨(R u113 Z2708 113),Z6682,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4050,Z7674,(R u65 Z447 65)⟩,⟨(R u93 Z1287 93),(R (R Z5155 u62 62) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2053 u8 8) u39 39),Z6028,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2875,(R Z6848 u104 104),Z2875,Z2875⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4362 u62 62) u126 126),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u20 Z1427 20),Z5298,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2305 45),Z6274,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7183,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3528,Z7384,(R u1 Z42 1)⟩,⟨Z988,Z4957,Z988,Z988⟩,⟨Z1639,Z5604,Z1639,Z1639⟩,⟨(R u49 Z2523 49),Z6514,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u72 Z277 72),Z3763,Z7572,(R u72 Z277 72)⟩,⟨Z1167,Z5066,Z1167,Z1167⟩,⟨(R u108 Z1859 108),Z5796,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2781 u126 126),Z6758,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z501,Z4104,(R Z7706 u104 104),Z501⟩,⟨Z1345,(R (R Z5188 u62 62) u126 126),Z1345,Z1345⟩,⟨(R Z2158 u44 44),Z6078,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R Z2968 u60 60) u62 62),Z6887,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨(R u108 Z611 108),Z4514,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u29 Z1473 29),Z5443,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2324 109),Z6368,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3264,Z7229,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3589,Z7502,(R u1 Z90 1)⟩,⟨(R u20 Z1005 20),Z4984,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5656,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2558 113),Z6556,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3823,(R Z7606 u104 104),(R Z321 u8 8)⟩,⟨Z1193,Z5103,Z1193,Z1193⟩,⟨Z1943,(R (R Z5871 u62 62) u126 126),Z1943,Z1943⟩,⟨(R u103 Z2827 103),(R Z6798 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z525,Z4162,(R Z7743 u104 104),Z525⟩,⟨Z1380,Z5238,Z1380,Z1380⟩,⟨Z2215,Z6148,Z2215,Z2215⟩,⟨(R u124 Z3029 124),Z6958,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z722,Z4606,Z722,Z722⟩,⟨(R u93 Z1496 93),Z5494,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2364 109),Z6404,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3314 u126 126),(R Z7266 u104 104),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3639,Z7521,(R u65 Z128 65)⟩,⟨Z1107,Z5007,Z1107,Z1107⟩,⟨(R Z1786 u39 39),(R (R Z5703 u62 62) u126 126),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2612 113),(R Z6612 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u72 Z380 72),Z3856,Z7639,(R u72 Z380 72)⟩,⟨Z1216,Z5128,Z1216,Z1216⟩,⟨(R u103 Z2016 103),Z5992,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2852,Z6823,Z2852,Z2852⟩⟩,⟨⟨Z551,Z4213,(R Z7807 u104 104),Z551⟩,⟨Z1406,Z5262,Z1406,Z1406⟩,⟨(R u108 Z2275 108),Z6212,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z7086,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨(R u16 Z790 16),(R (R Z4730 u62 62) u126 126),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1534 93),Z5533,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6438,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3353,Z7319,Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3375,Z7326,(R u1 Z5 1)⟩,⟨(R u16 (R Z803 u8 8) 16),Z4908,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u29 Z1556 29),Z5542,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u108 Z2467 108),Z6450,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R u20 Z161 20),Z3647,Z7528,(R u20 Z161 20)⟩,⟨Z1117,Z5014,Z1117,Z1117⟩,⟨(R u103 Z1796 103),Z5718,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2617 113),(R Z6628 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z3875,(R Z7644 u104 104),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨Z1236,(R (R Z5136 u62 62) u126 126),Z1236,Z1236⟩,⟨(R (R u103 Z2025 103) u104 104),Z6006,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2858,(R Z6831 u104 104),Z2858,Z2858⟩⟩,⟨⟨Z558,Z4234,Z7833,Z558⟩,⟨Z1411,Z5268,Z1411,Z1411⟩,⟨(R u108 Z2281 108),Z6242,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z7093,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3463,(R Z7354 u104 104),(R u65 Z29 65)⟩,⟨(R Z932 u84 84),Z4927,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1594 93),(R (R Z5582 u62 62) u126 126),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2511 113),Z6488,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3716,Z7553,(R u65 Z232 65)⟩,⟨Z1142,(R (R Z5049 u62 62) u126 126),Z1142,Z1142⟩,⟨Z1837,Z5746,Z1837,Z1837⟩,⟨Z2750,Z6734,Z2750,Z2750⟩⟩,⟨⟨Z475,Z4066,Z7684,Z475⟩,⟨Z1307,(R (R Z5163 u62 62) u126 126),Z1307,Z1307⟩,⟨(R u109 Z2110 109),Z6049,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2887 u104 104),(R Z6857 u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z579,(R (R Z4414 u62 62) u126 126),Z579,Z579⟩,⟨(R u124 Z1443 124),(R (R Z5305 u62 62) u126 126),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2313 109),Z6351,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3234,Z7205,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3539,Z7489,(R u65 Z64 65)⟩,⟨(R u20 Z994 20),Z4966,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1650,Z5612,Z1650,Z1650⟩,⟨(R u49 Z2530 49),Z6526,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u72 Z286 72),Z3793,Z7578,(R u72 Z286 72)⟩,⟨Z1173,Z5072,Z1173,Z1173⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5816 u62 62) u126 126),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2786 u126 126),Z6769,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z507,Z4122,Z7719,Z507⟩,⟨Z1355,Z5217,Z1355,Z1355⟩,⟨(R u108 Z2178 108),Z6090,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u124 Z2988 124),Z6923,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4534,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1485 93),Z5459,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2330 45),Z6382,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3285 u60 60) u62 62),(R Z7240 u104 104),(R (R Z3285 u60 60) u62 62),(R (R Z3285 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3596,Z7508,(R u1 Z101 1)⟩,⟨(R u20 Z1010 20),Z4990,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1736,Z5666,Z1736,Z1736⟩,⟨(R u49 Z2578 49),Z6578,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u72 Z329 72),Z3830,Z7619,(R u72 Z329 72)⟩,⟨Z1199,Z5110,Z1199,Z1199⟩,⟨Z1957,Z5962,Z1957,Z1957⟩,⟨Z2840,Z6806,Z2840,Z2840⟩⟩,⟨⟨Z536,Z4176,Z7761,Z536⟩,⟨Z1385,(R (R Z5245 u62 62) u126 126),Z1385,Z1385⟩,⟨(R u108 Z2224 108),Z6180,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u124 Z3035 124),(R Z7010 u104 104),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z772 u80 80),Z4650,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1501 29),(R (R Z5508 u62 62) u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2386 45),Z6410,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3321,Z7307,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3385,Z7337,(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4912,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1566 29),Z5547,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2495 49),Z6458,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z176,Z3656,Z7533,Z176⟩,⟨Z1122,(R (R Z5019 u62 62) u126 126),Z1122,Z1122⟩,⟨(R u103 Z1810 103),(R (R Z5723 u62 62) u126 126),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u124 Z2659 124),Z6660,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u104 104),Z3883,Z7654,(R (R (R u72 Z405 72) u80 80) u104 104)⟩,⟨(R u72 Z1243 72),Z5141,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u103 Z2029 103),Z6014,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2865,Z6838,Z2865,Z2865⟩⟩,⟨⟨Z562,(R (R Z4248 u62 62) u126 126),Z7844,Z562⟩,⟨(R u20 Z1415 20),(R (R Z5275 u62 62) u126 126),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u108 Z2286 108),Z6250,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u124 Z3096 124),(R Z7129 u104 104),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3496,(R Z7362 u104 104),(R u65 Z34 65)⟩,⟨(R u20 Z941 20),(R (R Z4935 u62 62) u126 126),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u16 Z1618 16),Z5589,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u113 Z2515 113),Z6496,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z267,Z3733,Z7557,Z267⟩,⟨Z1146,Z5058,Z1146,Z1146⟩,⟨(R u108 Z1846 108),(R (R Z5759 u62 62) u126 126),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2763,Z6748,Z2763,Z2763⟩⟩,⟨⟨Z489,Z4078,(R Z7689 u104 104),Z489⟩,⟨Z1322,Z5174,Z1322,Z1322⟩,⟨(R u109 Z2122 109),Z6056,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2891 u104 104),Z6869,(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨(R u108 Z595 108),Z4446,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1451,Z5421,Z1451,Z1451⟩,⟨(R u109 Z2317 109),Z6355,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3245,Z7214,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3572,(R Z7493 u104 104),(R u65 Z68 65)⟩,⟨(R u20 Z998 20),Z4972,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1656 u80 80),Z5638,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2551 113),(R Z6538 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z290,Z3800,Z7586,Z290⟩,⟨Z1180,Z5093,Z1180,Z1180⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5853,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2815,Z6774,Z2815,Z2815⟩⟩,⟨⟨Z511,Z4136,Z7726,Z511⟩,⟨Z1359,Z5224,Z1359,Z1359⟩,⟨Z2189,Z6126,Z2189,Z2189⟩,⟨(R Z3020 u60 60),Z6948,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4548 u62 62) u126 126),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1489 93),Z5468,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2336 45),Z6386,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3297 124),Z7247,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3617,Z7512,(R u65 Z115 65)⟩,⟨(R u93 Z1070 93),Z4997,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1759,Z5679,Z1759,Z1759⟩,⟨(R u49 Z2589 49),Z6588,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z3847,Z7625,(R u103 (R u72 Z333 72) 103)⟩,⟨Z1203,Z5116,Z1203,Z1203⟩,⟨Z1970,Z5978,Z1970,Z1970⟩,⟨Z2844,Z6814,Z2844,Z2844⟩⟩,⟨⟨Z542,Z4194,(R Z7775 u104 104),Z542⟩,⟨Z1392,Z5249,Z1392,Z1392⟩,⟨Z2241,Z6192,Z2241,Z2241⟩,⟨Z3051,Z7039,Z3051,Z3051⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z4688 u62 62) u126 126),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u29 Z1506 29),Z5521,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6420 u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3328,Z7311,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3424,Z7343,(R u65 Z21 65)⟩,⟨(R u20 Z894 20),Z4917,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1580 93),Z5566,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2502 49),Z6470,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u72 Z185 72),Z3690,Z7538,(R u72 Z185 72)⟩,⟨Z1133,Z5028,Z1133,Z1133⟩,⟨Z1821,(R (R Z5736 u62 62) u126 126),Z1821,Z1821⟩,⟨(R Z2677 u84 84),Z6672,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u65 Z440 65),Z3889,(R Z7663 u104 104),(R u65 Z440 65)⟩,⟨(R u29 Z1255 29),(R (R Z5146 u62 62) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2047,Z6022,Z2047,Z2047⟩,⟨Z2870,Z6843,Z2870,Z2870⟩⟩,⟨⟨(R u16 Z566 16),Z4334,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u20 Z1421 20),(R (R Z5283 u62 62) u126 126),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u45 Z2299 45),(R Z6264 u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7177,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3508,(R Z7372 u104 104),(R u1 Z38 1)⟩,⟨(R Z984 u84 84),Z4954,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u16 Z1626 16),Z5599,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2519 113),(R Z6504 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3759,Z7566,(R Z273 u8 8)⟩,⟨Z1155,Z5062,Z1155,Z1155⟩,⟨(R u108 Z1853 108),Z5782,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2773,Z6754,Z2773,Z2773⟩⟩,⟨⟨Z497,Z4094,(R Z7697 u104 104),Z497⟩,⟨Z1335,Z5183,Z1335,Z1335⟩,⟨Z2153,Z6068,Z2153,Z2153⟩,⟨(R u113 Z2934 113),Z6874,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z605,Z4470,Z605,Z605⟩,⟨(R Z1460 u84 84),(R (R Z5429 u62 62) u126 126),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2321 109),Z6360,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3260,Z7222,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z87,Z3578,Z7498,Z87⟩,⟨(R u20 Z1002 20),Z4979,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5652 u62 62) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2555 113),Z6550,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z298,Z3817,Z7592,Z298⟩,⟨Z1187,Z5098,Z1187,Z1187⟩,⟨Z1936,(R (R Z5864 u62 62) u126 126),Z1936,Z1936⟩,⟨(R u103 Z2821 103),Z6793,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z518,Z4146,Z7739,Z518⟩,⟨Z1369,(R (R Z5233 u62 62) u126 126),Z1369,Z1369⟩,⟨(R Z2211 u44 44),(R Z6138 u104 104),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3024 u60 60),Z6953,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R Z719 u80 80),Z4576,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1493 93),(R (R Z5479 u62 62) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2359 109),Z6398,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u124 Z3308 124),Z7252,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3632,Z7517,(R u65 Z125 65)⟩,⟨(R u93 Z1083 93),Z5002,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1763,Z5698,Z1763,Z1763⟩,⟨(R u113 Z2603 113),(R Z6606 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3853,(R Z7635 u104 104),(R u103 Z341 103)⟩,⟨Z1210,Z5122,Z1210,Z1210⟩,⟨(R Z1974 u104 104),Z5986,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2848,Z6819,Z2848,Z2848⟩⟩,⟨⟨Z546,Z4206,(R Z7803 u104 104),Z546⟩,⟨Z1400,Z5257,Z1400,Z1400⟩,⟨(R u108 Z2272 108),(R Z6202 u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u124 Z3083 124),Z7083,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4704 u62 62) u126 126),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1529 93),Z5527,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2420 109),Z6432,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3339,Z7316,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3452,Z7348,(R u65 Z25 65)⟩,⟨Z928,Z4923,Z928,Z928⟩,⟨(R u93 Z1590 93),(R (R Z5575 u62 62) u126 126),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2507 113),Z6478,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3707,(R Z7543 u104 104),(R u1 Z207 1)⟩,⟨Z1137,Z5042,Z1137,Z1137⟩,⟨Z1828,(R (R Z5741 u62 62) u126 126),Z1828,Z1828⟩,⟨(R u113 Z2713 113),Z6684,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z455,Z4052,Z7677,Z455⟩,⟨(R u93 Z1292 93),Z5156,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2054 u8 8) u39 39),Z6032,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2877,Z6850,Z2877,Z2877⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z4364 u62 62) u126 126),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u20 Z1430 20),Z5299,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 Z2306 45),Z6278,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3211,Z7187,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3530,Z7386,(R u1 Z44 1)⟩,⟨(R u20 Z990 20),Z4961,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1641,(R (R Z5606 u62 62) u126 126),Z1641,Z1641⟩,⟨(R u49 Z2524 49),Z6516,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z281,Z3764,Z7573,Z281⟩,⟨Z1169,Z5067,Z1169,Z1169⟩,⟨Z1860,(R (R Z5800 u62 62) u126 126),Z1860,Z1860⟩,⟨(R Z2782 u126 126),Z6759,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z502,Z4108,(R Z7707 u104 104),Z502⟩,⟨Z1347,(R (R Z5192 u62 62) u126 126),Z1347,Z1347⟩,⟨(R u108 Z2164 108),Z6080,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z2970 u60 60),Z6903,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z612 u80 80),Z4516,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1474 29),Z5444,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2325 109),(R Z6370 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3272,(R Z7230 u104 104),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3591,Z7503,(R u1 Z91 1)⟩,⟨(R u20 Z1006 20),Z4985,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5657,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2574,Z6560,Z2574,Z2574⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3824,(R Z7607 u104 104),(R (R Z322 u8 8) u39 39)⟩,⟨Z1195,Z5105,Z1195,Z1195⟩,⟨Z1945,Z5954,Z1945,Z1945⟩,⟨(R u103 Z2830 103),Z6800,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z528,Z4164,(R Z7746 u104 104),Z528⟩,⟨Z1381,Z5240,Z1381,Z1381⟩,⟨(R u108 Z2217 108),Z6150,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u124 Z3030 124),Z6966,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z724,Z4608,Z724,Z724⟩,⟨(R u93 Z1497 93),(R (R Z5497 u62 62) u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2381 u126 126),Z6406,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3317,(R Z7267 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3641,Z7522,(R u65 Z129 65)⟩,⟨Z1108,Z5008,Z1108,Z1108⟩,⟨(R Z1787 u39 39),(R (R Z5707 u62 62) u126 126),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2613 113),(R Z6616 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u72 Z382 72),Z3857,Z7640,(R u72 Z382 72)⟩,⟨(R u20 Z1219 20),Z5129,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u103 Z2019 103),Z5994,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2853,Z6824,Z2853,Z2853⟩⟩,⟨⟨Z554,Z4215,(R Z7808 u104 104),Z554⟩,⟨Z1407,Z5263,Z1407,Z1407⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6214,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨(R u124 Z3087 124),(R Z7087 u104 104),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u16 Z793 16),(R (R Z4732 u62 62) u126 126),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R Z1552 u126 126),Z5535,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2424 109),Z6442,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3355,Z7320,Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3376,Z7330,(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4909,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1557 29),Z5544,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u108 Z2473 108),Z6452,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R Z163 u8 8),Z3649,Z7529,(R Z163 u8 8)⟩,⟨Z1118,Z5015,Z1118,Z1118⟩,⟨(R u103 Z1798 103),Z5719,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2628,Z6654,Z2628,Z2628⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z3880,Z7646,(R (R u72 Z402 72) u104 104)⟩,⟨(R u72 Z1237 72),Z5137,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R (R u103 Z2026 103) u104 104),Z6008,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2859,Z6833,Z2859,Z2859⟩⟩,⟨⟨Z559,Z4236,Z7835,Z559⟩,⟨Z1412,Z5271,Z1412,Z1412⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6243,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R u124 Z3093 124),Z7094,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3465,Z7356,(R u65 Z30 65)⟩,⟨(R Z933 u84 84),Z4928,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1595 93),(R (R Z5586 u62 62) u126 126),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2512 113),Z6490,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z244,Z3718,Z7554,Z244⟩,⟨Z1143,(R (R Z5052 u62 62) u126 126),Z1143,Z1143⟩,⟨(R Z1839 u44 44),(R (R Z5748 u62 62) u126 126),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R Z2755 u62 62),Z6737,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z478,Z4068,Z7686,Z478⟩,⟨Z1311,Z5164,Z1311,Z1311⟩,⟨(R u109 Z2115 109),Z6050,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2888,(R Z6858 u104 104),Z2888,Z2888⟩⟩,⟨⟨(R u16 Z582 16),Z4422,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1445,Z5306,Z1445,Z1445⟩,⟨(R u109 Z2314 109),Z6352,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3235,Z7206,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3540,Z7490,(R u65 Z65 65)⟩,⟨(R u20 Z995 20),Z4967,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1653 u80 80),Z5618,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2532 49),Z6532,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u72 Z287 72),Z3794,Z7582,(R u72 Z287 72)⟩,⟨Z1175,Z5088,Z1175,Z1175⟩,⟨(R u109 Z1905 109),(R (R Z5845 u62 62) u126 126),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2787,Z6770,Z2787,Z2787⟩⟩,⟨⟨Z508,Z4124,Z7722,Z508⟩,⟨Z1356,Z5218,Z1356,Z1356⟩,⟨Z2180,Z6100,Z2180,Z2180⟩,⟨(R Z2997 u126 126),(R Z6924 u104 104),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4536,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1486 93),(R (R Z5462 u62 62) u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2331 45),Z6383,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3289 u60 60),Z7242,(R Z3289 u60 60),(R Z3289 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3613,Z7509,(R u1 Z102 1)⟩,⟨(R u20 Z1015 20),Z4991,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1749,Z5667,Z1749,Z1749⟩,⟨(R u49 Z2579 49),Z6580,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z3842,Z7621,(R u103 (R u72 Z330 72) 103)⟩,⟨Z1200,Z5111,Z1200,Z1200⟩,⟨Z1967,Z5966,Z1967,Z1967⟩,⟨Z2841,Z6807,Z2841,Z2841⟩⟩,⟨⟨Z538,(R (R Z4182 u62 62) u126 126),(R Z7770 u104 104),Z538⟩,⟨Z1386,Z5246,Z1386,Z1386⟩,⟨Z2229,Z6182,Z2229,Z2229⟩,⟨Z3038,(R Z7011 u104 104),Z3038,Z3038⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4666 u62 62) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1502 29),Z5511,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2394 45),Z6412,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3323,Z7308,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3386,Z7338,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4914,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1567 29),(R (R Z5549 u62 62) u126 126),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2496 49),Z6460,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u72 Z178 72),Z3672,Z7534,(R u72 Z178 72)⟩,⟨Z1124,Z5020,Z1124,Z1124⟩,⟨Z1815,Z5724,Z1815,Z1815⟩,⟨Z2660,Z6664,Z2660,Z2660⟩⟩,⟨⟨Z406,Z3884,Z7659,Z406⟩,⟨(R u72 Z1247 72),Z5142,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z2041,Z6016,Z2041,Z2041⟩,⟨Z2866,Z6839,Z2866,Z2866⟩⟩,⟨⟨Z563,Z4252,Z7845,Z563⟩,⟨Z1416,Z5278,Z1416,Z1416⟩,⟨(R u124 (R u108 Z2287 108) 124),Z6254,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨(R u124 (R u108 Z3097 108) 124),Z7165,(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩⟩,⟨⟨⟨Z35,Z3501,Z7364,Z35⟩,⟨Z962,Z4936,Z962,Z962⟩,⟨(R u16 Z1623 16),Z5593,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2516 113),Z6498,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3735,Z7559,(R Z268 u8 8)⟩,⟨Z1147,Z5059,Z1147,Z1147⟩,⟨Z1847,Z5760,Z1847,Z1847⟩,⟨Z2764,Z6750,Z2764,Z2764⟩⟩,⟨⟨Z491,Z4080,Z7691,Z491⟩,⟨Z1323,(R (R Z5176 u62 62) u126 126),Z1323,Z1323⟩,⟨(R u109 Z2128 109),Z6062,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2892 u104 104),Z6870,(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨Z599,Z4450,Z599,Z599⟩,⟨(R u124 Z1452 124),Z5422,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2318 109),Z6356,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3246,Z7215,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3574,Z7495,(R u65 Z69 65)⟩,⟨(R u20 Z999 20),Z4974,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1657 u80 80),(R (R Z5645 u62 62) u126 126),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2552 113),(R Z6540 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z291,Z3811,Z7587,Z291⟩,⟨Z1181,Z5095,Z1181,Z1181⟩,⟨Z1924,(R (R Z5855 u62 62) u126 126),Z1924,Z1924⟩,⟨(R u103 Z2816 103),Z6775,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z512,Z4138,(R Z7733 u104 104),Z512⟩,⟨Z1360,Z5225,Z1360,Z1360⟩,⟨Z2204,Z6130,Z2204,Z2204⟩,⟨(R Z3021 u60 60),Z6949,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z696,Z4550,Z696,Z696⟩,⟨(R u93 Z1490 93),(R (R Z5471 u62 62) u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2338 45),Z6392,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3299,Z7248,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3618,Z7513,(R u65 Z116 65)⟩,⟨(R u93 Z1076 93),Z4998,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1760,Z5692,Z1760,Z1760⟩,⟨(R u49 Z2590 49),Z6592,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u72 Z334 72),Z3848,Z7626,(R u72 Z334 72)⟩,⟨Z1205,Z5117,Z1205,Z1205⟩,⟨(R Z1971 u104 104),Z5980,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2845,Z6816,Z2845,Z2845⟩⟩,⟨⟨Z543,Z4198,Z7782,Z543⟩,⟨Z1394,Z5253,Z1394,Z1394⟩,⟨(R u108 Z2269 108),Z6194,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u124 Z3079 124),Z7054,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u16 Z780 16),Z4694,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u29 Z1508 29),Z5522,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2411 109),Z6426,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3333,(R Z7312 u104 104),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3427,Z7344,(R u65 Z22 65)⟩,⟨Z908,(R (R Z4919 u62 62) u126 126),Z908,Z908⟩,⟨(R u93 Z1581 93),(R (R Z5570 u62 62) u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2503 49),Z6472,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3691,(R Z7540 u104 104),(R Z191 u84 84)⟩,⟨Z1134,Z5038,Z1134,Z1134⟩,⟨Z1822,Z5737,Z1822,Z1822⟩,⟨Z2681,Z6676,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z441 65),Z3891,(R Z7666 u104 104),(R u65 Z441 65)⟩,⟨(R u93 Z1281 93),Z5147,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2051 u39 39),Z6024,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2871,Z6846,Z2871,Z2871⟩⟩,⟨⟨Z567,Z4336,Z567,Z567⟩,⟨(R u20 Z1424 20),Z5294,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2302 45),Z6270,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7178,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3512,(R Z7376 u104 104),(R u1 Z39 1)⟩,⟨(R Z985 u84 84),Z4955,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1628,Z5601,Z1628,Z1628⟩,⟨(R u113 Z2521 113),Z6510,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3761,Z7567,(R u72 Z275 72)⟩,⟨Z1158,Z5063,Z1158,Z1158⟩,⟨Z1854,(R (R Z5784 u62 62) u126 126),Z1854,Z1854⟩,⟨Z2776,Z6755,Z2776,Z2776⟩⟩,⟨⟨Z498,Z4100,Z7699,Z498⟩,⟨Z1336,(R (R Z5185 u62 62) u126 126),Z1336,Z1336⟩,⟨Z2156,(R Z6070 u104 104),Z2156,Z2156⟩,⟨Z2942,Z6876,Z2942,Z2942⟩⟩,⟨⟨(R u108 Z606 108),Z4486,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u29 Z1469 29),Z5436,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2322 109),Z6362,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3261,Z7227,Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z88,Z3582,Z7500,Z88⟩,⟨(R u20 Z1003 20),Z4980,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5653,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2556 113),Z6552,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z300,Z3818,Z7596,Z300⟩,⟨Z1190,(R (R Z5100 u62 62) u126 126),Z1190,Z1190⟩,⟨Z1937,Z5865,Z1937,Z1937⟩,⟨Z2822,Z6794,Z2822,Z2822⟩⟩,⟨⟨Z519,Z4148,Z7740,Z519⟩,⟨Z1370,Z5236,Z1370,Z1370⟩,⟨(R Z2212 u44 44),(R Z6140 u104 104),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z3026 124),Z6954,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4582 u62 62) u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1494 93),Z5488,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2360 109),Z6400,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u124 Z3309 124),(R Z7257 u104 104),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3633,Z7518,(R u65 Z126 65)⟩,⟨Z1091,Z5005,Z1091,Z1091⟩,⟨Z1765,(R (R Z5700 u62 62) u126 126),Z1765,Z1765⟩,⟨(R u113 Z2604 113),(R Z6608 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3854,Z7637,(R u103 Z344 103)⟩,⟨(R u20 Z1212 20),(R (R Z5125 u62 62) u126 126),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1975,Z5988,Z1975,Z1975⟩,⟨Z2850,Z6820,Z2850,Z2850⟩⟩,⟨⟨Z547,Z4210,(R Z7804 u104 104),Z547⟩,⟨Z1402,Z5258,Z1402,Z1402⟩,⟨(R u108 Z2273 108),(R Z6204 u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u124 (R u108 Z3084 108) 124),Z7084,(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4714 u62 62) u126 126),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1531 93),(R (R Z5530 u62 62) u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2421 109),Z6434,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3351,Z7317,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3454,Z7349,(R u65 Z26 65)⟩,⟨Z929,Z4924,Z929,Z929⟩,⟨(R u93 Z1591 93),Z5577,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2508 113),Z6480,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3708,(R Z7544 u104 104),(R u65 Z221 65)⟩,⟨Z1138,Z5043,Z1138,Z1138⟩,⟨Z1830,Z5742,Z1830,Z1830⟩,⟨(R u113 Z2720 113),Z6688,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z459,Z4054,Z7678,Z459⟩,⟨(R u93 Z1293 93),Z5158,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2055 u8 8) u39 39),Z6034,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2879,Z6851,Z2879,Z2879⟩⟩,⟨⟨Z573,Z4378,Z573,Z573⟩,⟨(R Z1436 u60 60),(R (R Z5301 u62 62) u126 126),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u45 Z2308 45),Z6286,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3216,Z7202,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3533,Z7387,(R u1 Z45 1)⟩,⟨(R u20 Z991 20),Z4962,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1643,Z5607,Z1643,Z1643⟩,⟨(R u49 Z2525 49),Z6520,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z282,Z3765,Z7575,Z282⟩,⟨Z1170,Z5068,Z1170,Z1170⟩,⟨(R u108 Z1864 108),(R (R Z5805 u62 62) u126 126),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2783,Z6763,Z2783,Z2783⟩⟩,⟨⟨Z503,(R (R Z4114 u62 62) u126 126),(R Z7708 u104 104),Z503⟩,⟨Z1348,Z5208,Z1348,Z1348⟩,⟨Z2171,Z6082,Z2171,Z2171⟩,⟨(R u124 Z2975 124),Z6918,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4518,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1477 29),Z5449,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2326 109),(R Z6372 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3273,Z7232,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3593,(R Z7504 u104 104),(R u1 Z92 1)⟩,⟨(R u20 Z1007 20),Z4986,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1712,Z5658,Z1712,Z1712⟩,⟨Z2575,Z6564,Z2575,Z2575⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3825,(R Z7608 u104 104),(R (R Z323 u8 8) u39 39)⟩,⟨Z1196,Z5106,Z1196,Z1196⟩,⟨Z1946,Z5956,Z1946,Z1946⟩,⟨(R u103 Z2832 103),Z6801,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z531,Z4168,(R Z7747 u104 104),Z531⟩,⟨Z1382,Z5241,Z1382,Z1382⟩,⟨(R u108 Z2219 108),Z6152,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u124 Z3031 124),Z6970,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4614 u62 62) u126 126),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1498 93),Z5499,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2382,Z6407,Z2382,Z2382⟩,⟨Z3318,Z7278,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3642,(R Z7523 u104 104),(R u65 Z130 65)⟩,⟨Z1111,(R (R Z5010 u62 62) u126 126),Z1111,Z1111⟩,⟨(R Z1788 u39 39),Z5708,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2614 113),(R Z6618 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u72 Z385 72),Z3861,Z7641,(R u72 Z385 72)⟩,⟨Z1229,Z5131,Z1229,Z1229⟩,⟨(R u103 Z2021 103),Z5996,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2854,Z6828,Z2854,Z2854⟩⟩,⟨⟨Z555,Z4216,(R Z7810 u104 104),Z555⟩,⟨Z1408,Z5264,Z1408,Z1408⟩,⟨(R u108 Z2277 108),Z6218,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u124 (R u108 Z3088 108) 124),Z7089,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨(R u16 Z796 16),Z4904,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1553,Z5536,Z1553,Z1553⟩,⟨Z2435,Z6444,Z2435,Z2435⟩,⟨Z3359,Z7321,Z3359,Z3359⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34813 ok34813)
