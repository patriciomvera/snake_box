import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s29272 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918841537910636588) (lf 57349) (lf 57349)) (node (lf 1400875) (lf 9298167906335885885470) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898083468) (lf 8265105215404137693238) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980549861) (lf 1130517868833275972) (lf 16980549861) (lf 16980549861))) (node (node (lf 1122313) (lf 116559171977288) (lf 1122313) (lf 1122313)) (node (lf 31339638579221) (lf 131956429095008) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510256201) (lf 1144037459110920264) (lf 6510256201) (lf 6510256201)) (node (lf 3195139) (lf 666609713886167052) (lf 3195139) (lf 3195139))) (node (node (lf 954848892909928580) (lf 9371720694350722990108) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 94905178124558540946620442) (lf 7084360467899201519662) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 794705) (lf 1130511267736879112) (lf 794705) (lf 794705)) (node (lf 3391803) (lf 936830091722620948) (lf 3391803) (lf 3391803))) (node (node (lf 14966841503) (lf 963862689837924382) (lf 14966841503) (lf 14966841503)) (node (lf 12953559225) (lf 7896071253637961613364) (lf 12953559225) (lf 12953559225)) (node (lf 1925227) (lf 85222217875478) (lf 1925227) (lf 1925227)) (node (lf 774708756574732316) (lf 7674737338654227218470) (lf 774708756574732316) (lf 774708756574732316)))) (node (node (node (lf 1335435) (lf 107214061240366) (lf 1335435) (lf 1335435)) (node (lf 90671650296583557193433100) (lf 918829992770109486) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 16174948557) (lf 1144019866924679232) (lf 16174948557) (lf 16174948557)) (node (lf 16577880247) (lf 1071986464089030764) (lf 16577880247) (lf 16577880247))) (node (node (lf 11610988683) (lf 123156241842254) (lf 11610988683) (lf 11610988683)) (node (lf 6936804533563976614036) (lf 7822230229749414133804) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2056415) (lf 9371954907919625748556) (lf 2056415) (lf 2056415)) (node (lf 3211535) (lf 7305793435686459179020) (lf 3211535) (lf 3211535))) (node (node (lf 118208171532435) (lf 819740898920677404) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548349) (lf 9371765740242601426990) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 137998104920076) (lf 1990887) (lf 1990887)) (node (lf 3260743) (lf 7231862349700968775702) (lf 3260743) (lf 3260743))) (node (node (lf 1400995) (lf 1080959578684112926) (lf 1400995) (lf 1400995)) (node (lf 1026937276964839618) (lf 9371864822732938641460) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 139104396091621) (lf 936838892849070116) (lf 139104396091621) (lf 139104396091621)) (node (lf 92369916772382) (lf 7305793459875714990136) (lf 92369916772382) (lf 92369916772382)))) (node (node (node (lf 10000343173) (lf 918833290969448500) (lf 10000343173) (lf 10000343173)) (node (lf 61026184060943) (lf 1008906383364194358) (lf 61026184060943) (lf 61026184060943)) (node (lf 64327135043605) (lf 9298113881832055013440) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007225) (lf 6789077433839769534472) (lf 2007225) (lf 2007225))) (node (node (lf 9961593105864873598982) (lf 1144037461594194016) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 93696104730989123407757334) (lf 9371810775139363586092) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389369933) (lf 8265105231896812109908) (lf 8389369933) (lf 8389369933)) (node (lf 3195173) (lf 7305649321597894688782) (lf 3195173) (lf 3195173))) (node (node (lf 466967) (lf 1144000075715379228) (lf 466967) (lf 466967)) (node (lf 12685058205) (lf 7822338317239982850094) (lf 12685058205) (lf 12685058205)) (node (lf 1876165) (lf 85221681004558) (lf 1876165) (lf 1876165)) (node (lf 3514795) (lf 8707754997987748134934) (lf 3514795) (lf 3514795))) (node (node (lf 6641602578041397330052) (lf 9371765731446508404766) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 40136939708425) (lf 1135039059573309492) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438094895) (lf 1130517866820010022) (lf 69826438094895) (lf 69826438094895)) (lf 1134996726899245086))) (node (node (node (lf 2617368583) (lf 1135007172595253302) (lf 2617368583) (lf 2617368583)) (node (lf 35737416622125) (lf 139649252048968) (lf 35737416622125) (lf 35737416622125)) (node (lf 65426780905495) (lf 116553870327880) (lf 65426780905495) (lf 65426780905495)) (node (lf 9335178535360133824700) (lf 9002839845076273135624) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10134659219) (lf 963862689703706652) (lf 10134659219) (lf 10134659219)) (node (lf 3825655861) (lf 131952938696748) (lf 3825655861) (lf 3825655861)) (node (lf 8523620447) (lf 9372081019704308629600) (lf 8523620447) (lf 8523620447)) (node (lf 3211569) (lf 7674521155976508391444) (lf 3211569) (lf 3211569))) (node (node (lf 85837127663780156267462668) (lf 1080981568782778396) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8523341855) (lf 1080987067548958766) (lf 8523341855) (lf 8523341855)) (node (lf 2023655) (lf 747682760227078164) (lf 2023655) (lf 2023655)) (node (lf 3219847) (lf 9076680879959936892964) (lf 3219847) (lf 3219847))) (node (node (lf 127005338427527) (lf 1080976071358775326) (lf 127005338427527) (lf 127005338427527)) (node (lf 59928820162573) (lf 1144014369366540342) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507192107217) (lf 138004682096688) (lf 132507192107217) (lf 132507192107217)) (lf 117660831776854)))) (node (node (node (node (lf 90119) (lf 963864889196724268) (lf 90119) (lf 90119)) (node (lf 15772000427) (lf 9372080983420424912926) (lf 15772000427) (lf 15772000427)) (node (lf 61028197523471) (lf 1080987068085829686) (lf 61028197523471) (lf 61028197523471)) (node (lf 16443547829) (lf 1107993270875504708) (lf 16443547829) (lf 16443547829))) (node (node (lf 92368171745412) (lf 16107462728) (lf 92368171745412) (lf 92368171745412)) (node (lf 64324987297813) (lf 139654084231294) (lf 64324987297813) (lf 64324987297813)) (node (lf 778333) (lf 1008918473160114252) (lf 778333) (lf 778333)) (node (lf 3482023) (lf 6125057699778824273932) (lf 3482023) (lf 3482023))) (node (node (lf 954862087519248516) (lf 783712102304301084) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1548443) (lf 8264952088618760306734) (lf 1548443) (lf 1548443)) (node (lf 843877) (lf 1062934733338279944) (lf 843877) (lf 843877)) (node (lf 3375425) (lf 7231952420594004721684) (lf 3375425) (lf 3375425))) (node (node (lf 1581215) (lf 6641602572536254922782) (lf 1581215) (lf 1581215)) (node (lf 1614019) (lf 9371810779537410097204) (lf 1614019) (lf 1614019)) (node (lf 15906726059) (lf 891797948437413910) (lf 15906726059) (lf 15906726059)) (node (lf 819744752848519196) (lf 936849882931986480) (lf 819744752848519196) (lf 819744752848519196)))) (node (node (node (lf 1089541) (lf 107214061289518) (lf 1089541) (lf 1089541)) (node (lf 130303739076749) (lf 1008901985317683246) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430150867) (lf 1080976073640476736) (lf 14430150867) (lf 14430150867)) (node (lf 16577781975) (lf 5534653800828964536328) (lf 16577781975) (lf 16577781975))) (node (node (lf 13758603405) (lf 131955623747668) (lf 13758603405) (lf 13758603405)) (node (lf 9002857884217955877012) (lf 9371756731943835041836) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728667) (lf 963886874261880910) (lf 1728667) (lf 1728667)) (node (lf 3391773) (lf 8707800028486463782924) (lf 3391773) (lf 3391773))) (node (node (lf 118209782210711) (lf 9371765730346996776988) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389140541) (lf 8265006131814288850990) (lf 8389140541) (lf 8389140541)) (node (lf 1925315) (lf 936833944040112140) (lf 1925315) (lf 1925315)) (node (lf 3391821) (lf 747680004737122326) (lf 3391821) (lf 3391821))) (node (node (lf 10773132750418740527108) (lf 810734799177547806) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8412670172895966150788) (lf 131953475567668) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 139104396091565) (lf 1071946881670430756) (lf 139104396091565) (lf 139104396091565)) (node (lf 783715955963707422) (lf 7674737348549831868472) (lf 783715955963707422) (lf 783715955963707422)))) (node (node (node (lf 11074117765) (lf 1008905283517022260) (lf 11074117765) (lf 11074117765)) (node (lf 91276186993368266130636814) (lf 963875884648546368) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 134705007206597) (lf 9298122889031309770816) (lf 134705007206597) (lf 134705007206597)) (node (lf 2072827) (lf 8781325793804024987656) (lf 2072827) (lf 2072827))) (node (node (lf 783713206178758790) (lf 1144052856904466556) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 100617327796375) (lf 963864884029227052) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101305037) (lf 1080987070099095636) (lf 15101305037) (lf 15101305037)) (node (lf 3162407) (lf 7674593210272011567118) (lf 3162407) (lf 3162407))) (node (node (lf 466953) (lf 1080976071224557596) (lf 466953) (lf 466953)) (node (lf 16980091037) (lf 963865983540903982) (lf 16980091037) (lf 16980091037)) (node (lf 15906676901) (lf 891797947900542990) (lf 15906676901) (lf 15906676901)) (node (lf 3309933) (lf 7674593222366639472676) (lf 3309933) (lf 3309933))) (node (node (lf 8412526040113556504708) (lf 8265006123018195828766) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436416069) (lf 7896071254737473241142) (lf 5436416069) (lf 5436416069)) (node (lf 140203907735783) (lf 101165472088112) (lf 140203907735783) (lf 140203907735783)) (lf 95668786282531))) (node (node (node (lf 4765048839) (lf 954868685058244672) (lf 4765048839) (lf 4765048839)) (node (lf 167130062790700) (lf 1135019267558703180) (lf 167130062790700) (lf 167130062790700)) (node (lf 135804116066455) (lf 139646433083464) (lf 135804116066455) (lf 135804116066455)) (node (lf 1148555360443678942) (lf 8781532959386884407304) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 7748434236364146507923) (lf 1144006674798854172) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115288719541) (lf 9298113870836938735660) (lf 106115288719541) (lf 106115288719541)) (node (lf 6376054815) (lf 698136016694919176) (lf 6376054815) (lf 6376054815)) (node (lf 3326257) (lf 738671705970737172) (lf 3326257) (lf 3326257))) (node (node (lf 14832345229) (lf 9371954881531346681884) (lf 14832345229) (lf 14832345229)) (node (lf 17114341567) (lf 1144046258425413678) (lf 17114341567) (lf 17114341567)) (node (lf 16040911047) (lf 828743703551475732) (lf 16040911047) (lf 16040911047)) (node (lf 3441021) (lf 9002902910864219226148) (lf 3441021) (lf 3441021))) (node (node (lf 8486322021408760414342) (lf 1008893184392675358) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100344827939109294114947084) (lf 9298077847537477845046) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7986913395) (lf 1130511270958104632) (lf 7986913395) (lf 7986913395)) (lf 16107724968)))) (node (node (node (node (lf 1204357) (lf 1135001675037114412) (lf 1204357) (lf 1204357)) (node (lf 26941055131685) (lf 94569274916908) (lf 26941055131685) (lf 26941055131685)) (node (lf 100949364644899552838074382) (lf 1144046258962284598) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104664330421) (lf 1071965573368102982) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7453250302387237781643) (lf 139648916504648) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93091568007182266614972436) (lf 783720898397323308) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 104576584825608356753915930) (lf 1080980472492359756) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3227913) (lf 7674584201973245181964) (lf 3227913) (lf 3227913))) (node (node (lf 3691241495) (lf 1080959578549895196) (lf 3691241495) (lf 3691241495)) (node (lf 1564827) (lf 7084369475098456277038) (lf 1564827) (lf 1564827)) (node (lf 843811) (lf 1107970729612066824) (lf 843811) (lf 843811)) (node (lf 3178821) (lf 9076626827968315326484) (lf 3178821) (lf 3178821))) (node (node (lf 1843357) (lf 8264916051025648255006) (lf 1843357) (lf 1843357)) (node (lf 1613893) (lf 131953475518516) (lf 1613893) (lf 1613893)) (node (lf 68726792233005) (lf 1071941933532561430) (lf 68726792233005) (lf 68726792233005)) (node (lf 918823944650850332) (lf 891820483057057840) (lf 918823944650850332) (lf 918823944650850332)))) (node (node (node (lf 4630585349) (lf 131953073610798) (lf 4630585349) (lf 4630585349)) (node (lf 1062952877763674252) (lf 954862088324022324) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14430134419) (lf 963875879145553984) (lf 14430134419) (lf 14430134419)) (node (lf 140204310421687) (lf 666607514862911496) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 7527046286980775231620) (lf 131955758227542) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 65424767508519) (lf 1080963977670213676) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810525) (lf 131955757334606) (lf 1810525) (lf 1810525)) (node (lf 3522845) (lf 6051207674188580175886) (lf 3522845) (lf 3522845))) (node (node (lf 963870386419851410) (lf 8265006121918684200988) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4094009373) (lf 95662746697774) (lf 4094009373) (lf 4094009373)) (node (lf 8929278100447367282850) (lf 1107970729880502284) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457359) (lf 828744798566744086) (lf 3457359) (lf 3457359))) (node (node (lf 99517413531813) (lf 9297969747952281223198) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217785703672605851654) (lf 1080980470881746996) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 139104127393965) (lf 137999849750566) (lf 139104127393965) (lf 139104127393965)) (node (lf 86866250719262) (lf 7674737355146901635140) (lf 86866250719262) (lf 86866250719262)))) (node (node (node (lf 13221798021) (lf 864791194952532022) (lf 13221798021) (lf 13221798021)) (node (lf 131403384971431) (lf 1144019869743693888) (lf 131403384971431) (lf 131403384971431)) (node (lf 1098999269653364884) (lf 9371954901322555981888) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2072701) (lf 882780298319101960) (lf 2072701) (lf 2072701))) (node (node (lf 1171593) (lf 1080950782456741916) (lf 1171593) (lf 1171593)) (node (lf 7010591510958326464662) (lf 918828887218683948) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980353237) (lf 9372081013107238862932) (lf 16980353237) (lf 16980353237)) (node (lf 3309863) (lf 7305793436785970806798) (lf 3309863) (lf 3309863))) (node (node (lf 253979) (lf 963856087936253980) (lf 253979) (lf 253979)) (node (lf 4362592303) (lf 8265096203806836424750) (lf 4362592303) (lf 4362592303)) (node (lf 1892455) (lf 1062934733740933134) (lf 1892455) (lf 1892455)) (node (lf 3482023) (lf 1062939679261065252) (lf 3482023) (lf 3482023))) (node (node (lf 10847144912192639614982) (lf 954849988058873886) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5302231115) (lf 9371810780636921724982) (lf 5302231115) (lf 5302231115)) (node (lf 140203773452463) (lf 138001863180336) (lf 140203773452463) (lf 140203773452463)) (lf 107214464679988))) (node (node (node (lf 13355786375) (lf 131954483134528) (lf 13355786375) (lf 13355786375)) (node (lf 12148170899) (lf 138549740404814) (lf 12148170899) (lf 12148170899)) (node (lf 1108003719927611542) (lf 1135023662652096584) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9408965512754617893054) (lf 8707754990291166740488) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 5704491029) (lf 7084324429206577840156) (lf 5704491029) (lf 5704491029)) (node (lf 12416639145) (lf 9298122878036193493036) (lf 12416639145) (lf 12416639145)) (node (lf 15101321431) (lf 738675560167014408) (lf 15101321431) (lf 15101321431)) (node (lf 3506485) (lf 7674584206371291693076) (lf 3506485) (lf 3506485))) (node (node (lf 10551960965571011592206) (lf 774711505488019486) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12819226783) (lf 7822239241346715402292) (lf 12819226783) (lf 12819226783)) (node (lf 15503777959) (lf 936833944576983060) (lf 15503777959) (lf 15503777959)) (node (lf 3383707) (lf 9076734923155465437220) (lf 3383707) (lf 3383707))) (node (node (lf 11342766245) (lf 8265096195010743402526) (lf 11342766245) (lf 11342766245)) (node (lf 130306155323589) (lf 1008906378532208694) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224480056519836713138) (lf 1062950677531951160) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 139651064332414)))) (node (node (node (node (lf 1204359) (lf 819750794189783086) (lf 1204359) (lf 1204359)) (node (lf 26941055082509) (lf 1144008874627416108) (lf 26941055082509) (lf 26941055082509)) (node (lf 1513254010252525640) (lf 963875879145504832) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 13798732086116386390102) (lf 1062963871671484496) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 24740957888517) (lf 131955087138892) (lf 24740957888517) (lf 24740957888517)) (node (lf 134702591025317) (lf 9297942734051098345516) (lf 134702591025317) (lf 134702591025317)) (node (lf 2056413) (lf 1080981572004003916) (lf 2056413) (lf 2056413)) (node (lf 3195149) (lf 891789696731316236) (lf 3195149) (lf 3195149))) (node (node (lf 47830836371475) (lf 7896017197248293535772) (lf 47830836371475) (lf 47830836371475)) (node (lf 2056371) (lf 7896026214343152943150) (lf 2056371) (lf 2056371)) (node (lf 1990885) (lf 738675560435449868) (lf 1990885) (lf 1990885)) (node (lf 3342661) (lf 7674737328758622568468) (lf 3342661) (lf 3342661))) (node (node (lf 303139) (lf 783713201413275678) (lf 303139) (lf 303139)) (node (lf 97926681115941660810297348) (lf 7896125296833490157620) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132507057873101) (lf 828752501791981604) (lf 132507057873101) (lf 132507057873101)) (node (lf 1008895937198424092) (lf 1062958370958917680) (lf 1008895937198424092) (lf 1008895937198424092)))) (node (node (node (lf 2483200005) (lf 819754099167117364) (lf 2483200005) (lf 2483200005)) (node (lf 26941189349391) (lf 1144013272673927220) (lf 26941189349391) (lf 26941189349391)) (node (lf 64327135158341) (lf 1144019866924728384) (lf 64327135158341) (lf 64327135158341)) (node (lf 9372058511608756486326) (lf 7674512142180183867400) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 9961448981879698046982) (lf 1144031966183538774) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 93694038668630720082395158) (lf 7896071249239915102252) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510321693) (lf 1144037459110920270) (lf 6510321693) (lf 6510321693)) (node (lf 3473695) (lf 6125057700878335901710) (lf 3473695) (lf 3473695))) (node (node (lf 1543675913) (lf 954848888547246108) (lf 1543675913) (lf 1543675913)) (node (lf 12953559213) (lf 131953072865326) (lf 12953559213) (lf 12953559213)) (node (lf 7852564517) (lf 1130485979371716622) (lf 7852564517) (lf 7852564517)) (node (lf 3359067) (lf 7674674279463350894614) (lf 3359067) (lf 3359067))) (node (node (lf 125906229469349) (lf 819741998834958366) (lf 125906229469349) (lf 125906229469349)) (node (lf 126457193447558) (lf 9298122882434240004148) (lf 126457193447558) (lf 126457193447558)) (node (lf 9298240007368015970476) (lf 1130511269750145062) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 954852741804097566) (lf 8707800059272789360708) (lf 954852741804097566) (lf 954852741804097566)))) (node (node (node (lf 1543577607) (lf 954863187500105782) (lf 1543577607) (lf 1543577607)) (node (lf 1071961176664260774) (lf 117659019165768) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1761367) (lf 954875276826345544) (lf 1761367) (lf 1761367)) (node (lf 1139548161054703836) (lf 7305739390291907379208) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1712269) (lf 810740302372831260) (lf 1712269) (lf 1712269)) (node (lf 9076653869361651826838) (lf 9298077842039919706156) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980353181) (lf 1144046261109768278) (lf 16980353181) (lf 16980353181)) (node (lf 3359023) (lf 6124994653782087483412) (lf 3359023) (lf 3359023))) (node (node (lf 1269899) (lf 8265096193911231774748) (lf 1269899) (lf 1269899)) (node (lf 4228309023) (lf 8265105211006091182126) (lf 4228309023) (lf 4228309023)) (node (lf 7986798663) (lf 698140415546802196) (lf 7986798663) (lf 7986798663)) (node (lf 3309943) (lf 7674674287159932289060) (lf 3309943) (lf 3309943))) (node (node (lf 127005338443943) (lf 1134993975838048286) (lf 127005338443943) (lf 127005338443943)) (node (lf 1053954476615417994) (lf 963870381587365942) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1144046262788374702) (lf 114359611818032) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 11275624520))) (node (node (node (lf 11208417415) (lf 1144021520621748288) (lf 11208417415) (lf 11208417415)) (node (lf 16308920467) (lf 1008923975550238806) (lf 16308920467) (lf 16308920467)) (node (lf 712789) (lf 1135024762163740744) (lf 712789) (lf 712789)) (node (lf 8389402689) (lf 6051171644292049518604) (lf 8389402689) (lf 8389402689))) (node (node (lf 117110136283283) (lf 7895981168451274506268) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953526441) (lf 9371954890327439704108) (lf 12953526441) (lf 12953526441)) (node (lf 14967038111) (lf 137997836484616) (lf 14967038111) (lf 14967038111)) (node (lf 3506487) (lf 7231871355800711905300) (lf 3506487) (lf 3506487))) (node (node (lf 10671546511) (lf 92369580523550) (lf 10671546511) (lf 10671546511)) (node (lf 4362575921) (lf 9297978767246163886132) (lf 4362575921) (lf 4362575921)) (node (lf 1974501) (lf 1098963531162615828) (lf 1974501) (lf 1974501)) (node (lf 3342721) (lf 7231952430489609371686) (lf 3342721) (lf 3342721))) (node (node (lf 12416524453) (lf 1080981568916996126) (lf 12416524453) (lf 12416524453)) (node (lf 8117504253868195217548) (lf 7896161326730020814902) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16443662549) (lf 1107986673805738040) (lf 16443662549) (lf 16443662549)) (lf 819749701120606252))))) (node (node (node (node (node (lf 90117) (lf 94568939372588) (lf 90117) (lf 90117)) (node (lf 3154485291) (lf 9371954882630858309662) (lf 3154485291) (lf 3154485291)) (node (lf 61028331806791) (lf 1080981570527608886) (lf 61028331806791) (lf 61028331806791)) (node (lf 16980549845) (lf 1062957274601717828) (lf 16980549845) (lf 16980549845))) (node (node (lf 1188989884648439812) (lf 116561319460936) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 64324987412517) (lf 1135030262674980960) (lf 64324987412517) (lf 64324987412517)) (node (lf 794709) (lf 138554572243016) (lf 794709) (lf 794709)) (node (lf 3219847) (lf 7231790286609372577804) (lf 3219847) (lf 3219847))) (node (node (lf 954862087519248530) (lf 6715398554930970476572) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1564861) (lf 810743595270570030) (lf 1564861) (lf 1564861)) (node (lf 15101321425) (lf 891797947497889800) (lf 15101321425) (lf 15101321425)) (node (lf 3473723) (lf 1062930883168043028) (lf 3473723) (lf 3473723))) (node (node (lf 8191210140077751713934) (lf 1008898686111711262) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115624304824) (lf 8265006135112823734324) (lf 106115624304824) (lf 106115624304824)) (node (lf 7449976939) (lf 137998776008726) (lf 7449976939) (lf 7449976939)) (node (lf 783715955829489692) (lf 8781587019075087368230) (lf 783715955829489692) (lf 783715955829489692)))) (node (node (node (lf 1335443) (lf 918829992434565166) (lf 1335443) (lf 1335443)) (node (lf 90673421238059478307651620) (lf 95668786544686) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16175079633) (lf 7822338327135587500096) (lf 16175079633) (lf 16175079633)) (node (lf 17114783975) (lf 1099009161364930670) (lf 17114783975) (lf 17114783975))) (node (node (lf 13758472331) (lf 963886879429279828) (lf 13758472331) (lf 13758472331)) (node (lf 9002857885867424759972) (lf 8264952087519248678956) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1826971) (lf 1135039061183922252) (lf 1826971) (lf 1826971)) (node (lf 3244303) (lf 7674728317161321299980) (lf 3244303) (lf 3244303))) (node (node (lf 118209782145171) (lf 7896026204447548293148) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362575925) (lf 864786790799114286) (lf 4362575925) (lf 4362575925)) (node (lf 1892547) (lf 828747552983023628) (lf 1892547) (lf 1892547)) (node (lf 3293511) (lf 7305649325995941199894) (lf 3293511) (lf 3293511))) (node (node (lf 1466531) (lf 9297942726354516951070) (lf 1466531) (lf 1466531)) (node (lf 954875284410613892) (lf 954862082686828596) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 132507057823949) (lf 1130517866685792292) (lf 132507057823949) (lf 132507057823949)) (node (lf 107213659291678) (lf 7674728341350577111096) (lf 107213659291678) (lf 107213659291678)))) (node (node (node (lf 11074084997) (lf 98966985883700) (lf 11074084997) (lf 11074084997)) (node (lf 25841409253391) (lf 131953610522678) (lf 25841409253391) (lf 25841409253391)) (node (lf 134704470319301) (lf 9371900858127027437632) (lf 134704470319301) (lf 134704470319301)) (node (lf 16510779576) (lf 7231799291609604079624) (lf 16510779576) (lf 16510779576))) (node (node (lf 11745222795) (lf 138554572562556) (lf 11745222795) (lf 11745222795)) (node (lf 101717107859607) (lf 918828887084433452) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241755165) (lf 1080981572540874836) (lf 6241755165) (lf 6241755165)) (node (lf 3227941) (lf 7674584203072756809742) (lf 3227941) (lf 3227941))) (node (node (lf 3825377289) (lf 7822338307344378200092) (lf 3825377289) (lf 3825377289)) (node (lf 16980091061) (lf 7896125293534955274286) (lf 16980091061) (lf 16980091061)) (node (lf 1876133) (lf 137998239137806) (lf 1876133) (lf 1876133)) (node (lf 3195235) (lf 6789149506826970382372) (lf 3195235) (lf 3195235))) (node (node (lf 8412526040113757855906) (lf 864777994706092062) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 5436416071) (lf 1144046258828066868) (lf 5436416071) (lf 5436416071)) (node (lf 13503516619794991923246) (lf 1062940781927301158) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 1144003926154002462))) (node (node (node (lf 4764852231) (lf 1144014371850010678) (lf 4764852231) (lf 4764852231)) (node (lf 1369129474381430828) (lf 954875282463555660) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 135804116164807) (lf 117653516173384) (lf 135804116164807) (lf 135804116164807)) (node (lf 2089087) (lf 7305793433487435923464) (lf 2089087) (lf 2089087))) (node (node (lf 12013707411) (lf 1008898685977493532) (lf 12013707411) (lf 12013707411)) (node (lf 4362543159) (lf 1144008871808450604) (lf 4362543159) (lf 4362543159)) (node (lf 6510338079) (lf 1144052859924365436) (lf 6510338079) (lf 6510338079)) (node (lf 3244337) (lf 8707538824106122330132) (lf 3244337) (lf 3244337))) (node (node (lf 10537312397) (lf 9298122869240100470812) (lf 10537312397) (lf 10537312397)) (node (lf 12953575607) (lf 9298167915131978907694) (lf 12953575607) (lf 12953575607)) (node (lf 1892551) (lf 1130494775867523092) (lf 1892551) (lf 1892551)) (node (lf 3375485) (lf 7674737337554715590692) (lf 3375485) (lf 3375485))) (node (node (lf 6715398561535624495238) (lf 9298077834343338311710) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 59928551661581) (lf 7896125297933001785398) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194321) (lf 134150821412912) (lf 16175194321) (lf 16175194321)) (lf 123156577935456)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008900885470511148) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745452171) (lf 783720904437121068) (lf 11745452171) (lf 11745452171)) (node (lf 100949364644900102929465414) (lf 9298167919530025418806) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16443416757) (lf 936857584546742342) (lf 16443416757) (lf 16443416757))) (node (node (lf 1006739467) (lf 16107724872) (lf 1006739467) (lf 1006739467)) (node (lf 93089501971846011145191444) (lf 1144052855092527228) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1007709) (lf 131955086180428) (lf 1007709) (lf 1007709)) (node (lf 3514795) (lf 738667307924226060) (lf 3514795) (lf 3514795))) (node (node (lf 1237015) (lf 7822203199355556839452) (lf 1237015) (lf 1237015)) (node (lf 2056381) (lf 1080962878292787246) (lf 2056381) (lf 2056381)) (node (lf 876645) (lf 1071941932593037320) (lf 876645) (lf 876645)) (node (lf 3408193) (lf 7305739396888977145876) (lf 3408193) (lf 3408193))) (node (node (lf 1843359) (lf 7527046288075924013086) (lf 1843359) (lf 1843359)) (node (lf 1630403) (lf 918833285130944564) (lf 1630403) (lf 1630403)) (node (lf 16040943819) (lf 936833944711200790) (lf 16040943819) (lf 16040943819)) (node (lf 864780749122306076) (lf 1062950674377408560) (lf 864780749122306076) (lf 864780749122306076)))) (node (node (node (lf 872488965) (lf 954858789453594670) (lf 872488965) (lf 872488965)) (node (lf 846771849111306380) (lf 131953073651758) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16309199059) (lf 9298077853035035983936) (lf 16309199059) (lf 16309199059)) (node (lf 16577781943) (lf 7231763262812585050120) (lf 16577781943) (lf 16577781943))) (node (node (lf 13758734477) (lf 1135023665269669972) (lf 13758734477) (lf 13758734477)) (node (lf 9002857885867424645268) (lf 819749695013699628) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056395) (lf 131955623100494) (lf 2056395) (lf 2056395)) (node (lf 3440925) (lf 8781713105571002810380) (lf 3440925) (lf 3440925))) (node (node (lf 118209782145159) (lf 864776895194464284) (lf 118209782145159) (lf 118209782145159)) (node (lf 4094074925) (lf 1080969475362652206) (lf 4094074925) (lf 4094074925)) (node (lf 1925283) (lf 1062934733606715404) (lf 1925283) (lf 1925283)) (node (lf 3457357) (lf 7231871356900223533078) (lf 3457357) (lf 3457357))) (node (node (lf 10773348923200854310916) (lf 7822230222052832739358) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1630279) (lf 1144013269854961716) (lf 1630279) (lf 1630279)) (node (lf 132507057627309) (lf 1098968479434702884) (lf 132507057627309) (lf 132507057627309)) (node (lf 810737553727979550) (lf 8707755016679445807160) (lf 810737553727979550) (lf 810737553727979550)))) (node (node (node (lf 13221601413) (lf 131953476263988) (lf 13221601413) (lf 13221601413)) (node (lf 91277957943850287122169894) (lf 1008911880922333248) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 134704470204565) (lf 9371909865326282195008) (lf 134704470204565) (lf 134704470204565)) (node (lf 2089211) (lf 7674584199774221926408) (lf 2089211) (lf 2089211))) (node (node (lf 9597722761) (lf 756691609286066204) (lf 9597722761) (lf 9597722761)) (node (lf 135801968418967) (lf 1008900880974020652) (lf 135801968418967) (lf 135801968418967)) (node (lf 16980386013) (lf 9371954912317672259668) (lf 16980386013) (lf 16980386013)) (node (lf 3211559) (lf 828740400520232974) (lf 3211559) (lf 3211559))) (node (node (lf 1261038683465875464) (lf 9298077833243826683932) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 9298023808193998979228) (lf 1008901980485697582) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16443547845) (lf 1130512367651176462) (lf 16443547845) (lf 16443547845)) (node (lf 3342701) (lf 828752495148138532) (lf 3342701) (lf 3342701))) (node (node (lf 1368103) (lf 1080969474288910366) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 8265006136212335362102) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507192058031) (lf 101163324604464) (lf 132507192058031) (lf 132507192058031)) (lf 95668787241006))) (node (node (node (lf 9597689991) (lf 963875884313002048) (lf 9597689991) (lf 9597689991)) (node (lf 1466419) (lf 117659019165774) (lf 1466419) (lf 1466419)) (node (lf 1108007568553951430) (lf 963886874261880904) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1148555360443678910) (lf 9002893888271801679880) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1220629) (lf 6420241642551826022428) (lf 1220629) (lf 1220629)) (node (lf 12416639157) (lf 9371900847131911159852) (lf 12416639157) (lf 12416639157)) (node (lf 8523604047) (lf 698139315229851656) (lf 8523604047) (lf 8523604047)) (node (lf 3375413) (lf 6789140490831622602772) (lf 3375413) (lf 3375413))) (node (node (lf 8117414155484147122316) (lf 1135039057962696732) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819292335) (lf 9372080992216517935150) (lf 12819292335) (lf 12819292335)) (node (lf 16040911015) (lf 1130504671472320532) (lf 16040911015) (lf 16040911015)) (node (lf 3506557) (lf 9076689887159191650340) (lf 3506557) (lf 3506557))) (node (node (lf 8486322024707295297670) (lf 131951999172638) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100344827939107644646129676) (lf 9371864823832450269238) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577896691) (lf 891813891691561016) (lf 16577896691) (lf 16577896691)) (lf 138549740724348)))) (node (node (node (node (lf 1335429) (lf 1144008874291871788) (lf 1335429) (lf 1335429)) (node (lf 26941055131661) (lf 963864889532268588) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 9372080996614564446262) (lf 1712209) (lf 1712209)) (node (lf 9298262528114529304756) (lf 1130534361642156102) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1155085) (lf 139651063988296) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593222676) (lf 7895990184446622285868) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1827037) (lf 9298113888429124780108) (lf 1827037) (lf 1827037)) (node (lf 3293449) (lf 9002749775282748817420) (lf 3293449) (lf 3293449))) (node (node (lf 5838725143) (lf 9297942725255005323292) (lf 5838725143) (lf 5838725143)) (node (lf 2056383) (lf 819750794525327406) (lf 2056383) (lf 2056383)) (node (lf 106994141370981130044981282) (lf 698136016963354636) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195205) (lf 7305793440084505690132) (lf 3195205) (lf 3195205))) (node (node (lf 15101075613) (lf 1080958479172468766) (lf 15101075613) (lf 15101075613)) (node (lf 46734412161093) (lf 1135006070465953844) (lf 46734412161093) (lf 46734412161093)) (node (lf 13429788191944845590572) (lf 747687708499165220) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 89620667285532) (lf 936856480001851440) (lf 89620667285532) (lf 89620667285532)))) (node (node (node (lf 1409392645) (lf 1135002774548742190) (lf 1409392645) (lf 1409392645)) (node (lf 1062952877763625100) (lf 963869287578779700) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16309182611) (lf 1008911876090347584) (lf 16309182611) (lf 16309182611)) (node (lf 140204310323415) (lf 6789068426640514777096) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1171471) (lf 1135024764781297750) (lf 1171471) (lf 1171471)) (node (lf 65424767508503) (lf 9371765739143089799212) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510321749) (lf 1135024762163740750) (lf 6510321749) (lf 6510321749)) (node (lf 3359007) (lf 6124994650483552600078) (lf 3359007) (lf 3359007))) (node (node (lf 963870385950048390) (lf 1080969474154692636) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8389107757) (lf 954858784151896110) (lf 8389107757) (lf 8389107757)) (node (lf 7315693637) (lf 698139315632504846) (lf 7315693637) (lf 7315693637)) (node (lf 3178833) (lf 1071939182068629526) (lf 3178833) (lf 3178833))) (node (node (lf 95119098552453) (lf 9371756724247253647390) (lf 95119098552453) (lf 95119098552453)) (node (lf 98531217821732469624815622) (lf 9371900851529957670964) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9298240007368016167116) (lf 828753601303609382) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 89620801454110) (lf 8707755023276515573828) (lf 89620801454110) (lf 89620801454110)))) (node (node (node (lf 7231862348606289805445) (lf 100066497462326) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 131404458746023) (lf 112161460944968) (lf 131404458746023) (lf 131404458746023)) (node (lf 1098995421161226388) (lf 1135039060378615872) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8389566573) (lf 891787497708060680) (lf 8389566573) (lf 8389566573))) (node (node (lf 14026924169) (lf 9297870667660967264284) (lf 14026924169) (lf 14026924169)) (node (lf 9076653869361651925158) (lf 7822338316140471222316) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832803997) (lf 1080987070233313366) (lf 14832803997) (lf 14832803997)) (node (lf 3326247) (lf 7674728318260832927758) (lf 3326247) (lf 3326247))) (node (node (lf 1286299) (lf 131951864954908) (lf 1286299) (lf 1286299)) (node (lf 4362592287) (lf 1080980470479093806) (lf 4362592287) (lf 4362592287)) (node (lf 7986864231) (lf 1071941932995690510) (lf 7986864231) (lf 7986864231)) (node (lf 3211639) (lf 1071946878650023972) (lf 3211639) (lf 3211639))) (node (node (lf 88859811120685952352403462) (lf 963857187447832606) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15772262603) (lf 918834384642572342) (lf 15772262603) (lf 15772262603)) (node (lf 1144046262788374758) (lf 108856349163547) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 100066833752118))) (node (node (node (lf 10134610055) (lf 1135012670153392192) (lf 10134610055) (lf 10134610055)) (node (lf 16308936883) (lf 963886879764824148) (lf 16308936883) (lf 16308936883)) (node (lf 1108007568553853078) (lf 1144030862041055304) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8523849825) (lf 8781541966586139164680) (lf 8523849825) (lf 8523849825))) (node (node (lf 5704687637) (lf 774704902646890524) (lf 5704687637) (lf 5704687637)) (node (lf 106115288703145) (lf 9371909854331165917228) (lf 106115288703145) (lf 106115288703145)) (node (lf 17114603743) (lf 747682759421771784) (lf 17114603743) (lf 17114603743)) (node (lf 3359031) (lf 8707601874500905631764) (lf 3359031) (lf 3359031))) (node (node (lf 10551960982613777399830) (lf 783718704742776862) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114325167) (lf 7896026217641687826484) (lf 17114325167) (lf 17114325167)) (node (lf 1974503) (lf 1062934734143586324) (lf 1974503) (lf 1974503)) (node (lf 3441023) (lf 828753594659766310) (lf 3441023) (lf 3441023))) (node (node (lf 12416524455) (lf 1080980469405351966) (lf 12416524455) (lf 12416524455)) (node (lf 130306155323533) (lf 131953609785398) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007157) (lf 1071957876786708536) (lf 2007157) (lf 2007157)) (lf 783720904101576748)))) (node (node (node (node (lf 1335431) (lf 864786796906020910) (lf 1335431) (lf 1335431)) (node (lf 59926672416805) (lf 810743601713020974) (lf 59926672416805) (lf 59926672416805)) (node (lf 1513262256791060552) (lf 1008911876090298432) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 13798700558169410289718) (lf 1071971070926241872) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 42334217805837) (lf 1135019267223158860) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702591025301) (lf 7084360466799689891884) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810587) (lf 9298122895628379537484) (lf 1810587) (lf 1810587)) (node (lf 3244301) (lf 936825693676109836) (lf 3244301) (lf 3244301))) (node (node (lf 47832446984211) (lf 8264952078723155656732) (lf 47832446984211) (lf 47832446984211)) (node (lf 1400987) (lf 8264961095818015064110) (lf 1400987) (lf 1400987)) (node (lf 1876163) (lf 1130493675819008012) (lf 1876163) (lf 1876163)) (node (lf 3162439) (lf 9003074038853966594068) (lf 3162439) (lf 3162439))) (node (node (lf 319523) (lf 783713201815928862) (lf 319523) (lf 319523)) (node (lf 97926681115943859833552900) (lf 8265060178308352278580) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 132507057873069) (lf 882795697320525860) (lf 132507057873069) (lf 132507057873069)) (node (lf 131952335355932) (lf 1062963868517138480) (lf 131952335355932) (lf 131952335355932)))) (node (node (node (lf 4630683653) (lf 864790095440904244) (lf 4630683653) (lf 4630683653)) (node (lf 34637904994343) (lf 864791195288076342) (lf 34637904994343) (lf 34637904994343)) (node (lf 7852433477) (lf 7896161332227578953792) (lf 7852433477) (lf 7852433477)) (node (lf 2023669) (lf 8781316786604770230280) (lf 2023669) (lf 2023669))) (node (node (lf 9961593097067773902854) (lf 131956429054048) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 93696104730989123407855654) (lf 8265006130714777223212) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6241820749) (lf 138554572243022) (lf 6241820749) (lf 6241820749)) (node (lf 3490079) (lf 738668407435853838) (lf 3490079) (lf 3490079))) (node (node (lf 188437) (lf 1008892084880998428) (lf 188437) (lf 188437)) (node (lf 12953559197) (lf 1135002771931070510) (lf 12953559197) (lf 12953559197)) (node (lf 6778560549) (lf 738675560569667598) (lf 6778560549) (lf 6778560549)) (node (lf 3391835) (lf 7305793441184017317910) (lf 3391835) (lf 3391835))) (node (node (lf 99517413499013) (lf 7822239229252087496734) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035945575395639430) (lf 1080987067951611956) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9298226494919463764140) (lf 891803996086911014) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 963859941058854942) (lf 8781587035567761784900) (lf 963859941058854942) (lf 963859941058854942)))) (node (node (node (lf 2617319431) (lf 963870386754863158) (lf 2617319431) (lf 2617319431)) (node (lf 1071952929991475342) (lf 123156577386568) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 7986667591) (lf 131955086164040) (lf 7986667591) (lf 7986667591)) (node (lf 1139548161054703804) (lf 7674674271766769500168) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1712265) (lf 92369446305820) (lf 1712265) (lf 1712265)) (node (lf 9076653868811560468630) (lf 9371864818334892130348) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 9372081014206750490710) (lf 1826911) (lf 1826911)) (node (lf 3457327) (lf 675621311187435540) (lf 3457327) (lf 3457327))) (node (node (lf 10478020865789331144716) (lf 1080980469271134236) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8523341879) (lf 1080981569990737966) (lf 8523341879) (lf 8523341879)) (node (lf 7986798631) (lf 675621316220600340) (lf 7986798631) (lf 7986798631)) (node (lf 3342711) (lf 8707691955289546227748) (lf 3342711) (lf 3342711))) (node (node (lf 100616656707719) (lf 1144001175227007006) (lf 100616656707719) (lf 100616656707719)) (node (lf 1679437) (lf 1008906378532159542) (lf 1679437) (lf 1679437)) (node (lf 1144046262788341934) (lf 129752774836272) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 13087604808))) (node (node (node (lf 13355901063) (lf 112163272884296) (lf 13355901063) (lf 13355901063)) (node (lf 8929043885775664726162) (lf 131955758006358) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510272585) (lf 1144031961552699464) (lf 6510272585) (lf 6510272585)) (node (lf 211114689265760) (lf 8707502790911056789516) (lf 211114689265760) (lf 211114689265760))) (node (node (lf 117108525670533) (lf 8264916049926136627228) (lf 117108525670533) (lf 117108525670533)) (node (lf 864792845495992488) (lf 1135039059036438572) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 17114587295) (lf 828747552714588168) (lf 17114587295) (lf 17114587295)) (node (lf 3178809) (lf 7674593213570546450452) (lf 3178809) (lf 3178809))) (node (node (lf 12819095703) (lf 918826693564137502) (lf 12819095703) (lf 12819095703)) (node (lf 4362543153) (lf 9371765743541136310324) (lf 4362543153) (lf 4362543153)) (node (lf 1876137) (lf 738675561106538518) (lf 1876137) (lf 1876137)) (node (lf 734173611149213724) (lf 7674674288259443916838) (lf 734173611149213724) (lf 734173611149213724))) (node (node (lf 11342749833) (lf 9298122870339612098590) (lf 11342749833) (lf 11342749833)) (node (lf 8707800064226900869260) (lf 8265096208204882935862) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16443662517) (lf 891820488761327684) (lf 16443662517) (lf 16443662517)) (lf 864785697394393132))))) (node (node (node (node (node (lf 286725) (lf 107213927071788) (lf 286725) (lf 286725)) (node (lf 11745468587) (lf 1135039058096914462) (lf 11745468587) (lf 11745468587)) (node (lf 44535523106831) (lf 9298122883533751631926) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980549813) (lf 1071964473856475204) (lf 16980549813) (lf 16980549813))) (node (node (lf 11342520455) (lf 117660831105096) (lf 11342520455) (lf 11342520455)) (node (lf 31339638464533) (lf 1144037461929738336) (lf 31339638464533) (lf 31339638464533)) (node (lf 696393) (lf 139654083887176) (lf 696393) (lf 696393)) (node (lf 3293443) (lf 8707529812508821061644) (lf 3293443) (lf 3293443))) (node (node (lf 954862087049461892) (lf 7084333436405832597532) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1548467) (lf 7822230230848925761582) (lf 1548467) (lf 1548467)) (node (lf 15101305041) (lf 1130512367248523272) (lf 15101305041) (lf 15101305041)) (node (lf 3506491) (lf 1071938082557001748) (lf 3506491) (lf 3506491))) (node (node (lf 1302685) (lf 131952670916638) (lf 1302685) (lf 1302685)) (node (lf 565315) (lf 1080969475765305396) (lf 565315) (lf 565315)) (node (lf 16040960235) (lf 828747553654112278) (lf 16040960235) (lf 16040960235)) (node (lf 878297595318222876) (lf 882806686598234160) (lf 878297595318222876) (lf 878297595318222876)))) (node (node (node (lf 1597587) (lf 918841538044854318) (lf 1597587) (lf 1597587)) (node (lf 90673421238059478307651596) (lf 954858789789138990) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1728595) (lf 7896125303430559924288) (lf 1728595) (lf 1728595)) (node (lf 17114783959) (lf 1108016360619688046) (lf 17114783959) (lf 17114783959))) (node (node (lf 11610988677) (lf 963886881576763476) (lf 11610988677) (lf 11610988677)) (node (lf 9002857885867424759956) (lf 1080962878158569516) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728715) (lf 1144046260438679628) (lf 1728715) (lf 1728715)) (node (lf 3408153) (lf 7674737324360576057356) (lf 3408153) (lf 3408153))) (node (node (lf 100615985488007) (lf 8264961085922410414108) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362575917) (lf 7822284274044454305838) (lf 4362575917) (lf 4362575917)) (node (lf 1892515) (lf 882790748511567884) (lf 1892515) (lf 1892515)) (node (lf 3342663) (lf 7674584207470803320854) (lf 3342663) (lf 3342663))) (node (node (lf 1351717) (lf 9371729702649489375262) (lf 1351717) (lf 1351717)) (node (lf 1026932878448541828) (lf 963869282075787316) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132507057823917) (lf 1062939682415673380) (lf 132507057823917) (lf 132507057823917)) (node (lf 774708756708950046) (lf 8707746009480191049784) (lf 774708756708950046) (lf 774708756708950046)))) (node (node (node (lf 13221568645) (lf 954862087988478004) (lf 13221568645) (lf 13221568645)) (node (lf 61026049810471) (lf 105564391145536) (lf 61026049810471) (lf 61026049810471)) (node (lf 117112149942421) (lf 8265105220901695832128) (lf 117112149942421) (lf 117112149942421)) (node (lf 1024123) (lf 7305586267904576503816) (lf 1024123) (lf 1024123))) (node (node (lf 11745222791) (lf 139654084190334) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669479) (lf 94563235069996) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389369885) (lf 9298122900026426048596) (lf 8389369885) (lf 8389369885)) (node (lf 3309861) (lf 9002749776382260445198) (lf 3309861) (lf 3309861))) (node (node (lf 172041) (lf 7896125283639350624284) (lf 172041) (lf 172041)) (node (lf 12684992669) (lf 8265060175009817395246) (lf 12684992669) (lf 12684992669)) (node (lf 16443613413) (lf 828747553117241358) (lf 16443613413) (lf 16443613413)) (node (lf 3195245) (lf 7231871364596804927524) (lf 3195245) (lf 3195245))) (node (node (lf 8412490009117514285188) (lf 7822284265248361283614) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535120453641) (lf 9372080995515052818484) (lf 44535120453641) (lf 44535120453641)) (node (lf 140203907735787) (lf 1071947981182058534) (lf 140203907735787) (lf 140203907735787)) (lf 94569275613228))) (node (node (node (lf 2617434119) (lf 105564055601216) (lf 2617434119) (lf 2617434119)) (node (lf 167129056133164) (lf 1008918477992099916) (lf 167129056133164) (lf 167129056133164)) (node (lf 135804653068487) (lf 123151745400904) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523800687) (lf 7674728314962298044424) (lf 8523800687) (lf 8523800687))) (node (node (lf 14161191059) (lf 131952670900252) (lf 14161191059) (lf 14161191059)) (node (lf 4362543157) (lf 8265096202707324796972) (lf 4362543157) (lf 4362543157)) (node (lf 6376054863) (lf 129752774959212) (lf 6376054863) (lf 6376054863)) (node (lf 3260721) (lf 9002686729286012026900) (lf 3260721) (lf 3260721))) (node (node (lf 12684861589) (lf 9371909845535072895004) (lf 12684861589) (lf 12684861589)) (node (lf 12953575599) (lf 9371954891426951331886) (lf 12953575599) (lf 12953575599)) (node (lf 1892519) (lf 85222083657748) (lf 1892519) (lf 1892519)) (node (lf 3391869) (lf 8707755005684329529380) (lf 3391869) (lf 3391869))) (node (node (lf 8486322024707362447522) (lf 9371864810638310735902) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 100344827939109294114947140) (lf 8265060179407863906358) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175177937) (lf 135250333057072) (lf 16175177937) (lf 16175177937)) (lf 123158389915744)))) (node (node (node (node (lf 1106053) (lf 131952939393068) (lf 1106053) (lf 1106053)) (node (lf 15772016811) (lf 94569274867756) (lf 15772016811) (lf 15772016811)) (node (lf 100948774286038799349235726) (lf 9371954895824997842998) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104664461525) (lf 1130517868967493702) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 2885804043) (lf 138549404860488) (lf 2885804043) (lf 2885804043)) (node (lf 93091568025198314593337380) (lf 6715398563727063498796) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1007711) (lf 7896161338824648720460) (lf 1007711) (lf 1007711)) (node (lf 3178761) (lf 6789140486433576091660) (lf 3178761) (lf 3178761))) (node (node (lf 2080563219) (lf 7895990175650529263644) (lf 2080563219) (lf 2080563219)) (node (lf 1564851) (lf 9297969756748374245422) (lf 1564851) (lf 1564851)) (node (lf 827427) (lf 1130534357481406472) (lf 827427) (lf 827427)) (node (lf 3440961) (lf 8781478922788425629716) (lf 3440961) (lf 3440961))) (node (node (lf 15101075615) (lf 7822194193255813709854) (lf 15101075615) (lf 15101075615)) (node (lf 1663171) (lf 963869282075738164) (lf 1663171) (lf 1663171)) (node (lf 9224444023324234301610) (lf 1130517865746268182) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 89620667236380) (lf 1071957873766367280) (lf 89620667236380) (lf 89620667236380)))) (node (node (node (lf 1409359877) (lf 963865988708352046) (lf 1409359877) (lf 1409359877)) (node (lf 1062952877763674276) (lf 1144009974139043886) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14295916691) (lf 9371864829330008408128) (lf 14295916691) (lf 14295916691)) (node (lf 16577650871) (lf 5534689829625983565832) (lf 16577650871) (lf 16577650871))) (node (node (lf 95118293049477) (lf 1144030864524427348) (lf 95118293049477) (lf 95118293049477)) (node (lf 1499191) (lf 7896026213243641315372) (lf 1499191) (lf 1499191)) (node (lf 1663131) (lf 1135023662652096590) (lf 1663131) (lf 1663131)) (node (lf 3473693) (lf 6051198666989325418510) (lf 3473693) (lf 3473693))) (node (node (lf 819742003734659206) (lf 7822284264148849655836) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4094074909) (lf 9298023799943902789678) (lf 4094074909) (lf 4094074909)) (node (lf 1990851) (lf 1130533258238197772) (lf 1990851) (lf 1990851)) (node (lf 3359055) (lf 7674593214670058078230) (lf 3359055) (lf 3359055))) (node (node (lf 10773348927598900822020) (lf 8264952079822667284510) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 47834058006599) (lf 7896161325630509187124) (lf 47834058006599) (lf 47834058006599)) (node (lf 139104127590605) (lf 1107975678689460260) (lf 139104127590605) (lf 139104127590605)) (node (lf 819744752982736926) (lf 8781541992974418231352) (lf 819744752982736926) (lf 819744752982736926)))) (node (node (node (lf 11074183301) (lf 1135006073083625524) (lf 11074183301) (lf 11074183301)) (node (lf 91277957943850287122169870) (lf 131954281611328) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1098999269653364932) (lf 1080987068756918336) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056435) (lf 7231871349203642138632) (lf 2056435) (lf 2056435))) (node (node (lf 1171597) (lf 6346391615862070296604) (lf 1171597) (lf 1171597)) (node (lf 135802505322647) (lf 131952938647596) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101304989) (lf 1135039061720793172) (lf 15101304989) (lf 15101304989)) (node (lf 3227943) (lf 936826793187737614) (lf 3227943) (lf 3227943))) (node (node (lf 1269787) (lf 9371864809538799108124) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 131953072914478) (lf 1564735) (lf 1564735)) (node (lf 16443547813) (lf 936833944174329870) (lf 16443547813) (lf 16443547813)) (node (lf 3162479) (lf 891802890870849572) (lf 3162479) (lf 3162479))) (node (node (lf 10846928735012479320070) (lf 9298023791147809767454) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4899512329) (lf 1080969475899523126) (lf 4899512329) (lf 4899512329)) (node (lf 140203907735727) (lf 138001057775664) (lf 140203907735727) (lf 140203907735727)) (lf 107214062026798))) (node (node (node (lf 10134560903) (lf 1008911880586788928) (lf 10134560903) (lf 10134560903)) (node (lf 3691421747) (lf 123156577386574) (lf 3691421747) (lf 3691421747)) (node (lf 999917328870719638) (lf 1008922871206674504) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1148555360443547838) (lf 9076680864566774104072) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 46731190509587) (lf 6641602571436743295004) (lf 46731190509587) (lf 46731190509587)) (node (lf 106115288719529) (lf 8265105209906579554348) (lf 106115288719529) (lf 106115288719529)) (node (lf 6375989279) (lf 666607519896076296) (lf 6375989279) (lf 6375989279)) (node (lf 3391797) (lf 7231862348601457147924) (lf 3391797) (lf 3391797))) (node (node (lf 1302559) (lf 1144046257217454108) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 7084369478396991160372) (lf 12819292319) (lf 12819292319)) (node (lf 16577781959) (lf 882790749048438804) (lf 16577781959) (lf 16577781959)) (node (lf 3539325) (lf 8707800041680603316260) (lf 3539325) (lf 3539325))) (node (node (lf 101716168335525) (lf 1144001175227056158) (lf 101716168335525) (lf 101716168335525)) (node (lf 130305886871749) (lf 954863182198456374) (lf 130305886871749) (lf 130305886871749)) (node (lf 16443662547) (lf 1130512370469748792) (lf 16443662547) (lf 16443662547)) (lf 138551552704636)))) (node (node (node (node (lf 1597573) (lf 810743601377476654) (lf 1597573) (lf 1597573)) (node (lf 59926672416811) (lf 1008900885806055468) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535523156041) (lf 105558351347776) (lf 44535523156041) (lf 44535523156041)) (node (lf 2023543) (lf 1098987171132375110) (lf 2023543) (lf 2023543))) (node (node (lf 24740957888523) (lf 954875282128011340) (lf 24740957888523) (lf 24740957888523)) (node (lf 101716973740197) (lf 8264925065921484406828) (lf 101716973740197) (lf 101716973740197)) (node (lf 1810643) (lf 9371900864724097204300) (lf 1810643) (lf 1810643)) (node (lf 3326217) (lf 9076536751577721241612) (lf 3326217) (lf 3326217))) (node (node (lf 5838921751) (lf 9371729701549977747484) (lf 5838921751) (lf 5838921751)) (node (lf 1466539) (lf 819750794927980590) (lf 1466539) (lf 1466539)) (node (lf 1892581) (lf 698139315498287116) (lf 1892581) (lf 1892581)) (node (lf 3227973) (lf 7674728321559367811092) (lf 3227973) (lf 3227973))) (node (node (lf 1843393) (lf 9371720695450234617886) (lf 1843393) (lf 1843393)) (node (lf 97926090784102505085681668) (lf 1144013269854912564) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13429720636300764741676) (lf 90170355744804) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 954852741669879836) (lf 1062957271447273520) (lf 954852741669879836) (lf 954852741669879836)))) (node (node (node (lf 2483134469) (lf 1135014320159031342) (lf 2483134469) (lf 2483134469)) (node (lf 1433647) (lf 1008905283852566580) (lf 1433647) (lf 1433647)) (node (lf 8929188018558074372242) (lf 131954280874048) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140204310323383) (lf 7231790284410349322248) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 25840603750411) (lf 1135024766928781398) (lf 25840603750411) (lf 25840603750411)) (node (lf 30239992635415) (lf 864785691287486508) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510321741) (lf 1144031961552699470) (lf 6510321741) (lf 6510321741)) (node (lf 3408159) (lf 675618012652552206) (lf 3408159) (lf 3408159))) (node (node (lf 963870386419851398) (lf 9298023790048298139676) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8389107741) (lf 963865983540854830) (lf 8389107741) (lf 8389107741)) (node (lf 7315693605) (lf 666610818430959630) (lf 7315693605) (lf 7315693605)) (node (lf 3211601) (lf 1107967979624464406) (lf 3211601) (lf 3211601))) (node (node (lf 125905692598437) (lf 819741998432305182) (lf 125905692598437) (lf 125905692598437)) (node (lf 126458200121538) (lf 8265105214304626065460) (lf 126458200121538) (lf 126458200121538)) (node (lf 9298240007368016167084) (lf 1130504672680280102) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 107212987498526) (lf 8781541999571487998020) (lf 107212987498526) (lf 107212987498526)))) (node (node (node (lf 1105927) (lf 918834390481076278) (lf 1105927) (lf 1105927)) (node (lf 131403384938639) (lf 11274928200) (lf 131403384938639) (lf 131403384938639)) (node (lf 9003002017000365523092) (lf 1144046259633373248) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 114852565098911132447113276) (lf 936823494652854280) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1712271) (lf 9371657643955939688476) (lf 1712271) (lf 1712271)) (node (lf 9076653869361651925142) (lf 8265060173910305767468) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353229) (lf 9371954913417183887446) (lf 16980353229) (lf 16980353229)) (node (lf 3391789) (lf 7674737325460087685134) (lf 3391789) (lf 3391789))) (node (node (lf 1302683) (lf 1144000075715428380) (lf 1302683) (lf 1302683)) (node (lf 8523358271) (lf 9298113871936450363438) (lf 8523358271) (lf 8523358271)) (node (lf 7449927751) (lf 1130534357884059662) (lf 7449927751) (lf 7449927751)) (node (lf 3252619) (lf 1098968476816900132) (lf 3252619) (lf 3252619))) (node (node (lf 100617059377319) (lf 1008893184392626206) (lf 100617059377319) (lf 100617059377319)) (node (lf 13758980235) (lf 100060793208886) (lf 13758980235) (lf 13758980235)) (node (lf 9372026984762366017710) (lf 108862053597232) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 107214598897718))) (node (node (node (lf 11208351879) (lf 1135014321366990912) (lf 11208351879) (lf 11208351879)) (node (lf 12282388627) (lf 1008922876038611028) (lf 12282388627) (lf 12282388627)) (node (lf 9076798001593970114710) (lf 1008923970718318664) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523849793) (lf 9002902895471056437256) (lf 8523849793) (lf 8523849793))) (node (node (lf 46732801187861) (lf 7527046286976412385308) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526453) (lf 1080987067414741036) (lf 12953526453) (lf 12953526453)) (node (lf 15101321375) (lf 1130494775062216712) (lf 15101321375) (lf 15101321375)) (node (lf 3408183) (lf 9002749779680795328532) (lf 3408183) (lf 3408183))) (node (node (lf 10551960982613777399822) (lf 819747501761806366) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114325151) (lf 8264961099116549947444) (lf 17114325151) (lf 17114325151)) (node (lf 16175128745) (lf 1062930884175167508) (lf 16175128745) (lf 16175128745)) (node (lf 3506559) (lf 936839987327270950) (lf 3506559) (lf 3506559))) (node (node (lf 11342766217) (lf 9298113863140357341214) (lf 11342766217) (lf 11342766217)) (node (lf 130305886822541) (lf 1135007169977630774) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727329169461) (lf 1130534360702631992) (lf 68727329169461) (lf 68727329169461)) (lf 878297596391964716)))) (node (node (node (node (lf 1597575) (lf 95662343831587) (lf 1597575) (lf 1597575)) (node (lf 59926672416781) (lf 819750800967778350) (lf 59926672416781) (lf 59926672416781)) (node (lf 132506252353741) (lf 131954280824896) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114783987) (lf 1130534362313244752) (lf 17114783987) (lf 17114783987))) (node (node (lf 9887652997285959254020) (lf 1144026466477916236) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 134702859460757) (lf 810742495758942252) (lf 134702859460757) (lf 134702859460757)) (node (lf 1827027) (lf 9371909871923351961676) (lf 1827027) (lf 1827027)) (node (lf 3293453) (lf 1098955282677366796) (lf 3293453) (lf 3293453))) (node (node (lf 47832447049751) (lf 1080962877084827676) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056363) (lf 1080963977804431406) (lf 2056363) (lf 2056363)) (node (lf 1876131) (lf 747682759690207244) (lf 1876131) (lf 1876131)) (node (lf 3211591) (lf 6125057705276382412822) (lf 3211591) (lf 3211591))) (node (node (lf 1351843) (lf 7822203200455068467230) (lf 1351843) (lf 1351843)) (node (lf 125908377247941) (lf 1080976072835170356) (lf 125908377247941) (lf 125908377247941)) (node (lf 139104127639757) (lf 891802896575283236) (lf 139104127639757) (lf 139104127639757)) (node (lf 1134996726765027356) (lf 1071971067906097200) (lf 1134996726765027356) (lf 1134996726765027356)))) (node (node (node (lf 4630814725) (lf 98966985834548) (lf 4630814725) (lf 4630814725)) (node (lf 26941189316623) (lf 918834390816620598) (lf 26941189316623) (lf 26941189316623)) (node (lf 5704818709) (lf 8265096213702441074752) (lf 5704818709) (lf 5704818709)) (node (lf 16577896633) (lf 9002677715489687502856) (lf 16577896633) (lf 16577896633))) (node (node (lf 9961593105863866925062) (lf 131956429316192) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 93696104730989123407855638) (lf 1080969475228434476) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369941) (lf 139654083887182) (lf 8389369941) (lf 8389369941)) (node (lf 3522847) (lf 6789140487533087719438) (lf 3522847) (lf 3522847))) (node (node (lf 3825393673) (lf 131951864905756) (lf 3825393673) (lf 3825393673)) (node (lf 16980123837) (lf 1144009971320029230) (lf 16980123837) (lf 16980123837)) (node (lf 1941733) (lf 747682759824424974) (lf 1941733) (lf 1941733)) (node (lf 3539291) (lf 7674728322658879438870) (lf 3539291) (lf 3539291))) (node (node (lf 125906229502117) (lf 8264961087021922041886) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120453701) (lf 9298167918430513791028) (lf 44535120453701) (lf 44535120453701)) (node (lf 9298240007367613317292) (lf 1130512369261789222) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 1008895937332641822) (lf 9002947964452679057476) (lf 1008895937332641822) (lf 1008895937332641822)))) (node (node (node (lf 4764803079) (lf 1008906383028650038) (lf 4764803079) (lf 4764803079)) (node (lf 1071961176664260750) (lf 16107503688) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5839052823) (lf 1135019264605519944) (lf 5839052823) (lf 5839052823)) (node (lf 1139548161054572732) (lf 8707691939896383438856) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 114358739894408) (lf 918826693429919772) (lf 114358739894408) (lf 114358739894408)) (node (lf 1515577) (lf 963864884029276204) (lf 1515577) (lf 1515577)) (node (lf 6510338135) (lf 1135039062526099552) (lf 6510338135) (lf 6510338135)) (node (lf 3506479) (lf 6789077440436839301140) (lf 3506479) (lf 3506479))) (node (node (lf 10478164998020038606868) (lf 9371900838335818137628) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4228243487) (lf 9298122879135705120814) (lf 4228243487) (lf 4228243487)) (node (lf 6912794663) (lf 1130485979774369812) (lf 6912794663) (lf 6912794663)) (node (lf 3449251) (lf 7305793448880598712356) (lf 3449251) (lf 3449251))) (node (node (lf 100617059360903) (lf 7896125284738862252062) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928820162629) (lf 131953609736246) (lf 59928820162629) (lf 59928820162629)) (node (lf 1144045712696983726) (lf 138004547862576) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 11275624526))) (node (node (node (lf 13356032135) (lf 10939383880) (lf 13356032135) (lf 13356032135)) (node (lf 1482805) (lf 1135024765116842070) (lf 1482805) (lf 1482805)) (node (lf 794711) (lf 131956428505160) (lf 794711) (lf 794711)) (node (lf 211114554818624) (lf 5534689831825006821388) (lf 211114554818624) (lf 211114554818624))) (node (node (lf 117110136348821) (lf 1080958479038251036) (lf 117110136348821) (lf 117110136348821)) (node (lf 516147) (lf 1144046258291195948) (lf 516147) (lf 516147)) (node (lf 1144037465621446814) (lf 1130504670667014152) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3277113) (lf 828743699055116308) (lf 3277113) (lf 3277113))) (node (node (lf 14966579351) (lf 92369580572702) (lf 14966579351) (lf 14966579351)) (node (lf 11806208975238779568176) (lf 864790089333997620) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1974441) (lf 747682760361295894) (lf 1974441) (lf 1974441)) (node (lf 92369916755996) (lf 7305793449980110340134) (lf 92369916755996) (lf 92369916755996))) (node (node (lf 12416524425) (lf 9371909846634584522782) (lf 12416524425) (lf 12416524425)) (node (lf 8707854109071898132620) (lf 1080980471015964726) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104664576213) (lf 1130512371275055172) (lf 139104664576213) (lf 139104664576213)) (lf 94568939323436))))) (node (node (node (node (node (lf 548869) (lf 954857689941966892) (lf 548869) (lf 548869)) (node (lf 11611234443) (lf 1144046257351671838) (lf 11611234443) (lf 11611234443)) (node (lf 61028331806735) (lf 9371909859828724056118) (lf 61028331806735) (lf 61028331806735)) (node (lf 16443547861) (lf 1130534361507938372) (lf 16443547861) (lf 16443547861))) (node (node (lf 11342520453) (lf 123158389325896) (lf 11342520453) (lf 11342520453)) (node (lf 64325255864357) (lf 138554572603516) (lf 64325255864357) (lf 64325255864357)) (node (lf 794697) (lf 1144052852273938504) (lf 794697) (lf 794697)) (node (lf 3350935) (lf 6051207673089068548108) (lf 3350935) (lf 3350935))) (node (node (lf 7822230220957683957892) (lf 783712101901647900) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1548459) (lf 7896017207143898185774) (lf 1548459) (lf 1548459)) (node (lf 123709958095056) (lf 936833943771676680) (lf 123709958095056) (lf 123709958095056)) (node (lf 3350935) (lf 1098959680723877908) (lf 3350935) (lf 3350935))) (node (node (lf 15100797085) (lf 1134999475678314526) (lf 15100797085) (lf 15100797085)) (node (lf 581699) (lf 9298023803242437673012) (lf 581699) (lf 581699)) (node (lf 15906726091) (lf 882790749182656534) (lf 15906726091) (lf 15906726091)) (node (lf 810737553593761820) (lf 891813885987192880) (lf 810737553593761820) (lf 810737553593761820)))) (node (node (node (lf 7158066364012550996100) (lf 95668451000366) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238057828838834188) (lf 963865989043896366) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5839167571) (lf 8265060184905422045248) (lf 5839167571) (lf 5839167571)) (node (lf 17114783927) (lf 5460866824533992112136) (lf 17114783927) (lf 17114783927))) (node (node (lf 11611119757) (lf 1008922875703066708) (lf 11611119757) (lf 11611119757)) (node (lf 9002839869819446395028) (lf 9297969755648862617644) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056403) (lf 9372081008709192351820) (lf 2056403) (lf 2056403)) (node (lf 3375389) (lf 8707754992490189996044) (lf 3375389) (lf 3375389))) (node (node (lf 118208171532423) (lf 1080963976596471836) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362575901) (lf 7896071250339426730030) (lf 4362575901) (lf 4362575901)) (node (lf 1990891) (lf 891797947766325260) (lf 1990891) (lf 1990891)) (node (lf 3375437) (lf 8707601875600417259542) (lf 3375437) (lf 3375437))) (node (node (lf 29140078338053) (lf 7084360459103108497438) (lf 29140078338053) (lf 29140078338053)) (node (lf 1026937276495052932) (lf 1008905279020580916) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 139104396091597) (lf 1130533259848810532) (lf 139104396091597) (lf 139104396091597)) (node (lf 878296495940796446) (lf 9002893914660080746552) (lf 878296495940796446) (lf 878296495940796446)))) (node (node (node (lf 10000375941) (lf 963869287243235380) (lf 10000375941) (lf 10000375941)) (node (lf 61026049777679) (lf 918839888374759488) (lf 61026049777679) (lf 61026049777679)) (node (lf 134704470319253) (lf 1080981571198697536) (lf 134704470319253) (lf 134704470319253)) (node (lf 1040507) (lf 7674521149379438624776) (lf 1040507) (lf 1040507))) (node (node (lf 11745353871) (lf 1144052854756982908) (lf 11745353871) (lf 11745353871)) (node (lf 135802102669463) (lf 954857684640268332) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101305045) (lf 9371909876321398472788) (lf 15101305045) (lf 15101305045)) (node (lf 3326245) (lf 9076536752677232869390) (lf 3326245) (lf 3326245))) (node (node (lf 466965) (lf 8265060165114212745244) (lf 466965) (lf 466965)) (node (lf 16980091053) (lf 1080976072432517166) (lf 16980091053) (lf 16980091053)) (node (lf 15906676933) (lf 882790748645785614) (lf 15906676933) (lf 15906676933)) (node (lf 3244397) (lf 7305658340891777351716) (lf 3244397) (lf 3244397))) (node (node (lf 8412526037914533249156) (lf 7896071241543333707806) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4899528713) (lf 864791188845625398) (lf 4899528713) (lf 4899528713)) (node (lf 132507192090799) (lf 1130534359494672422) (lf 132507192090799) (lf 132507192090799)) (lf 107213927809068))) (node (node (node (lf 4764917767) (lf 107215269199936) (lf 4764917767) (lf 4764917767)) (node (lf 167130062790702) (lf 131955086917708) (lf 167130062790702) (lf 167130062790702)) (node (lf 135804653068439) (lf 16106766408) (lf 135804653068439) (lf 135804653068439)) (node (lf 115457101795695841518534718) (lf 8707745983091911983112) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12013723795) (lf 1134999475544096796) (lf 12013723795) (lf 12013723795)) (node (lf 1405158271937331252) (lf 1080980470344876076) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 8523604055) (lf 698134917183275016) (lf 8523604055) (lf 8523604055)) (node (lf 3309873) (lf 6125057704176870785044) (lf 3309873) (lf 3309873))) (node (node (lf 12684861581) (lf 1080987066340999196) (lf 12684861581) (lf 12684861581)) (node (lf 12953575583) (lf 1135039059170656302) (lf 12953575583) (lf 12953575583)) (node (lf 16577847527) (lf 828747553519894548) (lf 16577847527) (lf 16577847527)) (node (lf 3416479) (lf 8781541981979301953572) (lf 3416479) (lf 3416479))) (node (node (lf 8486285992611741450374) (lf 963857187447881758) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100344237589254090412032012) (lf 1080976072969388086) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507124990160) (lf 882806692436803640) (lf 132507124990160) (lf 132507124990160)) (lf 16107503779)))) (node (node (node (node (lf 1138821) (lf 131954482970668) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 918828893258481708) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929465358) (lf 1135039059707527222) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104664461493) (lf 1062958374113345606) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 13624270987) (lf 138551552344136) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025198314593337364) (lf 7527055302971760164908) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1007691) (lf 8265096220299510841420) (lf 1007691) (lf 1007691)) (node (lf 3211529) (lf 7305649320498383061004) (lf 3211529) (lf 3211529))) (node (node (lf 3691175955) (lf 8264925057125391384604) (lf 3691175955) (lf 3691175955)) (node (lf 1564843) (lf 9371756733043346669614) (lf 1564843) (lf 1564843)) (node (lf 843843) (lf 1098963530357309448) (lf 843843) (lf 843843)) (node (lf 3547567) (lf 9002839851673342902292) (lf 3547567) (lf 3547567))) (node (node (lf 1581213) (lf 7895981169550786134046) (lf 1581213) (lf 1581213)) (node (lf 1728707) (lf 1008905279020531764) (lf 1728707) (lf 1728707)) (node (lf 1941613) (lf 1062934734277804054) (lf 1941613) (lf 1941613)) (node (lf 107212853280796) (lf 1107986671322202160) (lf 107212853280796) (lf 107212853280796)))) (node (node (node (lf 2483101701) (lf 1008901984982138926) (lf 2483101701) (lf 2483101701)) (node (lf 1062944631225090188) (lf 864790095776448564) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16309215443) (lf 954868679756595264) (lf 16309215443) (lf 16309215443)) (node (lf 140204310421719) (lf 6124985639985762959368) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 112711552835717) (lf 131955757965398) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339772698647) (lf 8264961094718503436332) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956932425629850) (lf 1008923970718318670) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3490077) (lf 6789068429939049660430) (lf 3490077) (lf 3490077))) (node (node (lf 963857191810515078) (lf 7896071240443822080028) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8389107765) (lf 9371810776238875213870) (lf 8389107765) (lf 8389107765)) (node (lf 1990819) (lf 1071941932861472780) (lf 1990819) (lf 1990819)) (node (lf 3408207) (lf 8781397859094644441110) (lf 3408207) (lf 3408207))) (node (node (lf 88255274414894044026257412) (lf 1080962877219045406) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98530627489893313900199942) (lf 8265096207105371308084) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 139104127590573) (lf 91269867372582) (lf 139104127590573) (lf 139104127590573)) (node (lf 864780749256523806) (lf 9002902921859335503928) (lf 864780749256523806) (lf 864780749256523806)))) (node (node (node (lf 13221666949) (lf 1144013272338382900) (lf 13221666949) (lf 13221666949)) (node (lf 91277957943849737030778894) (lf 1135012670488936512) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 990909030104334484) (lf 9298167925027583557696) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2056427) (lf 7674593206973476683784) (lf 2056427) (lf 2056427))) (node (node (lf 14026924173) (lf 8264852999531353325596) (lf 14026924173) (lf 14026924173)) (node (lf 135801968320663) (lf 1144008871808401452) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832804045) (lf 1144046260975550548) (lf 14832804045) (lf 14832804045)) (node (lf 3260711) (lf 1062927584633159694) (lf 3260711) (lf 3260711))) (node (node (lf 237595) (lf 954848888547295260) (lf 237595) (lf 237595)) (node (lf 4362592311) (lf 7896161322331974303790) (lf 4362592311) (lf 4362592311)) (node (lf 15369543845) (lf 1130517865209397262) (lf 15369543845) (lf 15369543845)) (node (lf 3285391) (lf 936838887815643172) (lf 3285391) (lf 3285391))) (node (node (lf 10847144907794593103878) (lf 9371810767442782191646) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436416009) (lf 9298023804341949300790) (lf 5436416009) (lf 5436416009)) (node (lf 140203773485231) (lf 107762541953072) (lf 140203773485231) (lf 140203773485231)) (lf 98967322124340))) (node (node (node (lf 11208302727) (lf 131954281570368) (lf 11208302727) (lf 11208302727)) (node (lf 12282405043) (lf 16107503694) (lf 12282405043) (lf 12282405043)) (node (lf 1108007568553951382) (lf 131955623100488) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1148555359906676926) (lf 7674737322161552801800) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 3557007381) (lf 6715389547731715719196) (lf 3557007381) (lf 3557007381)) (node (lf 12953526455) (lf 1080981569856520236) (lf 12953526455) (lf 12953526455)) (node (lf 8523603999) (lf 698140414741495816) (lf 8523603999) (lf 8523603999)) (node (lf 3424565) (lf 7305649324896429572116) (lf 3424565) (lf 3424565))) (node (node (lf 10551816850382935736334) (lf 9372080982320913285148) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 17114325175) (lf 7527091336166825705524) (lf 17114325175) (lf 17114325175)) (node (lf 16577781927) (lf 891797948303196180) (lf 16577781927) (lf 16577781927)) (node (lf 3359103) (lf 9002947946860493013028) (lf 3359103) (lf 3359103))) (node (node (lf 92919941079177) (lf 7896161313535881281566) (lf 92919941079177) (lf 92919941079177)) (node (lf 112713566560397) (lf 963870381587415094) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577880243) (lf 936849887965347896) (lf 16577880243) (lf 16577880243)) (lf 139649252352126)))) (node (node (node (node (lf 1138823) (lf 819750800632234030) (lf 1138823) (lf 1138823)) (node (lf 24741897609229) (lf 131952939434028) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412365) (lf 954868679756546112) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826975031351) (lf 1107994370387132486) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 42333143932939) (lf 131955086876748) (lf 42333143932939) (lf 42333143932939)) (node (lf 101716973625493) (lf 1080959579623637036) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810635) (lf 8265105227498765598796) (lf 1810635) (lf 1810635)) (node (lf 3178765) (lf 828739301008605196) (lf 3178765) (lf 3178765))) (node (node (lf 30238650327059) (lf 7084360458003596869660) (lf 30238650327059) (lf 30238650327059)) (node (lf 1466523) (lf 7822239238048180518958) (lf 1466523) (lf 1466523)) (node (lf 1925349) (lf 666609718919331852) (lf 1925349) (lf 1925349)) (node (lf 3293509) (lf 8781532965983954173972) (lf 3293509) (lf 3293509))) (node (node (lf 123158188507292) (lf 6715398556030482104350) (lf 123158188507292) (lf 123158188507292)) (node (lf 97926681079912863791333380) (lf 7822338320538517733428) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 139104396091627) (lf 137999715532836) (lf 139104396091627) (lf 139104396091627)) (node (lf 963859940924637212) (lf 936857579513495600) (lf 963859940924637212) (lf 963859940924637212)))) (node (node (node (lf 4630618117) (lf 1144009973803499566) (lf 4630618117) (lf 4630618117)) (node (lf 26941189349415) (lf 131953476304948) (lf 26941189349415) (lf 26941189349415)) (node (lf 1744981) (lf 1135012667535769664) (lf 1744981) (lf 1744981)) (node (lf 140204310192311) (lf 7305577260705321746440) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 43433863667727) (lf 1144031964036055126) (lf 43433863667727) (lf 43433863667727)) (node (lf 65424633159703) (lf 7822284272944942678060) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389402717) (lf 131956428505166) (lf 8389402717) (lf 8389402717)) (node (lf 3440927) (lf 8781325797102559870990) (lf 3440927) (lf 3440927))) (node (node (lf 7896026205551422750854) (lf 9371810766343270563868) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953559221) (lf 1008901980485648430) (lf 12953559221) (lf 12953559221)) (node (lf 7852564549) (lf 698140415144149006) (lf 7852564549) (lf 7852564549)) (node (lf 3244369) (lf 7305739397988488773654) (lf 3244369) (lf 3244369))) (node (node (lf 99517145063557) (lf 7527091324072197799966) (lf 99517145063557) (lf 99517145063557)) (node (lf 117661100425350) (lf 1080981570393391156) (lf 117661100425350) (lf 117661100425350)) (node (lf 8855504637150434525356) (lf 882796796832153638) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 918823944785068062) (lf 9002902928456405270596) (lf 918823944785068062) (lf 918823944785068062)))) (node (node (node (lf 1006706695) (lf 100066497511478) (lf 1006706695) (lf 1006706695)) (node (lf 855780147877691534) (lf 116559507521608) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1098999269653250196) (lf 9372081002112122585152) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139104664527037) (lf 7231952413996934955016) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1155209) (lf 783718704608559132) (lf 1155209) (lf 1155209)) (node (lf 9076626847213796245654) (lf 1080976072298299436) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832738461) (lf 1135039061855010902) (lf 14832738461) (lf 14832738461)) (node (lf 3457325) (lf 8781587005880947834894) (lf 3457325) (lf 3457325))) (node (node (lf 1269907) (lf 7896161312436369653788) (lf 1269907) (lf 1269907)) (node (lf 4228309039) (lf 9371900848231422787630) (lf 4228309039) (lf 4228309039)) (node (lf 7449927719) (lf 1098963530759962638) (lf 7449927719) (lf 7449927719)) (node (lf 3277175) (lf 7305739405685070168100) (lf 3277175) (lf 3277175))) (node (node (lf 96218610196615) (lf 131951999123486) (lf 96218610196615) (lf 96218610196615)) (node (lf 15772246155) (lf 954863182198407222) (lf 15772246155) (lf 15772246155)) (node (lf 1080995317913796782) (lf 138001997414448) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 105564391891008))) (node (node (node (lf 13355835527) (lf 1144019869408149568) (lf 13355835527) (lf 13355835527)) (node (lf 16308953267) (lf 131955623788628) (lf 16308953267) (lf 16308953267)) (node (lf 6510272597) (lf 131955757334600) (lf 6510272597) (lf 6510272597)) (node (lf 8523620417) (lf 9002947931467330224136) (lf 8523620417) (lf 8523620417))) (node (node (lf 117108525670547) (lf 7822194192156302082076) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416622761) (lf 9298167914032467279916) (lf 12416622761) (lf 12416622761)) (node (lf 17114587351) (lf 85221278351368) (lf 17114587351) (lf 17114587351)) (node (lf 3424567) (lf 6789149498030877360148) (lf 3424567) (lf 3424567))) (node (node (lf 86441664369572064459407374) (lf 864783498035593246) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1581121) (lf 1080963978207084596) (lf 1581121) (lf 1581121)) (node (lf 1892521) (lf 1071941933398343700) (lf 1892521) (lf 1892521)) (node (lf 3277185) (lf 1107976775717486630) (lf 3277185) (lf 3277185))) (node (node (lf 101716168319113) (lf 8265105202209998159902) (lf 101716168319113) (lf 101716168319113)) (node (lf 8707854109071898132676) (lf 1144014369366589494) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980549875) (lf 1098979474550980664) (lf 16980549875) (lf 16980549875)) (lf 810742501865848876)))) (node (node (node (node (lf 1204363) (lf 95668450951214) (lf 1204363) (lf 1204363)) (node (lf 59926403915789) (lf 95668786495534) (lf 59926403915789) (lf 59926403915789)) (node (lf 15101206733) (lf 1135012667535720512) (lf 15101206733) (lf 15101206733)) (node (lf 16577880279) (lf 1107999867945271376) (lf 16577880279) (lf 16577880279))) (node (node (lf 9887797121270128132100) (lf 117658683621454) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 134702322458773) (lf 7527082324569524437036) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827019) (lf 1080987069562224716) (lf 1827019) (lf 1827019)) (node (lf 3162383) (lf 8707691942095406694412) (lf 3162383) (lf 3162383))) (node (node (lf 100615985488019) (lf 9371756723147742019612) (lf 100615985488019) (lf 100615985488019)) (node (lf 9224227824150015983770) (lf 9297978763947629002798) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925351) (lf 85221546786828) (lf 1925351) (lf 1925351)) (node (lf 3227975) (lf 738672805482364950) (lf 3227975) (lf 3227975))) (node (node (lf 1368227) (lf 8264925058224903012382) (lf 1368227) (lf 1368227)) (node (lf 117111747289221) (lf 9298077846437966217268) (lf 117111747289221) (lf 117111747289221)) (node (lf 139104127639725) (lf 1130512369127571492) (lf 139104127639725) (lf 139104127639725)) (node (lf 1144003926019784732) (lf 1099008059235991600) (lf 1144003926019784732) (lf 1144003926019784732)))) (node (node (node (lf 9463472261) (lf 107214463893556) (lf 9463472261) (lf 9463472261)) (node (lf 61026184060967) (lf 963870387090407478) (lf 61026184060967) (lf 61026184060967)) (node (lf 7852433429) (lf 1080980471687053376) (lf 7852433429) (lf 7852433429)) (node (lf 2023609) (lf 675614714117668872) (lf 2023609) (lf 2023609))) (node (node (lf 9961593105864873598986) (lf 1135030262339436640) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 93696104703966975552176150) (lf 9298023798844391161900) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6241820701) (lf 1144052852273938510) (lf 6241820701) (lf 6241820701)) (node (lf 3178789) (lf 7231862345302922264590) (lf 3178789) (lf 3178789))) (node (node (lf 188425) (lf 1134992876326420508) (lf 188425) (lf 188425)) (node (lf 12685058221) (lf 918829986730311726) (lf 12685058221) (lf 12685058221)) (node (lf 2007269) (lf 1130494775464869902) (lf 2007269) (lf 2007269)) (node (lf 3318163) (lf 7674737329858134196246) (lf 3318163) (lf 3318163))) (node (node (lf 125905692565637) (lf 1080963976730689566) (lf 125905692565637) (lf 125905692565637)) (node (lf 4899528773) (lf 9371954894725486215220) (lf 4899528773) (lf 4899528773)) (node (lf 1957999) (lf 936839992360697894) (lf 1957999) (lf 1957999)) (node (lf 131952335372318) (lf 8707800060372300988486) (lf 131952335372318) (lf 131952335372318)))) (node (node (node (lf 1543626759) (lf 131953610481718) (lf 1543626759) (lf 1543626759)) (node (lf 1071961176664227982) (lf 138549740404808) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7986667543) (lf 1144026463994478664) (lf 7986667543) (lf 7986667543)) (node (lf 1139548160517701820) (lf 8781478916191355863048) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1204243) (lf 954855490448949276) (lf 1204243) (lf 1204243)) (node (lf 35737953558581) (lf 1008900880974069804) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510338127) (lf 1144046261780856928) (lf 6510338127) (lf 6510338127)) (node (lf 3178801) (lf 7231799298206673846292) (lf 3178801) (lf 3178801))) (node (node (lf 10478164998020038606860) (lf 8265105201110486532124) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8523341871) (lf 9371909855430677545006) (lf 8523341871) (lf 8523341871)) (node (lf 1958119) (lf 738675560972320788) (lf 1958119) (lf 1958119)) (node (lf 3187075) (lf 7674728330355460833316) (lf 3187075) (lf 3187075))) (node (node (lf 127005875364007) (lf 8265060166213724373022) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388872717) (lf 1135007169977581622) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194349) (lf 130852286480432) (lf 16175194349) (lf 16175194349)) (lf 116561320149076))) (node (node (node (lf 7305658333200028598407) (lf 13086867528) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31339638579237) (lf 1144031964371599446) (lf 31339638579237) (lf 31339638579237)) (node (lf 712777) (lf 1135030259721961544) (lf 712777) (lf 712777)) (node (lf 3162371) (lf 6051198665889813790732) (lf 3162371) (lf 3162371))) (node (node (lf 810733704834072708) (lf 9297933718055750565916) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 417835) (lf 9372080991117006307372) (lf 417835) (lf 417835)) (node (lf 1843297) (lf 882790748243132424) (lf 1843297) (lf 1843297)) (node (lf 3359035) (lf 882786895388868628) (lf 3359035) (lf 3359035))) (node (node (lf 12819095695) (lf 954855490583167006) (lf 12819095695) (lf 12819095695)) (node (lf 12953575609) (lf 7822284277342989189172) (lf 12953575609) (lf 12953575609)) (node (lf 131956832239784) (lf 1130494776001740822) (lf 131956832239784) (lf 131956832239784)) (node (lf 107213659275292) (lf 7674728331454972461094) (lf 107213659275292) (lf 107213659275292))) (node (node (lf 828755251310133384) (lf 1080987066475216926) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8707854107422429315212) (lf 9371900852629469298742) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104664576181) (lf 936856485035114564) (lf 139104664576181) (lf 139104664576181)) (lf 918828892922937388))))))
set_option maxRecDepth 524288 in
private def p29272 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16da38ec55508120ec2389c0b720d9115e1a182a081bf1d8c06f417d8c36434c36940df82fa392c7b180df03fa18fc3208f711ede116c2f484571e4a40fc7a48069215e1c743b08713011200a402284731ebd115e2ac838700ce428c391873f0eb2186c15682b71e92067c81d445388a6125422b40df9ec643c47ac90f301be3d22879c1f501120104778c1471de1438615790e0a1e33c940a08f58a1df18b423850ed87120e9a875c3b1213b02f4351871e81bf035c06f46818a2e175a252c4a5093e11aa06fce911e9e43ac2ae806903360e1c11e808b039e427436586d302da1d8438386810e4a0ecc22c908d025e3bc406f80330015438687083b2a1d7034476150e9839e099c837d06f0d91439e1838256a1bb0e2486e50d18e46434430d508183364202872c5830b29438e2918525004d438685d8007800e1c8a86fc38b0a7a437602583f50749118e23184aea1b7174c86cc61d0a61435e02e90aea1ab177c86450d38e0e1d6a868c73f0eb107a60cf81e8a19f08f47a750818ab64202866c5850b6d432e16281e8a19316142eb50c78bbe157c2eb50c586f6098a861c5df0bad05f63b1817ca1831aa435a50bf806211ca85ec19b0ab60adc0e850bb833615740e8503f8aca40fa85bc37b04cd42ce1c48541074d429611e81ce82fb42cc85b8f490c7e05f238dc235019105f67b1855d033601747b890af0e461c6c39f875f0da21a340e88083055a0adc0a28029006242947928ef11ebe058c070901320ba04cc0be844508d542e63918007039d42de2b290b3207e42d609f8f24a16705247ac50b182c6011c82e50af870e156422d83b2a15b17a430d40078e7e1b42002c49f07ed000603c8f4900f63d8c2ae80731d86000c0008005000e08f484e81cf02da1b4c38387250766116422d8131058e3dc2855c23f039d11ce1c2853708760e62238c471093a11ca80cc07d203142a6214846ea14f17ac2a585309faf0e247eb50a5805e00ac74850a38ab211841d950a182fa423284fc73f0d250b66036808885af0b5c18682d8a13b066c11e81cf0172426e36686a38eaa1a8a3a9c011001a04b23a1c00d025d0ed61c583b48c3301dc1dc42ab8c4a189c09842a785560c1415345138a2618643a187610ea542661948323064a2a9a84bd0970cf219dc54550979506425633a8a84826b1264249836f0cd904c609a80190261424e313903c8b7b038407f45b98b7a145c2dc466f86160c0c33746d78ea21b5a848c54f0391423e1b582d0a11b03840974ffb8a8e3fea0d5c199006a087c0d5508b833e07ae2b781eaa1130d948074773857a1dcc37bc75d0ded421e21585f0a10b03fc22850838342081c013506d80ba41b2840c2b103a141fe00d8530a0fb15741d8c387076141ee1c38069076541e6137831ea0ef0c2418d822aa0eb013c0805073833e15ac29850718bb61a32360c0830d821d8434746e38eaa1b8a837c75f0dbd41b61c383b120d7020c38d875f0d1941a61c48045074d0e5e1c28396a0cf00d401e8e82a0cb1d7c38d5063893612b41fc5061833206aa82fc2570bad17b632685ed095d1846308865ca0bb0384080505b89f60dd433750598c9613dc31b866ca0af19ac162825ea0ab05441ac811102e5414e0a8835d016e05d2306c64b0c3a19b22fec60d0bfa14c232fc64b06d213cc3368567067a132c32f858502114146279904ca09f192426886030cc1413632583690cdd412e6268cdf0cea3372824c4d50cbd0426324865d0cbe17ac2a285308207040c00881088d07002c3418680a08f162c1ec43bb80f60eea234c64b0c3a19b424e85f087770e2c234856d077541161b98670a08715041d050418a8607c42bf503f833e0b0c0f981e8a07b0dbc335444988861124257503b8aca07a281cc277063d40de26783fca06b007c09746718c9619c237ec74f0df940ce1c4819d00a2009a818c429095d1d363af874ca05f35546a984aea05b153c02883a48e2f1cfc38b502b8ec21b023b1c56320511b1e026829f02091a1e34386c68123056404846b38ec61aca1dbc38b076d40a61c583b8a0330e2c80c502789c613b456f502586ca0e0a811c40d20431a2435c501f8a9216da80ec64b0cdd406e2c285d2a03315c41dc50178ade07a280ac19f03d5404e070812ca02303ec07b8026a01f081412e500d899e113a805c38b077540261c585710775401e0cf857103d51a6e3aa869a8e5b1dc439647478eaa1d1a802c3432007192432f47318ec21c4a344c6890e611b563b386d48ec71dc43b150018e2e1cfc3624fff86723fc27fec6ef0eba1aaa335c64b0cd53fee2c285b48ed31bbc3ae87689ff3159c2e94ff78a42149c2e94ff58a2a145c2e9476b8d161daa7f9c1a103460c7a7f8c20504613f661a78fd89fdf1c2c354c7670d513fb60d8833f04553fae147870b0ddb1d9c3764fe9871a0e3c2574fe7871615a47f2c07b07713f8e1378fde9fc30ca4193893e9fbf081419f831e9fbb053c262815c9fb70d441a78b129fb309b415e4fd78a960e9a7eac6bf0bb71d7c36445d98bb2147c2ed46db8ea21b6a36cc7710db13f4e07080269fa310a422847658ece1d927e7c7091f9b1dc43594fcb8eea1aee3a086ba8edf1dc43b74fc9860a0b4a7e3c33f04591a2e34586ae9f8b053c25c832702b93f0e0a884e306a605ca7e0c3d307ed) (q (ReplayFast.packedGroup 6 0x3afc75683df01823c9475c855d11b6074407886cb0e620e52060cead1ec6051c75e40bb880a018c74580bb0e8a15940f3823501821a8435187310e3e0ec428485591ec23a543b8c3df072d02ee03184051d123d143b8808b01761dde35086a30e621c7c1cb8509076102fe63282e7002201b4097816d02663b9c1db8041007e011401480011d823a3c7ae8eef01160f7c7a687770aca079c11a843d072a1c4438a869f0d3602fc04f8407043a3d9c7b2853d0bbe15fa3bbc2ad0eee3b02773c06d076e0b9c0228ebb8ea200023bbce8f1e8e3d340458061047a1dda745c06320861c7c35180bb0182022c11e8e8a98cb021c17347719d120f7c7a242e780da000417383b7011207d40fe8f4b1e863af47ab855d00c208f420281cf0d9a1a8c05e808b01ae3a323afcfef000f001c81f475986f61d6237ecfc907050b9e000806d076e022406b81f51dce1dc463284051d763ae40a3875f01c242340998185055a16f481f827d0d9e1bf41bd82e698cb318c23e814718ca1d7c0c5908c8ee30edc3b84ee780020f0c3b8cec11e8e3d347478061047a022c3b880e1211a04cc0b682ad0eef02e484d81cc8ee3051c77747678aba08f4369c6d31fdd1d862a383a48ebf3c947748ead1dce1d76821855d047a1b4a3abc55f20351c9605e909b039d1b4e39286d3039d1d562b581e68ea30f241e18f5c8e9f0dbc82b46c98aaa1b2239fc05b21491cf61c490a68e1f0e1c85146118c92184232fc65f20a105760a7815c82df05440b7417582a205d232ac6450ca906be0cc81ae835306640d441ad833206b20afc14f02bd05860a7816082b7053c0ad4395870a0e521cdc38507351c1e16f8fd882ef05440bb417382a205ca0b8c15102e1074e0cd81d2839b066c0e643b3870e0eca0e7c19b039d199e3238666875f0e1c1d746bd8e1e1af2358c70f0d611ba638386e88d2b1c1c34a46858e7e1a1234ec73f0d391cae3a8872a8ddf1d7437747038ece1c0a33fc7670cfd1ca63b387288e0b1dc438246f38ee21bca39dc74f0eed1ce63a787568e6f1d5439b46998ec21a62005c75f0015124639e84908e0b1ce424847038e761242180c70506011c0638183008cff1c04180400b8cfe002a342c6850015410e2ae8069080a0ec2820c56907691c76031871ca07f01a485d502d878e435a30cc38b0c31405e0ce9090a00f193484341ab8a6a06aa7f7c06920f919be279866e807300e48334fe5871a411a7f1c64920913dc627690529edf0e248214f6d8aca4102074c15701d117c632685f08cd3192c334466d8c9619b20f3c19f03cd07960cf81e487b30e341ec416b82a605aa0e4c19d0391071e0ce81c6838706740e141c5833a07120f1c19f03c50e8e1c483a287530e241d4458d8c9e163232ec6490cb9196e324865a8cb3192432c427b834609ea21ac38f086907060ce81c0830705540c146618c9219821d2c38907490e861c483a08e8b01e43a24f6380f240fa7afc36f20b13d66325905a9e9f01f48034f49871240b2792c06300d23ae2778c315061e0b4a761c42908d508ce28585c2845f08bc18382329d2301c48144e4b80e2368e2b49028859b16142d9417b859a05ec0964da18a8e43723a0c36b1fc51abe35783010e821c12369c7070da51d6e27b90448e8b067c1679016858b067c162856f03c911160cf84448df73fbc1be461b870e186a1ccc385073107460cd81d08d93066c38e8247217107ae03c819f059e07aa349c04f004d186e22e83b288cb066c85544458ade432a1dcc73f0d26020a155c07d201100060008563071611141558065077218fc7b8855b03360adc3208f6f0bd2117c30d87570e9e1b3c0e8446388ca118a233c69304ca1cfc37344459fca3c92155c0010ac60e2c1558f4887db133c22843b98002158c1c590d300e20ee2155c07d077100067b182ab00aa0004725806d00de01ac7928f491d86066c2ae83ed1eb218fc3208f711ede117415b85e90c361d5c3a786cf219e074a1f6c00107da392a1f7c6810afd00067b183c700010fb6155806d02823c921d3c7610e890aae7b1800105560f1c1df8e4b1ebe07f486842ab9ec600041df8f5f071215041e38e4b008a0e9c7ac90e51e9201a42ae82ab1ee2116c15890810da61c1c3ad861b0bd23dbc2258ef085573d6400083bf1ebe15041c483c71c9601141d283a721ca3d240a08f25099e18ec8748445055615f404442ab878e392c1df8f5f008a03847a7837b1ede0e246d18da105560ab40998467095e0f541f783ed004e3a447b6865903420874329822f15f50aae1e38e4b00d20efc7af80451b4642ec364875f0df60b9c243827d0b7a063c0c2816503220aac32e904aa1d33bc47ac50e5808a43860fa8088a1a30114044469f8ebe1a7a85ac21d0a660f8c8724ad9a0de09923acc19b21d11bfe020808882f305e409740df8ee21bfc180400181be000403d80711e4a04fc725400181be01547b190e1000201b40378f251e92157431f86411ee23dbc22e90af0bd20adc86847238ca62b62000c0df21c23d8c72590b51e92157431f86411ee23dbc86b845b0bd21c8c39f87590c360adc7928f4f00e63b0c02a90a50d921d7c3468001010542960cd90a4a16b392c03c90b4a1c33d8c1c380551eb2434c036806f1e4a3d242ae845d21c1434e7ac81491c9540ee29e85850bbe) (ReplayFast.packedGroup 6 0x465e10d8d188c2313441a18610a32b0a640e151938136057a2d1c5990b4614c28c8c417096a026c0af90fd2299463e1a484d922f2400c2fb9182a31b1bdc386518b8c9e162c25751898342067c12b5187897244528bbc29f22ed4616105825ca29b12d48a651838b42165c29845ff8bfe183c298518182d6112c1fd517f8bc243328bec4d30c0645e28bdc43907d545e61a4865ca2a313648a84225864a098411251778a9a07228bac1d703fd45ce1b9825f8c4a13dc336425b84be0c3c12d51718c4a11ba112c203044943fe1e890fea2df075416b516d8b9a45928b5c1d522d33bc412c516789e645961b9901ca2c7132c80141e58ade07928b0c5f5051d457e19e9002a2bb12542374fcb89de0d8430b8fcaa09b13dc826515b8a9207128acc21105153f2e08e86671f9605da36ec6050545093636e824ca2af189c33651558cfe1bd415c46dd8d761b723b5d1530ed605828a9c591098219528a8c34920050a3617f82110519453e2e69092a29b0f441f4514b8c0a19728a4c5452199451e2d2859b0a6144c61a39130a28702948a15145840a0dcc12e51438142009a8a0c1b103fd44fe316846ea27b180c89b513b893e0ff289cc205019144de1a39135899619721f2c3d107c944ce37b86b6a263132c88e512f8ad60792896c5cd06e60964895c07504b944a60ee80c504ad449e27680b702ed44961158549038d448e0d882a2a24310a4236440f87a2103a88fc0eb0549149e28c8526a23b16a4801511b8b5602ac118511980f6404a810d021081d26661af8361133115b62b683b4a22f0f445d4511581de05723b4c769051d444e18a822ca22310a4226510f8b2225aa886c36504b9442e14180dea21309b406f51078506089a882c32b0976026c07a8160a207031c12e51019fea157c2bf46a58aca07920a5c6a5029543fe1f490fd8e561ab287dc3d9095d1a9635486a4a1f308ac10485b2a1ef11442268761809e1d82293c5270b6543d64c9809b11a143ce0ea8256a1e32a5c2e08afca1d3150c0e150e595c2322c04d8952a1c302dc51550dd8a763d5a86bc54300860712239c03d208a40042394fd380e63f4a869c55d039d43463608f56a19f0dd427d866c948b29140ca8a5aa19713cc33650bb80ee368a85cc5e30afd0ee61dc86d0a16f1bac1474ec5805a0f3476250ad850a06a282dc54f20b5415e0269056a15707c40e350a780f20b0c0f450a3809a153414f81c6a13b012c1d1509b8a9e01441d450918dc6099221ac0e50869421e015907d80ae020a833c02b0105416e02890ec9d8f0f6c1cb4399808e058c85885bd086e09f47638398a0b30a5c07f444b809e112a232c55708c9415e0fc8543052e071a829c5570e7d41161439044a0a301ec3b1504987b6411e29d8396a08b14e40d647718a761dc27b0c55500563d8280ac3d30b193fbe13782d49fb31c6434a80829f9301dc3b14f6b8aae016c1238f69810641c40e74f678aaa3d86201906c9ebb15c40f34ee780c23b9a7abc0350432418201dc03b050a06b27a3c54d038d07be037804303de02227a2c49308dd3d0e02180889e4708f450f4f218c16401a78fc54303893bd606b83fc9ddf00f429d8ec5050a3b1e38c868703593b1621e83989d83153c0e34ebf861e08c275ec54f03891006038876287f70fec24b84008da71574034823f08061b4a30dc2550ad64052033c0670c353ae62fb85309d630d8c1c147018dae1c02031c0630e3a090484e4e8784ee401a3bbc20d0a611d9e28f85b28ebb182c226473989fe065a0e9c4cb0cb10306263844e817b01843ae40bb817603040e9806f201202f47588ec103ea022402280410e7102f60e9806f2012030405d800103ea159404481e70052011401f8041046a02f43b3840502763bba3b3c0c103a607d452a47398e721d9c320845308ba04ec635843b1de91d9e0a0813b1dd502f67918f211d0e1014031808b07be1ddc05e473982763bb2390c0f901d1074e06080bb0d46074c7588eb91d821d9c3208ec50aba019422e83b30e421ce431f8ec7056e42b23b3ceb102823af23a8c383060a0b420e9c0c1017600043a881d30ebf101452a41d3817603043518f231e8e3d3402f819b047a035c747808b028204ec7ab8eef0c8201047b481d31eba0e1401b84730e221a7c005810d01711d460fe8751080a3afc3af81411e851d7e03187670ebe3d2a3a8c1fd0d461d447914f1d9e3a274c0888bd89e3b045408989b492f3296408989789dd30c0c16d47519e8e017c7ab82af0ea13b9e04586ce9d5b01146cfc54107491d467738f4c8d9f08f439240c180021b3c06086a307863b02367c751008a074603790e0818300043a880450176074435180c11d5a0f0c0e9c63f00be3d1c11e8ee91ed6367c15b81d30d9e1ce409d8eef089642b47b44ee98ab618fc7b541d1800202ec35180c103a23ab41e1805f1e8e0abc773c23d039a1b3437190b69d7f018c78e87671e3d1d7e157875e9d5b0f0c7a64b159692047458a4e95893a141a745c27501d13a2628483969cf311746314d9f88ba117c7b54c658e6e1c523a8c6a30ea11c7e0fa857e8897112c7eb46a380e20eda350c4fb03050b9e279850683a30f0c7ab40c187863c8a05fcd9d1b3e12ba05dc00100da0b9c0088029008a00fc0208ee7025e04cc0b682ad18ca02fc0c280bb1cf2))) (q (q (ReplayFast.packedGroup 6 0x50c09c8d991af60b0c09640b58f0a0c2418d82310ade465c05a87a70b0633c43a388011b251d1e2b787a70b0633c4184831b04621e1405a91970e8e07cc0a48d988e8f05640aa8a0b0482032469d459581aa33a22c1c98b06120c6c11887850ade02d42c191970a6a06ac36187470b2a0f84371880904d20f6c8cb815902aa2b6c0648d4c95b70c2418d823115b60ddc0a981550846065a56dc15309460c44872901d21e1262e3d38309063608c43c2856f016a465c0148d1919ce14d483086bf0bb6262c56d8d1d00b6119256dc1f3151f0524691498b86120c6c118815902aa46b450547a786120c6c11887850ade02d48cb87a71a3214d402285830052418436187470dc616548d280d31012344a3d3c49b095a1e1402283ff06120c6c118856f016a160c8cb87a70a6a06ac36187470dc642d42ca91a51012034c6a34809848209923d3c0451b361d261f18087141d02d68cb8da90a6a34bc0d586c30d8a1a6c38b80b5008a013c68581451aed1b2e064902e816b34bc01484ad02a6126c0aa83ff1c0a0f8c54788f513160e5c1cd80b51a1601040788d76816b12b4251849b09520f0404f8e11016a3f24817456f8f0a0c2418d8231095a055c0a9849b02b240cc02683ff0ade38146978d7707c6087447a8a0f036e03bc54f456f893612b40ac815720660ffc3c2804d00860c2418d82310e9215bc6928ce71a2a14cc36587ff1a3915be0ac8155043a1e9c1f18a8f0ade03248d5456f951e128c18881e70ade19c456d85c115a11e9e10e87a71b6e1ffe2b281e68f4f08fc5054749809a010c0ac8157206600a40db87a7043a1d2467f8d6d0ffe36dc400c23f0aae016c132906f039d1ffe0ac8157206607b40a18de68e9308740a983e30a6642d454788f5153e1d2411f8717073603d40f88d608f4f0134021815902ae40cc6928ce71a2a14cc36581f11a391b2e11f855700b6073c36587311d891e16184831b046212b40ab8311093605644048801033a0694819880f233e009c1ff838b0f4e1e1410e919b1a5e34946938d1d04b208fc0fd8ce7078220823c2c49b095a0ffc18d8153062234ac71081f104b2370c11f882501361e123d3c309063608c4400815902ae126c256903307fe467c40483110ffe1e9c6958e211c060f7c70c919d0fea468e06a825ca33b090441ac0d51aa11e9e184831b0462126c256815902ae200481983ff033a009c8cf81a510120c448cd82590f4d20064048309063608c40ab831102b2468c41a91970ffe46bc12e8259033e009c1c488011a5646746d251afa32e055c0ac87f5235e1e9c7108da5047e370c0cf919d004d1e9e3fa815902aa03240ab81592356067c01383890f4d46be3fa815902aa34bc8d6c2410192344a8cbd1ad232e34aa41ad1a310120c2418d8231095a055c188849b02b20ffc1c48027033e09648d491ab0fea46b441a8d2aa35b086410e8da4a35746ac120823d1b8946ae25684a3093612a469e823f205d46a60ac81550191468e4048309063608c425681570622126c0ac81551bb6347c6ef8d952346087c1ff8389004e067c12c8daf0fea091c0648d4090130c2418d8231095a055c24d815902aa20246ed8d1f233e365410f91a307fe0e24013819f0a4a1e946d790290356375435f855d00d2176c0e782350192200c05b8d40a347365410f815702b21ffc1f18dcf0712009c28e83a4a33f347c6ed8309063608c42568157093605640ce9033101e009c1ff8dcf07160f8c6ea887b078207ec67b48359a3a344c68c823d04361fd2407c15702b2468a404c80906120c6c118880f095a055c24d8159233e086c10e8d19033a40cc01383ff1a4a0e2c6938835234a34a48d3c3bd10f520d610e838b1a4e05640ab821b1a3240cc692849b095a0ffc68e831b0622469c12b8d13106a08f42c88824a34f01a42ae80d319ce00c41e08f68906b347418d83090622126c12b8d13047a400c41a4f6982b2055406482351ed1468e0e2819d0a36009a8cfc309063608c44078809233e126c25683ff23461ffc400c0d523491ffe0ab81590ffe200401351a5a34a0f841ee8d24a34b34a41f18dfea3470c6c0ab831102b2055412b87f50f4e009c40187a523461ffa3d3c155100a20043d391a3816e351c1f18d12a33f0c2418d823102b2055c1c480270a3a203c256849b074a467c1fe51a18c4a11aa8cfc15902ae0e24013852b0a4a0c6c18885e32333175c06a825690130c2418d8231101e12b40ab84a30622126c0ac8d2b233e009c0ce851d0a4a14ac6d282192332380c8148e0f10060e943fe83fd075a20242f185d30c4a19b28cccdc3033a3694695852521ba1afc2ed91992052383a8ccc15902aa15740349198a33f0c2418d8231101e370c695815902aa0e241c58e031c1e00dc2ae80692342369410c853b20c2467c35f51a19b860e2c70780690aba0e2470180370a3605640aa81c503f634241e080830d1a467e2ed9199a14a073c38d8d50901f055c0ac819f004e146c4078d2b233a46646d2519d8712380c29d8219006e0e2c70787c703ea34241e0919c901f126c256838907fe466c24d84ad07120ffc10d8801233e34941ee880f1a51467e10d838907c60f846ff880f8bc6203a8cec05d21a1466e28d83892336087440083e32332366a8cdcd19233307c40e247f582ae05643fa87f3004d) (ReplayFast.packedGroup 6 0x5246f2863f1b9110ee1c58dd50712373c251849b0952190431f8de3089a3794235843b08b622923d3c57f03f207ec6e4814919ed06de01d80b5036e067c6d7819d1b2a0c2418d822b0a5614f40ab81530622126c18b87a70bca16d432e86410c76180c3028dc905a6379408382b11aca0a1441c47a7833a0c2418d822b0a5614f424d857d0b6e16d483190ed0f0b180c32e41b7836e00ec3a380b50a7a1f641e1857f0bca37623a3c15702b2438a38fc53d0afd1c661e6868f0d1a1cc483290bf205a378c31d8de481a70964064403b8e8e373c01480b50a7a0c6c18480d30bbe16142af871f19ee010c020822b1b2a35942db853b087a0f6c1cd87190afe1a1c0fe803b1b911c7e069855f016a14f400980150b0a14c43a38dcf1a3e0f343b18dd50e3e05143c28d648e3f01741e6868f0d1a1cc483290bf215e378c2f58de481a71d1c6e780d319ee0f346ef80291a3e054c25183110e3e01346ca853b0f0a1a3c398902b217e0e5c8308de30136407431d8de50cca25023c2c157094612a40aa90871a82052409f8fc91b9236040bc9013058e11aa38fc0d30a9a33da069c7471b9e02d429e849b095201046b2844f087a1e142f280d30aca1c7a069cddf06360c446d7825901a63504123808714491e163a38dcf0082359421e84a90936113c68f8dd920c60f7c0438a62835f180c22840b58f0a02d40d78dcf0e8f011467b804f0a9b05146b241af816a347c6ed8785095a126c254839107c60ffc0d7821f1b2a010c0268cf71aca113c1e6843d18b106be24d84ad07220ffc05a8d1f1bb60f8c3c28309063608c40d78043009a33dc6b2854d0b2b050c6e4454d8b2a15340fc91948b2b35941c8849b0952378c22a8800835f126c256839107fe02d468f8ddb07c614cc3c2802906120c6c11881af19ee36541f1853303561b1438b8397078206de3b18dd4835f36540a988f5005201046b280ef02a606bc36287170e8e0e6a05ac78506120c6c11884ad093602d4695859507fe380c0db8d090086465c3b18e0f0f4e35440698e1907be0ef456147a781b6383c70c83bd080a2b12391c0db1c3106de05a87850b2a380c0148d2b0e46369402681b68e474374362909f0ec6383c02e83c101051656022804f1a1206de0a28d72816b1e14184831b046202d40db85950936011425683ff0e461e9a3a3c0f111e91c8e254849b008a0104227821d01b64694561848515a51656184831b04621e1405a81b70f4e087450b859507c633fc02783db093612a47b7872308a116560db80b50f0a0c2418d82310f4e285c6d18d03043a00a454f874703561b0c34d8595013f022c04f4a9f895a126c1c883bf07fe2b0a50bc21d06120c6c11884ad0946126c1fe8d0707c2141c2808ad48f4f12b424d8ce7008a010c02083ff232e1e9c8d28d151a4a126c254844f087a2b4a3d3cd151a4a126c25485e30ec6349c22783bf087a31ba0dbc0b5036e1e9c6d18d268f4f06dc3c283c700520174041868f0e6240ac3d38d190a6a285a3d3c15702b240cc02687a6942f465c8308d188b0701740ac81550192095468e856f8aba3da221fd071210d06de0db85351eae1b1484f80b50f0a00a40ac81550ec610fc868908700ba016c6a4856f1b7510fe2c183c70612087418d82311c2a0694184849b062e12a41e68dfb009e0aa46b78451051210fc55045838a6a3d5c361869b043a00a42c1809f0012022c8688641078e05246f590bb1a89283e1e383cf1c15160e184831b0462160c02783e1043a1c8c0a28d708e470f6c7b7830909460c442f186410c76413c1c1866d15f62af433a8afc8b070f8c10e8309062246942f186410706379c1d3c37b157906de10e878506120c6c11884ad02ae126c0ac83a70b061c8c819804d036e07e41ff8a0f07c6379c0a18d6c941f054c47a8a9f093612a450780f5089e2b4a507cd6d079a2b0a4c5c5f501ea35e2391c21d01020c2418d8231093612a40ff86410cc236ac39183db07c6366c02784511edd1c8e256849b0e460ffc02781451abd160e10e80b506120c6c11884ad0936160c50b85e307fa00041f08a0e8b07087405a8309063608c425681570936056481983ff0b0520062208ad28b07283c8d285e3142d15be12a80c8874f05241d381f103e636621d3c0b50abe1e14184831b0462079c2b783a70b8e3db22b7cd991ec604fc6bd43a7802a0c2418b804d0a8643a483983a70bf60a921d3c317095211148ca85f08273034412e40b5863602d411a8785061208c409c80290ade0e9c6738045008634948cb8d190a66160a3a4d02b0dc10e9e10e82650dc20e9c81590b503561d1e3a38051008a33c23a3ccff0086366a2b7c4ad093634bc685821d008a0ffc3a48e0482730c6c18880b504b208d43c280290272465c2b785350b0741842b8d0910d8504e618d8311016a096412e8785061208c425681570936056481983ff009a05640ab9033046a00a40aa85710b0620043a3821d04ca1b841d390b51ada04e40a18d871bce0b0c3a947479a4a0f043a3480182b2055c81980830d1e1a4439886e304ca08743d3cd251a2a14cc76245839a5e381410e83e303e2283a2b8c15902ae40cc02e87470b0615c470847478ae2349a2c1c21d04ca1b841d390b51bf615c62b886188adf465c68c8da904ca1b841d390b51b36013c6af815702aa)) (q (ReplayFast.packedGroup 6 0x694017822b01061a3c34686910e62419439b90471a4a03b469785850bbe16d42868d1d208615747b48d1280b300ec0298763016a12b418d8309093600ac36581a508b608ac02c83f91bf640ec30dcf611c09016602c86cb06120c6c0d2822b141a2b0c1c4830906360694115815702b2186c3fe80268c370c2418d81a5045600ec029876302a6013c1cf88f3158e037430d80f11add186e015815902aa01747b090d101061424347902b035203247b480f51ac235dc0ea861a8d97014c3b180b5095a0c6c18484a3093612a4365822b017e025602e802b0a7a3d840418da90d1a16142ef903b20ca16d4831850d01291b2e02c802b0076014c05a8763095a055c24d815920660fe446e8a5303e236ec02d80830d1e1a3434c85db013e119436548dd80ba12b4029849b02b2055c81983f900b200ac05a80831ec21a3c34c809f11ba1b2e0f8819d02ae0564365903b036621ec01348dd895a014c24d8fd48d9712b418d84a30622126c254815902aa096436540ed8806106204ac05d11b9016602c868d20ca176c347803b0432083c0158053016a1d8c29e900101da3d8404a8da90b0a177c81d85b520c6143446ecd93208615747b48d3a8a1b0e24184849b0ee241ca04acf61070e1cc4107802b095a055c0a984a3093612a40ac903307f240ec70283970a12143429b906d1c4610146bc902f1aee3da46e281f1012903b63988219041e12b40ab8153093605646ce903307f237ec81d8385072e3844286853708ca38546dd8d7903e235bc04ac8dd012a03b2800c0530ec612b40ab849b02b2017402d8dbb1b3a40cc0f88fd587f2294a02cc03b0432083c3b1906700ba016c02c8dbb1b3a36240f8880f1ec601341cacdeb028635ba076c7310d0603b41ca445b8796116c86e4e258bee17c2704c19f143535c61e683cf1bfd355e0a48de6944b33ac0f98cfb215a1b0c371837b04d1286e29e83170952161429886410c7e17c24c5c04f1ae1235e6b881431bdd1dc62fb865c88b740043b8443d84322b0a029c98b007602d418d8309062214f42f280530456235c685843d0afe07c40fc8cf304b23f5221ecd0b02b2055c819831b062215942b185610e8e33cc12c804d047e33ac6888d0319fe128c24d84a908d6113c21e845b169d235e01d80d50636262c188825d016a179446b85652356389451548d79c1200ec06a831b13160c4412e815902ae0c24029822b20660e9c0ce80b50bca14f40a9849b0952355c71281e72356403401381bb009a113c835805b11ae286c0418a250d1a03d42ed8d7720a634ca835cd1d1b8a36ec56d8d3ca01b46ac3e64e2593160354704803b06360c4412e815902ae0c24029822b033a06cc0f88027235620826abc19d02ae05641c58d569c1305640ab83090636014c1159033033a02d42f2853d1abe0e2c2b18d57804e06cc2bf4d3184b246a21d3c02b00623492029c98b06360c448d18d572352262c01d83a72356014a1d3c309062234c20d7c12f05a9014e05a81af074e014c20f87631c12357c50f82f903fd38260ab84a902b206746af8821166e009c026900d1b5b120c5994d5780a6054c0aa841f032d34c62b281e703e60e0a029c0b50bca0c2424d85b900a61972691ce151c461c746ab4d0f9a4637ac6f38d9900ba117e29d90d0888334c470490dd1b59014e05a85e50b7205640ab853d0b6e14a42958027005206bc0a9863b0c0a180c32084410aa2040c0294441816a06bc1d385e5131600ec18d831104b203548d5845f1c4a37146a9855b0881117e22f85570882016c3ac8d4488bf36dc1e68b388883015c39f86d1213e1d8c6af8082835f179429e849b09520fc43b083a1035e16e21d3c98b1a16339c01d831b06220e9c67982590aae46a4674808b00c21b3c20487631a050e9e01d898b016a14f42f28ce7088216d428f857f03e6339c01d81f119e208641d3444199fe342c29e831b0622126c254845f0aa233cc12c823f20d607e48ca90571a1e33ac22a8441144941ae2f2855119e63f5611f8cfb06120c441c1837b1655154618483170aca07c4874880f03d2181402682eb0549117e68585e51faa179467885510432117c1d3ccfb06120c441c183a688bf128c25481f3088a429c6888cef08de117c5094fd599e20864685831b062233cc12c823f152d154667885510aca158c6798d03047e01a486e8fd5039d36ae320865c931702d42c285e1131636aa827c02f00563462816d1570ba536ae29e85b50abe0c2425183110936174c32e863b0cd935e602691768bff17fc32e4d6d80ba41ac8164a9f8bc243224c5c98b016a128c2af85e10b0a0c4454f498b8abe02d42c285e106120c6c11585491ada05640ab9033033a126c254863b089a19746bc802713163fb42bf498b82ae054c0838883111e20fc4c5878e9af3157c0ce801521b535b60ac81572066368c6af8d03077e33fa6afc3cd078e37ea50bc547142d2b6e045840900c52a7e33685d294c7013c2de4a1787e245fa47ac05d076520062c290728f4f373c0db8dd88e2306ec11541b78a8e0fc41d2403b9a3e12b40ab849b02b200ec0db802707120e2c6e78dd50e2237641fc83df234d1c4668f815902ae00ec0db80270712373c01b838b1baa14a43a380b50a7a0c6c18485e5077e1e9c1158d950b6e14ec1ed83970e22419406d8cf7205a) (ReplayFast.packedGroup 6 0x241198cf300f233bc22e84a309520eac2368ce719ee0c6c184815503c208d41208d0b03ee08c4684821d131e02dc56e41f78ad62a7a0f0c009046633cc03c8cef094612a41d5846d03ee075c0f0845d19ce33dc18d83090462342410e8a1283c30c6c059831104ba00240eb807919ce33dc00681e107e210f610c915b19e10fc650b8cff077e33bc22e84a309520eac2368ac883c30c6c059831104ba17842c2800903c2075c03c8cef08ba339c02a801b001a0074184849b041e08ac2a481c707e217fc2d943f187b60fc467f8037077e027c34b869b20ca1c5474483b283ef002403c8cef08ba128c25483ab08da07dc6858409169107de25184a90756002403c846d19de11745a48cef08ba128c25483ab08da07dc59a4233816600240e583110636095c67b823d0aba339c04580550d9e10142048d071a1607dc2f18b3883ef0eac6738cf706360c2425184a9075a178c2af85d9219208c4684821d23422a4a0d7c15702a600b482790591a29034e1bd8866810f018436740098076036c004403b8076021c2b580b50b0a128c18880d303d2177c8164139880a21fa069c00903ea00ea043c00900760c6c18881f50aca04e40f340538c5a0b5201dc0d3063600ec05a831104ae014c8d580598b0a431a029c03b04660c4418d8257035e0c240fb822b00a614943f9821920523672029c05306220c6c12b81af001212b40ab849b02b210f41fc8059010e009a21ec15702b20e24022802684670c4418d8257035e014c004803b1a4e3474689823d010e1d1c8144087895a126c02283f9010e288c50f8415144106be029800900760c6c0ab831102b206bc0698257046634746898405047a288c4138087004d08ce188831b01a6095c25681af061207dc1158053001200ec24d83c308be0fe411983df087a364c7928d3b0aba1014045823d21d5117e1e1815702b2011401387fd10fa08642028d3a8467366c6a38db70432101411e8a9083670c6c1888d30835f034c184831b03ee08ac05a84ad09360e241fc805300760c4412b81af036640ec8d541f780a6002401d80b5095a0c6c0ab8311093605640ce903300860fe43a3802700b2034c12b81af036643548d541b3904a20a41ef84051a8d06be68e8d1301db101411e882881a7034400440598716002401d8d271bf60f7c068838b1b760c6c18882571a9208f441240538012055c0ac80531c160e2c02c8095833a010c01340599b7e34a4004803b06360c24188822b0002086406882571a9a08f450580870fe9014e6df800900a634a4004803b0aba01a40ac81550192353411e90a50d9a1b8c1328267041e08641bd80011bde010c0fb880e80a70c6c18880d104ad002618d831102b20554029805901a6014c0048d070ec6382c02e81b3007634a418d8157061205640cf8095045600040d781f31bde235c0768027071237fc1e0845e81db0174076804f078237fa0d7c0010432382c0cf8157094612a40ac87c7004e06bc7b1844508ea362c70f8461142506be0008e0b00ba37bc50780ed8432020c868868f0a7640ac6ff90ad1315025602987630012341c70581b30aca016470d855500ba055c0ac903303e237fc0f483c101061a3483288f508b20254076874500ce362a076c15706220c5c0aa81ae812b3d8c2228d8b0e1e387a02cc059016a161402987630bbe157c2eb80091a0e382c02e81b306360c4404a82570ade36fa04ac0b50b0a014c2ef855f0bae095406e405980a61d8c0048a0f1a0d002607681b300b21d8c05a8095082a002423383df1a4e237411944679bf6017420184051c0a351c2c285df0abe175c12a856f1b6d002602c80ed0366025420a803b07b61d8c05a84ad0636055c18484a30622126c254815902aa0e24819822b207608cc23380bf1c22086436584070dc21b9c6a486992056427c06481a901060964004819f013a009c077804f1add119e25684a3093612a40ac815500ba100c2028da9205e08640648083046a119a119c8f31a4d06ce0ab8159209e40cc1d3409581da1d8c04a8d27078a014c83685551a5e160c06e40958ec601641ef809501da37ec1e280b518ce177c30d409581da00ec0298763016a0c6c0ab830902b240cc115815902ae40cc25684a3093612a404a80bf0432283c562409582b2055c81983c5158a086404a40ed80b20f6c01d8763016a0c6c0ab830902b2339c68183df19fe0e24819822b19e240ec10c8d0b0806200c013804f101233aa02cc0b50076014c3b184ad02ae126c0ac805919ce1434678903307f233fc076903b0bbe06740ab81591132009c0d98a6681db340c1de803702b2055468584030aaa2b6c0768ce90e6a1ccc06487310e9a08d411983968a1b0c2418d81a504560164673803b043202d402987630a7a2024675850d1a06055c0ac8d0b08062b4440188050d26418a404c309063606941158ce70076086401a87631a06014c188815902aa03ac4048d0b0806284451280d381a60372404c3090636069411580b500a614f4286c5850bbe157c81d85b520c6143438dc309093615fc6d581fe80b3014c3b18a0f00b11b2e0ac81551012099438d8d4880b31d8c02c86cb1a4d23ce2018d2e8d9701740ab81590d96346481983a71a4a020c34786910e621cdc1cb80ed0a1234bc83688dd880a160c68946cb80ba02d429e831b0612)))) (q (q (q (ReplayFast.packedGroup 6 0x45e2a482290389032e0658008821f091c20480ed962a266a05ac15702b214a429580268077036c06b803a80fb159c2eb406985d604b2033c0b501da019c6a8807700d6043a033c0ed016a019c6c7806d00f6043a033c067016a021409f8d0880cf02cc03e8dc300ce380c05a800d00d2386418d83090622376c12b823d01b208c475e9197141501f607680b500fa01bc087ce0f078e3422076c0671c0602d402a800d00d2386418d830902aa03b4684811b00ea01f403c8d511c1e363c1c380d91bb608c4695802b210e022c347868d20ca04640ed81170f6226d408786828233283475e9196822f0e1c02a81db03ae045c34185110e26207208bc11702322c4c05b83ae823701a470c88351b8603b468480b50236363c03d8e0f0aba01a470c80d91bb634ac21f873e8237370c0768d09016a01540348e1901b2376c695823d0056421c045807f80161a32033c0b500fe01bc68480311bb601d46a8807d1c1e046c02a800d00d2386418d830902a60564041868f0d1a1cc481590650e3a38840338509072e0f6c2f18f6d1b4a08b483080b1232d019e05a807f00fa383c08d806f1a1200c402a80830d1a419403c80671b1d01fe6ed811b016a01546e180ed1a1200c40d58e0f0aba066c0348e190216035403f41ab9bb6370c0768d090062046c05a805500d2386403b807b1aa2363c11e80830d1a0364005808b1a55066e6c780731aa20ee439f411b81da0f3468440ed80d21c8a05ac0691c32025e06c800880d301a404b80d71a5501a668483cf02b2025c69580ed0096054c18d8069061208b405883db1b4a376c05a8d5100ae00bc1c48ce5029a0c44041868f0d1a1a4481585db0dc61cdc08d8e0f083604e46e18257214a08f428481cd04ce09940d6826d064a0d3c108890701be12e4353815e8273055c0ac819f00fa009a08dc0691b4a00bc05a8d5100ae020c348873702b2025c69580ed0096054c18d8309045a02c41ed8405083103b60348da51c0614ec01e8413093612b41fb80b51aa2025c695815302b203b468483cb00ae020c04a868f041e1cc405880471d8a35ca076c31b0612054c0ac803f045a02c204ac53b007a1b048304069812e34ac0ab8159033a012404a8dc3023604e481980271c060e2c70780690aba03b40658d0900623da2076c0971a56056402481570272376c0ce80270716383c04a8dc306360c446a8825701d904e609c8e0f023602546e180b51aa2376c18d83110166101411e8257166104e603d80771aa2046c04a8dc306360c4409c8ddb04ae3c8a09cc11b012a363c6a88dc306360c4418b81f91bb6095c6f882d1047a0abc589411b82360f3c684411b8236025c695804900e2383c1de8e0303f63c7c0558eac8237025c6958049033a055c0ac90330336009a04ac15702b2046c09c8d0900de0254819819b8716380c1de8e0e8273046c0ab8159078a0f2c7078e0300fa40ca08dc11b00ea01bc03e80791aa234246c781390ebe383a09cc1ed0355046e04b8d2b009206740ab8159004e0e2c70780b50272354205ac097019a34aa04bc0930d263544342861b08b6160c68486931aa2104c04980b50056016c041868d20ca176c347819b095a126c04983fd02a6055403b80731c1e363c0f083870aba40fc1d981f9023a046c4bd88cb012e1a0a30dcdc300ea002222dcda508b6186c70146858b06342404986848c37150420984ad0936024c1fe861a88b7160c684802b08b6376a2c1c6931aa2024c2c1409582ae056404a469381261a4c6848697080a383c03880b48d2f1a5c6e180b3082612b424d809307fa0c6c1848153062208c46ed8257047a242459f809b15211a5e3498d09012601bc05a46938166104c049808101b91a1620984ad09360ff41e58e030a82186e1d2800d0169143e1238557080e1c92005c19b0d3e176c0e781cd0172143c08b800a8bff13bc0ba458380d602d22b7cc65072d14366ec8e1b08ca36fa22fcdd90806375221ec1f7080e101470843f180fa3d721f0c70b06f907de25684a3093612a46a6902f080635220f0cd8f035704f46f84099835615f404c8ce919ee0784184831b046203546738d09043a12b424d8d0707fa0f8456b41ab8012003467b809919d201d4184831b03c208c46848ce7043a01dc6818cf300e633bc0aa89711e3e33c40d586bf0bb6044481f41e18012026467480771a0601d4679855d00e633bc6738cf700aa00342518311062e12a40f0821903ee33c40fc8cfb05a20abc1f885df08da117460143f199e633dc685823f0eb10786004809919d201d46798cf700aa08cc685855f03c108ce11f8ad908c907862ef8585018a175a04cccf700120784681807d00f60c44059831b04ae33cc11e8099087a33bc673800d061208cc0fb8a0b07e208aa21eccef19e60c4418b8cfb05a20abc50e43f1a0ae04ec6754233813233dc00481e11a0601f4679823d062202cc18d825719ce0c241188d09043a282a04cc09903c2340c67b800900fa33cc11e807b19de0c44059831b04ae0154184823319f607e431f82f10456344415b8a8c846708f467782af039a1b3437190c4813307846818cf7001201f4679823d033601ec677831101660c6c12b8ce7011601540a9831702aa086467881f919f60b441578819132e240c0e680990da2043434241f7841e10f20f0c0b301ba) (ReplayFast.packedGroup 6 0x46c18d81530622056402a807b00ee095c02e91ab005a045c11481f901620f6c031803101061a3c34687310bb61d341cb850d0a12073c69e8dc50a16101c2e140639b0e04f46f3405d8ac64352016c05d005a37fc2868031077101760a981591b52381401780950106083c34780b10e624122016c15302b200b410780b107b6017423286cd0da21cdc84f84190106101c0188d4680bb364c6db802f1fb2411a016c2331b2602546db402b810200240d780af0236000c004805d005a015400d801d00ce14f40408d270056020c34685db01ba01d46dd84651c2216142ef855f03d9017602a801d1c1604e403d80771b1601fc09e8dee805b0f6c0048081035e002402a80030236019c69381430056020c34686910bb61cdc02a8e1108ca10646dd80750879000e02e802b005a000c8278d1520ae2a3a001c067015e01740cd802f0062000c08d853d036600046cd838907ea033428980bd080a018c6c98da9033e15942c285df03db174c0f085b28367019c057805d0062046c0a9815904520e1c05883f50aa636dc05e80cd1a8d066e017803102a605640db83a71b360fcc22d405d80ba02bc033815302b2066c18b81b3036e0fcc06780b1041e08a4041868d20ca07b404a8d470e3a38120d9c317033601741d5811b015e019c0d98387019a020c346906503da0e540fb843d0e3a386a1cac05d01061a3c398806702a6056483683b10aaa083c05883db07ea411c702438783e2045a0d9c0cd03660eac83681f7087a1afc6df43178336019c29e85850bbe0c5c2d980ab0b690c5e2af80670bbe16140cd805d015e14f418d81530622056418b839501061a3c39885d7046a033412b9073070e02c42a883db07e60ebc82383971a760004284861a875f0e2402e80830d221cdc033853d0b0a157c1ca83ab1bfe119c20c438780ba020c34886e3070e046a1cac01d20fd0c5e2af85df0b0a14b429783ae83c3161421d41ab8abe16142ef831b0622417c004801b0a7a157c00e85850a62177c18b84a9035617c42fd85f7215641dc2da41ab803614f42af801d035506ce2aa855d1b89066e02e80830d1a176c004808100ce050c0cd80dd00ea01cc2868f6720ca176c02e8dc51b2215741d9419b80ce00240a1805d01061a342ed811b015e14f42f281b701aa066c2b2805d01061a348328f6d03da1a3c81583ab0afe07cc68790451a4618ec6b6844083370eac0cd91ab21a5050e00d801d0a7a16142ef855f0a62174c25183110c19046e0578067023637540a181e11bb2111421f8ddf0366002422f83948367019c057811b1baa050c6d081b2887f019c22281e1015e046c6ea81430aaa10fa22fc561003600746ec853d0612128c188849b0b0a177c29881090a0e18fc30e85010706412a222c02b0a22347a21fc45f20d90e566f2855900ba020c836868d080a41946a08073087d078603380af023637540a181b70367373c018805d0e32020a0a1c3c1078a1e9a08dc11b00f604fc6c0411b871602bc09c815902ae009c033800921be373c1e6819d1b2a14ec2888081076e1f640ff811b0732153208dc4a3095218fc23740af801a002402580af1b9e0f340068009008e02bc6b280491b2a019c0a1811b0b29050e05781431baa0034004802900ce36bc0d98ddf1ed603346a041b38ac600343608008828700340048047015e35940248d9500ce14f402e81431b92046c3698daf1bbe06cc3648d40823707cc222811a815f0034004804700520c6c1888693015e159436586cf0e1e09740f381f3072a1c4c0a1800d0012011c0148d7703c234ca389cdf31a8a07862aa81e087631a3c346902b20ca0ec4284855520c236a2387c00d0dcf033400446cf801a00240258d5e8d9702bc2b2800d0012019c360c53d0b0a177c36540af815e1a4c006800900ce14f4369800d0012012c6db8dbb078200a46e281b30aaa078469e40af8d260034004804b00ce072c02d8d5f015e1b040d991ab0d9e1a342ed8465039e157470846cf8052020a360c5e5001a002429e85850d9d02be006800900961a4c6af81cb0092019c29e80810d8216142ef855f0e3602ba369c5850bbe1b3e2af86cb815e16140098015075f0c2424d83af0ba51b060e58029001a06cc35f8d491a9a1b4c6a946bf80b6072c041868d0bb64194232850d20863842057c5b3015e16d20ccc4a9001a158c00a8067094607cc7b18e09033211bc8044697825a11ba349c00d0ec51a161ed8e888c37101483645838a7600c40a9815901060254347820f0e623b1c058455780ae03346a4451182a60564288455387e60fd46ff4461895a054c251849b0952056405f84611bf5144e0a981591a8e118469d4511805200c40178dcf1b2a11861fa845b845202c221fcd810e1e37921d9d03f022a0eca21dc30909360ebe08484a3062219b21c3c20f04c907b669d871d1b510786204906c83b7155c23281cf048e35020e6c5850ad217842eb41af80ee037203fcd4d1b1634a46df81af0056022c11e807e835f020c84381ae835b36fc11e8d4c835716142ef90da833741ac6d741178092045a0ccc31b06220b14895844482370c44251819b203a377c7b18d81033215940cf853d062e12a46f290190c82154c3328dd508ea378c2f8838708c217a429c811a833715940cf843b1435046e28988b90b0214c208cc63705b5)) (q (ReplayFast.packedGroup 6 0x189c16a474589f204a40c147198d621c6239fc36907051cde1ae835f14051cd60a786ae8e6717243354681897e1a02398c4bf064e1a06078815c8cc319248678f5909f6159c34042958c920cfc14a822d09360a6433047258752426c025822a8e47148c29485d28e3b1bcc15c460f867e183c2d7865a8e370cd47ee4511885e187c2fd85108e331db432a471580da04b2389c3150455052e19a814b1fb91c3e37986a68da709bc31382d28da3185433341bd837a02ba0f2d12f03ca19aa367c06f03d10ad61b982b48d97189c86746c98c5a04a416a46c182220af2220c4d308811afe27790548d7b07947a781e300f211c2338c2e3148118de31b86708d67042c0b946a18686186a34fc5a901691a4e30a85bf0ccd1a460d8822e856b17442e782b48d1f189c09a865c8d1b18140e741b98c1206e415346858b5608ba031cf590b8a018a341c5a922a11a067f481088c6b0694151461b8b4e3f8a306c1a308c917ae249913a8bb7193c104831e8b870cfc0de8609054509260a88fcd0db2092406f45b18c2a433a2cac6b30ca9091617f82450575160e0ab82711fbd089611286d70d59156603c81e68aaf13b482a455586a20d4c4cf45538e123f347b88cb68aa31454340454d862a0c1c18d84608a6f0c5418382a28a27300408989bc8a2309cc2f8450f85460a9402681c48a1b0754540450b917a22ec29844ad84e617ec23444a9898213144a344678c4a1d6a232c271004d0ad619f8fdf1fe609cc298424d9ee20d74126424984920ad40b7443d8c6a10f203ac25900ea0972230cff30eee0c7a22fc35108bd01d603a81e888bf0d3c58d445d863e3fcc1048530852b0cfc14a445b9f9e0df2222c04b07510a561168295063d110607e816a887f1744298443d8c6214c221dc35302e91066384837c87e70db418f43b98d7a02e21d9c11d09d205ca1d8c531075e077c16943af8c4218ac29843a7840a08b21ccc5c70b9614c21cbc4d723010e56030850e870f0cc48c8428d86560a321c2c41722990c5e196911485830cfc891417980e605e215fc061214908a619881ae816b0d0c05a4099866a02620fbc06d211907b6199915283c3014475e41db867a458a0e7c4d922f107360fd90d68367014480b41af8986464a0d6c4c30df6464a0d5cf491b4208aa0cdc0fb02d5066625e80f1066a05720a1c1d5211d04f6279836f0cd904e6264841d0a0d046e3058450821b04447e140cf8b9a3d62065c30f060608b205fc4e9022605ca05ec36b21e502e61e884bb092102d6302865a815f0cfc88982a2813313140af40958b5608c2042c5b11fc5020e1b985cd0cd501fe276866d0cd20d342df902102e9019e31190d880c70dd427d8f590cda172486c405d86ea1a8202bc5451001011e16082fd057d00c6276902302e100be03980c88007019c18d8311000600c404c8cf7005e33a402b8d0700ba340c2b190df19fe0f240238cf304ae08f4598840721aa342a023c0030062015c683809900ce017468190df19fe0f241c58139070e011c6788ceb1dde066467d405d8062000c02b8d07005e33a467b809900ce10141e180bd19e60e1c678805d1b4233fa02ecd0707860eac25184a90a7600f452a81f319f63bbc675839919de11b473c40578062015a017c003005e00c6018806b019500c602e803b00de0214036807101b6128c254846d06220c6c12b806700c6368403f8e0b0062362c22e8a2680ff015403383c31a92349c6dd808b0286143c708406380c6382c1e48dfa80c70efc1e18dfe80bb00ec18d84a3062212a40aa807100de01b4042825708da287c4bc8d811afa08f469b405b815616ca02bc00301b20262018c1ad1bb100be0668098805b00f429d90608057055c0ac87cb0f9a009a001c067015e000c0158d5f036e283a015c0810056002403b80dd000602bc015800900f6019c0db8563094612a4016863f08de0ed2016c3cd1aad00ae00180671b4203646b84003823602bc033831b062200ac2f28003071604e47e48257039a46ac59c400380ce02bc015819b036e1794001811b0a7a37ec0168009003a006c02a80830d1e1a3439885db005e01d46dd84651c2216142af85d30bae078411a85b30d0a073a017c4a30006126c25684a900ce02bc01581b71bf600b4693811b0336002402a80830d1e40ac86e80bf0d1a1a7c2ed838506360c446a481ab0116384412e81db048236ec05c81f100f21f246c4810d0d0500b6033815302b20fcc06780b11a9208a402b85831b3900ae001811b015e019c015802d00620e1c6ce802f00ba3844031805b1bf5018e0cf806702ae054c0ac838907ea009c058805500ea083c0418d490d220904848405d805a000c033802b00620e1c6ce8565033e02bc29e85850bbe016c6fd838907ea07b202dc5570b0500c608d8003005a00ac05780670a7a0c240a9831102b236ec02d805d033a069408b822908c207e405880311bd60f6c041868f0d1a1cc42ed839708ca420429b8e111c2e38542c285df0abe17ac1bd8531070621c202ec02d000636ec02d811b0056019c6ce802f01061a342ed84651c2216142ef855f019a0c6c188905e805b00ac066838b015e04e4016805b00ae34f2016c311071602bc09c831b04ae046c0ac815700ba009c0ce80b50056019c86f8563218600b202ec02b00ce437c1c580af0272) (ReplayFast.packedGroup 6 0x5ca705c317218202fa704c5a70e01381619e861a9c070dcc3354dff8ac60ed26fdc59d2029371605b902083870cb40ae417786c205da0e0c1c10386003428a81e88cc30d2433046d385d61b4a6b2c3271b8912a61a38d64886712dc254431b865a461a13cc2790865017e18d80030b1e0c24118400b80be002a0d6c331035937ce2438483182d37c61ad8b109663055c59841bd8a7e06f26f7c62d08d537ae243848318d5379e1aa8351069e2c826f2c2a308960a820afc33102bd378e18182d49b8b0cc46e248a5914a221423b8882914b11ec24088a49bbf138427184dd13f9376e2a583a89bb30d4c05f444580f6402a1fac3f508893756198815c9b9f0c3418182a29b9303940804dbb833a36ea6e2c335157d11061a084408e4310b43904137885a04da6e1c2731e410fce0aa83f29b7f0c9c0af4dbb834208b25a0c4b509662d026dbc48318b136be10d82191d5136a629f854305452576241895c9b4b120c23e8c3a9b3b120c23e8cc49b37120c6214d95897212d4259894292ef06744bb4d91874a004c2984c65876621aa390c2710e41239e25b84b911cd16ee28e852b0b750a667a48c64852f0a5c14c4d8f896e12e425a894a98cb113c14f844c88bb0cfc22e41af866606ba4bbc19f03fd11162a3844492e325c44bb463186de18c46324d8b864e0c9419488fe85333d2414c84529b133f3482a44659fe6119418f4973890e2cea15dc34f057525c64b9826112e1361e4bc90c1076535c61ae81511ae1235e2fc88d68f8f0dd43e3470189a21c026c0c35506a6280a512c14f01ea28944bc4d7d87662ed26bcc35d017d0b2e0aa82cb030535de0e7914922a135ce2a285b6920703d4481897891e709b419680ef0d7e23cc1454d719f9a1bcc06f816f04860ae26b7c26d1a4d144e40c85129a530d64694498b85e2075477880bc85970b2c18f41b985ee06e23e4c4d3089d17be1ba81530c960d243e442cb859617ba28cc34f131509ee2fa80f51c79071e0e380190a3209ea6b6c1a30046006c09782da9acb16bc300865a9aaf0a1c1428f068f8f05543258ff30f8d17be07385ee9aa72ebc23c8bb48bdf17bc13d4a5384da23d61ac88f484ff053c0a888ce844313442264161829e09fc11081608337044452940ad89a60d14056819a87630d6c1d84d518be6237256dc0ef15b535360e789669a9318b40974d47867a2b461b18ad09a8b09b446e4d41867a1e1269ec323051d34ee0798d1e9a6f01341154d3396120b7c58d47698ed23492698c61f085e11aa697c61f0c52451a695c237057134a635b86f70d81349e101832b0cfd1b0613682e10d81349619786549a470bc40a14d1f8d6a1bb41474d1d85c20a3a141c6d50cfe0a0c1114d198c5a190a3b8c3470ee1345616f845a9a270d1c18f4d1185e20b4a4c5c2df1315343e11585850a9216ca46ec32d11ba25e2685c08f07b1342631290a89a0f430418b4cfb85c20af267bc6a9062d33ce049822a99e30d5c88446f1865a053c37586f101be1a2c677c48b062d33ae7fe831699d30c5c1ab86af84da1aba673c32d01de240c18b4ce586d22a7a4cbc32d12f23ff44cb4c6584ee0b4a219c4330be12cfe1ad83b10c2e04543b9480f86e2149429585d3101d2cc63268279063d2c56170828a8763139c1d84245848a199a56ec58f0be6195256dc0f312b12b6627c90a8810b0d1c0424ad185de0e0a3c2c4d10f09287e17f826b143d237607a88dc888f111c0814ac98b4e1962563c34f06aa3032549c4d515252b162748cd495870d9454fc2f907052a4e2d68a918c02196231bc36f0c6d2a3e26a8fe30cba16742d68eb8951b0d8c176838294ab158c2984745860a0b52380c6030cb10a061b6874484430a141408701044109fe195827e944f09b435781ae8d270d84277836503aa0bb451386bb0eea0e0c182830705a61a4c12c4a2785da0d8427785ff02e602cc0858a2701791bf61b186270df9294e1ac86f31f9a0ae40b781cb0166095a513c3150285289635386ab01be1bbc8ac4a218422037a13fc6a70d5a037c36b827e943f0b4c0e5824a84ff0bfc13f8220943b08441804a1b86a60df2505c54914150b261648256942f09d418f4a13845a0124508c543038d283e13b8a0d8bf2401a505c043038d266e2a1822e9317262c383499781ea4582303c6070bf210fa4c7c53f0c25262e8c6837c92f30cb425f80f502b9242602080fe87670d641d949078c4615fa028c0511d81240e35586ef051523d608e84e9057a44cc0b948f38dde1ada46ecffd051d235e30385308e33131419a8719013122f6118822d00923d1a45cd0c1045110fe2e7843e913300340804871854a0134151483589de0d840b945ff86c217fa414c60b223d014e08580528ce319c45254827869e0df2412c47f188920762a1853f054d206608a811113ed203e0d0819f04b120267c58f4b043e3a5a0ecc1d904b50ec630b8666824b09bc30485fb0761047e092811f004d201619b90249007133c7e847f584ba095c2b581e88fb30d0c8a547cd899e40c23e4cff30cc313640a991510cc216147ac47c789aa3f8c2ce86608d930db436440fd8c16134c07e46358be618d23d8c36f22ad0fce13783f28f4f2bdc33a8af881fb03f47e847778d760c023afc2a30a92143a3adc5bf0eea199a3acc04102011d3627c81828e8f))) (q (q (ReplayFast.packedGroup 6 0xa92272c36305a1133617b81b1054d12ae059817088370dbc369438d813e219a110c4c31c15025e04f8097032a219a04bc09f0442007404b8505071a106c32488930cea223a110c09f10fe222c04f84ab11260d5433a888f09961b341108507107e220c27884f5110a1ed426681910f1d133625f8e0a8957027c27981390a0e21ec25884cb099a131c1e8888f0f1e220c322814f0932221427284270e0a1a9c0cc447b89960b9a203c4f108d90afe7cc8f4d043e3a62131c67310e9027e2b78593080e027c1df83c9095607ec23d853b07163e5c0fa8f8101a2035c76a82bf1d49027e255850907120e2c13184071f2207d47be81fb08f63ec406880d71da23a847738415013d14261c4838b04c6101c7c881f51efa07ec23d85930a120e2c1c480d101ae3b4475082bf847a08642a78f5684c7101c1c483c3095607d47bf855d07120f0c20384ab1f2607d47bf81fb08f60e242c9840701a2035c7698ea3047a0afc10c906f04c5164e2b785928a6b14d478f4593880e0e2c2c983bf079212ac0fe8fa906f63e5a2c9c40709560e2c1c481fd0b260dec7c883c31f25164e1c583891cc20f0c7d0457589e2141a2b7c0db080d153e3a482628957101c00e8015011111ee1c583891d75101e255854f080e15f43f687e50ce611ec3f884990fc1153e20382210afa1f7c24087e48a6713dc257403d8a6600f410d85930e961a1c78f42218c06088229cc339204914b61798e1a84430e241c782208a370cf467244ab8a36148c20385290a5a121c285449989ee1262203c3890716153c20384ab077e0f1c67f838c8957101c1c4838b0a9e12ac681838c8957101c1c4838b0a9e357c1c6c38d071e141428184ae880f101c1c583890956398c1e18e6489570f241df8e6e880f0f3420344a786723392250c3371d8d12661c5838f2341106e32584f31fd1101e1c58389079e0f1c7d844038b0a162412e43ff8a2a147c2db43f981e603bc46f43f7946203c446c43198a7208642b88f56838b400c8a884cb032d043e30582a481f340642ba40d38c9e157c32585d280d701ac06986490c96297c53086730cea291204ad09714a2292c3398a4e80d733d403580951e92153a076c55f217102560358cf5012a416c2a7409581a612ac24c810f012a0fe408b83f6812b03b4069804d0a860714055806b19ea043c07680d3009a284407c8543038a083c18e84ab033a02542bf8f6d0a46157c2b780d50122009c02a831907fe34341198cf887ff0f0470382331ba10c6670982331bad043e07680d320ae428c20d85610c85025606984ab093202540f083f90bca0ffa076c06b19ea034c07680510a9d03b624c84a70235025618e830b012901ae67a80db1042036c3918cf501a6078420d8f4906260c74035806f04ae01b4185864b223617640768e0d1a9636f46eb8e13080e043a076c313063a095c0768d7f1b06363469c8405021f08f45a640ed89420c4c18e82570c9617640c18319094e03b46a18db11bc2158416d8475021d03b632585d901da370469f8dc7080a09045a640ed8942192c2ec8313030603b46a78d55047e100c5a640ed8c96176425083130632129c11e8a231c3a158420282db08ea03b2511c23d0812288a410c82107920efc70648219bfa0f0c70047239e86034e0f880d28aeb193c18e83130c9615a485d82570bb9034e0fc8577033a150c3918a550aea07ec327864d083614c4069854f1042375a069c0d3078215f44454007800e39e2069cdd106160c4c1c1854f01a529562ba81fb033a150c2bb841b0e46193c32685310a9e33e4410c30b06260e0c06947238c9e19341c58a548aeb15d46f48577083515d60fd8cfd19ea37b41e08db5063a0c4c0ce85431b9a1c8c2ba855f04b237d411f8b388e4737346da864f063a193418985310e4609646fa823f10411c8e2be864b0e4533d6327864d033a0e2c2a18a548adf33d46de83c11b71153e2a78d01078e37f22a7c3bf079a341220dc64f0c9a06741c4854f0a610f761ee85330ade106a78fc21b20c13c1e2a58e109d8f0bd48124ec186a60c8c136837d1ae21c22164c31505913af621085ab0bcd0ad632582b48d9b0d0c265914a8d3b0da433645db867e3f7c2ed85d68d3701b437f409f806a086404f869b0d3a14243628f568d370afc04f869b0d993aa63e987d705be1f3a73cc55d20f539867d483bf1f45397672e862d0c4e31ea72ecbd90c4a2f8270cc6751909385631d85790a7a15ec70a8ebd1d52386452682e31d81386672e863b0a7a15e42bd8e151d7a3aa460e8e1918de19d423c8e789cbb18ec31f85411cba398270cc63b0af215042bd843714ba38642438a809d8b062c4eb4e5d8c7618fc29e85790a8215ec75e8ea90ac2194c7d283bf079a3eac7488e5c9d833b045214e619f4e0efc1e68e609d83189c33a8a889cc318ec31f85611f5e3a447304ebd8e0219642658a5d14ee12045404eb98cee2f0a754c5790af62a1a744ce51077e394a73ccc850c4a31da71ecae70b223242711c4f1224138862638e950899387e267844c83cf01bc0f348998032226270dc3691c3d385670a85790af6386a70fc3370705386e0ca8a5d150211ec53d86250ce62a2270cca7708fe131c226842914f5385631d853d0af615e470a8a869c2f0cdc6e783829c2b0cf432d4e11898e3f42707c71b2182) (ReplayFast.packedGroup 6 0x40236ec1a3033a1b7441c4d3982a619241a48ff29a5b40a42384d2189e645b267dc6750fdd294e27184ef09da32e24dfc6770cea22fa168c2d1124f35241694801909a0b9443946e784da33ea34ec6230c3a2324380458d85be294a24bc597092e4074249849f20060c1c2c6449786060c3c80184970b1910f621e903c8cc30b7c6a2415982ae056401386e7231118ce12e880104ad059e5e686791812059c69c8c0282cf18942798d4302ce13f62148aeb1fce11ba0b3c4f30c4a1a745e68167124e433c4df825f06e62c745fe873117e6116e69686a6886b08346fd416986aa3484608416797e6059c0c88c09031e2f3433b86790cc2304460789bf0d1a0d241a98b77064610d420b8be70c66021458e8ab105ca3dc4130845a82cf063c5e681911812059c0548be70cf2303c06c816302d2073c30187d917fa2ddc0798bf3082e3c020b3c167032230240c78bcd0cee19e46088c0f039e1e148a8854517fa02a45f380a7156216dc1308585163a13f48b24661832230240c78bcd10be19dc33c8c110cc2303a319c1911812063c5e6885f0cf2303c52886230ba2380a1f5c4bb07260faa317c6330c5e14c2690cd39219e189460144778506349221acd21156219dc608885f0cf2303c33089bf06921e145fe81cf0bee45442a284d90c92054c0b5843517ce294431184771806350c2df85d10fe22c7221acbfd07b613f42db85850b0e19a425786250869348633b8c1110be19e46078661137e0d243c28bfd22a2073c2a2859f1a420214033837317ce2c741e880b709fa01fa131c20504c5352e102900f04c7095c7f882630455298e2288a630899350e27b86689a3713648a881cf19fa35ca27ec4fd137e13d427c8d1b181113f65f984fd181213c46a18c0289fb13f460884f71a3513f627f816d0cc613f427884831811350e279819518222f3432383b89a7f132c27885070e02180c7089111009e06da69cc47f17b934be58e8d2d9f9a3dc2690c34710be33e4604878504be2ff468dc477180533e627984cb0cda33e480e4d0d9b8a3dc2682c4c71c42141c24e8a6308a1340e5268a890cea2a1a159c2b3055e3dda680cf3505623ca224dc65d0926126c3368ff300cd33fe5408a4d0cf22a1a67ec3470ee212a4801859f0a6133e62b390030b0a042209ec627027901de03b83b699eb1e143808305060611a433585c911912bae2788ec2802b00547e94a8f802a364222ec01508b9183600a860c88cb005423248d7802a235a08fc015023d295600a8d2e94a300545474125802a049221fc015087d181e00a8606856b005415a4461802a11822a6c0150a99018e00a8062887b005421e4067802a019a400c0151001015e00a8056949f00548a34399802a0e621d7c015075d239e00a918e919300548c145a3802a168a45ac015202122c600a9142914b005484147d1802a41ca2fec0150bf9197e00a865e821300540844531802a14c2013c015004d1d1e27b86250cd101ae03587471b2e348410f8ddc8d9f15940fa86ce8ed7349c385474780d61dac3a38da68ed7086c10c8d2c8e8f087468d474599622d6c2e08cd88e870cd404d876a87f3158470a857e87ef0fe41fb454f8a9e29d423e8a728a9f120c23c8a7884c700542a4880082cb00443a1409f818e065a04bcc3d08f2311200ec48315d500563a2801d0316061400a854e803b025c00e87d0812f1d1404f80970a9e065c3a381650f0a098a3a2c0970e89224e0788dd4911f0dc4881488b8c5a0e3a00ac01d013e0054131487989e619a23edc36f20391ed61b18878804b0da4012438b814e08aa1c4c0eb02b9027e0ca854f0fb60e243da809f07151ed60ca87b50a9d1d163a2854e91070cc4340487985d23fba433c361017d1fa619e8a9e8fc30da433547db813e222a3eac21f04323e6a1c5c38b0a9d1f4604b854e8f6b35043a2c09f0906220a1efce7d07be3b7a343c4d90c0614a6082816a8a47116c6ec4475866e1a1a1c5c88f0ce6224a131c263119219e443c42638cee098a012c33d0705007600e83750f69007600e802508ea04b41c583890e8911d61c485290a46009400e836f0c4e097c335812f0bae1fa41c7c2f122dd0e2e1c5838f09ee189423a47b58712097c3a2c47d116112661778744871312641c488a4871b0ddc0cb4389871a1ed43e88015804a00541c4838f09a2180c43347d1813e19e444747b589321ed41a487d08f6b1ed41c647d1871a11f433c88b48f6b121c33c888f0f0a22923d1c3730f691dfe1ba825e871b0e341b4877f067a2a7c3d1477f871a1dfc17c87a3813e1f6a3bfc38d06d2097c0c78025003a1cfc19b8189025e28c42be87a311ce1dfc3ea87e106b2382c3e84a45860e1cfa518c36f05de189c3a2c74515a1288e19b88df86d2221246cc3371109221e1748e1a910b0bd41c1487f9ee20f4405b8417204121ee269844c90eb169c8a848678c2203fc22a483f868e16a432d4821868e44723f8c2610fdb080c126c0b704991f9605484408fbf184408047c98b52457a3dac5cd04b91e3e2d483a68e970da412f442782223b721dcc4ed02a2109c1dc8dd88e930e0c186810e89af135c054816a8e8f0e241c787c88e470d240b546d381b21102343c2e91d61142619b85088b2713543ec456f8c0a0d0c152455d84de0dbc3a3454f813e221a284c26f05d2)) (q (ReplayFast.packedGroup 6 0xae1c080130342006c0d1831f070600240ac8093029a054c0aa801300360be417782f50f421df43f587c500561f4c3e783310c8a0264101835d0d5d13960638256886f3d6c7c582191d3d0f2e243888c8703067c0ce843706771fac19d877d098a0cdc3e78381031206543d087e3062e138c3538fcd20aa0f2c3e94437870207fa213c367067a3fca13dc52b0a4a19b413d86688797067c00d802303460d8c49383ca87c3185c47a43cb833e068c27243bd8a4a006c81442d18c2e1b9a144c26d132d09ee1b985d6811b19d446240878322021c1448087032206540c082d101de211441d884d098e0234279827a85a306043ca878b0f3a131c33a879f0f3613cc121c4230a0d021e0c881950316021c011801301fe090c3ca83cb0f2e11fc3c64243832206540c580870046004c07f818105a20ef443988690f5e1c6c3538fcd0796090c435813d017e0d8443b43bd83160ef43dc87c1098e19d43e184f30a0e108c3df43bd877a22ac1e588b308fe22321e5c4c70a56149428e852f09e210a4283844f083e2a3a1dec3530316149400d8675098a382c1de8423205222a446288af0c4a2baa1dec3bd116e228c27983c5898e141a1dec01b004613c42838495098e22b409e86250d2d0b460c0884510761eac42684c70e361a9c7e68dd9108e13c413dc5070846212a043c1810046004c07f85250036021c3c5879d08f219d43cb879f027a18940968d2c810f021c41d87ab0e621a9c7e6827b10724154276884284f70604426813d011b19d442740878a3a14bc0c084370c260cb44bc86a70d521a2c7e686f30e1609ec2fa880110e61f041a98dd906fa22cc043862d0c860bc43f540878f820d4c196814f033e006c011812d10c2044413690550e0e356c76c816f060213b42ad808d010d09ee28e852f030210dc309801b004609ec0968ee505a2044433087ae85a30604428886105ca19d4787886302ce15f417d427b92f211e43538fcd0026006c09e82d110e621ac3d788770c5a20d4321813f05e2022413d42d185ca3c3c17882af99f61faa144c0f101e61e1a11bc23705123c641e58f1285130f041e28f14846f38dc71a83bd1c7106060c881810026008c07f8289055e0b4419683e101de065443482370126056c3538fcd1bb203642134237855e03bc1728639055e220428e8013083e0ea406d82371e120f34719463986a6132c28384f11146382c45484c3048a225211bc641046d0f862428479065a1a043538fcd032a109c11b80d50be621f443286611ee2214c1f0881e884f132c283847b09b613c445b905510b6227c2ff8f71016620b41f0c36b23110b46011801301fe0abc1688794855f132c15742d1890a1e32144c023002603fc0c584cb05121ee4157c60308a208dc74a4289890a1eca122c4cb027210742d3913a8487319442841b785ba20e40bf833d0561060626580130046090c283849d03022114301917d210906060c081b68487060442382370c0611e442241818996004c01184f10a0e08dc0c08603020908de265852b0a3a196489b8423083e16da0dbc479108d06060098181108a121441e418189961c04301845308a206dc74a417f9a8a05fc3e7857d109505fe0bf877d0afa1e6a0bfc1a10512068c01180131a8a03fc15780ef1ad60c7c0cf8ef7065a053c136801b030208dc0bf812d1dba044408a82b70f860b443dd417f869a067c77b8d6906e20dd40bf88371d5e090c11e867f07c108de11b836706ea21da11bc01b004604b476e81110f860da43d7418181de008c0098d4501fe0abc0d08289034635ac18f834d033e3bdc0ce8eeb1ad20cb40a7826d0a4a14bc3318181048a08dc4cb871b0ce61a9c3558fcd01be1bbc35f828f0be6109c3dc87bd1c2218e43214427833e22fc77b4245855e008c0098d4501fe03bc6b4819d1dd6067c77b81a10512068c6b5831f03020d34196814f04da1e1421385f30cba12c426583170d4e3f343b786f301be1afc12288bf86ce0dc40bf881b04863aba122c34d033e3bdc00d8023025a1ebc3de8edd06ca138415b82450f51109e19680ef04da0a3c46e86eb10d23f341b386bf0f7108de00d802310e60d9c09684270f8106061a6832d01de09b40d0819d0cea19dc0c086a70dd61c2418b815b1a7a0df425880930be6086432e822b1021060633a8377069a0cb4077814f04da3f3406f86bf03021aac35486ef0e1634f41be85f3046e22fc32e84cb032e0dc441748bf8f820dc44194181865a03bc18b897902b612c4261821703021e148018895100e16ac45441818f8222fc44d88c3030204e2684c4f71a110b463128f10855f008c6a2828900360abc09682b106ce3fcc324864b05620b84427884d031a19cc42442b185c20b8c41d42af8046004c6a280ff0512067c0d081a3028e0abc18f834d05c20b8c41d836506ce0da440a87ab109e044427786bf1db21aec15887751db608fc33342af9ac60abc6ae42898026006c011815502a6351407f82d1025a352414487ab022236140a38d588513008c00d815505a204b40cf819d1a9e36cc6cc8d851ace0adc1448df90c7637da6a7c19f033a353c1428d7b055e364a6a7cd61055e35626a4c02305a2004c0a98d4501fe0c443c4883901de359c172838310a10b461888155033e006c01181a305a1351600980230346067415182a10c16) (ReplayFast.packedGroup 6 0x67c0d084c72332141a13dc303010e351431f84f304f50d2e45784791151040604684f3010e0d2c181866d084613cc0098023033a141c26381010c7618fc153434b8846021c27980130046068c0ce8d450a0e131c0808641055109362df824c86770bdc3f5408d811a1fac2be88c2811b19d446387ef0afa02320bfc79d0f360cec211817f099219d4173879e82ff108c3c8818b0ef6191400d80230cea05fc3cf812d09e6141c24a84c70f2a1e4c1dc91710f2d0cee33c879882ff19e433a8799027a1e7a01cc0390c8205fa159c4e320a90ac6130837c81eb055407a411986da067c0d1812902310a1e26a8ac8850b09840d641938b9a09620c0c24704823dd20bfc03900560bdc178808703021fec41d885110da0cac13681930f5e06143c5814f06361a2c0db881b04060d5c180864702fe21da0dbc19f03420dc4272419390a209b4436816d02a20d64271819720aa1ad435b86f70d8218540e788730c8a19cc693886f10ee020c40d4181805600e417b80870302065c29585250a3a14bc0e781930cf20f2a0c0c03905ee021c29585250a3a14bc0bf8181032715f428541818cee121c448417f8c7e433a07ac64b06ea3fca035c4d90e4500e62be89770056067c0d0819d01a200e403580f504ae0dc46e78373010e065c0e7886f137e0234463406b92ee15f401c80d701a2036c295851d033e06840358f731d2e3e24765808b072a3e340bf85b50b6e135432e830304ae01620bfc19d10122032035c9770afa00e406880db005614ac28e819f0026008c0d1819d00d616d42db81cf09aa19743ec8303029a03fc688862d0176355c425414d85620cea035c9770afa00e406880db01ae00ac40689770a3a004c0ce806b08023ab487682bf099e0ff424f8507029a3e6c7678501080a22820a6c19d029a1c042be8653118501ae2be8977034606741fd806b029a0e0405a8181039e05fc0cb86c901760a1c425417f856606da035cf9f1ea23e547cd83c908e500e606880db01ae00ac295851d033e004c0d081a3033a18ec0c980391a8a1814305829d060616d4876825705a60fec07a806b02fe0e047818f511f2a3e6c1e48eee82ff1fec17187f880d706744048f851f120f243fe403980360024015852b0a4a14740cf80130046068c0ce808701fe065c867880f01ea175403586490c0643b40bf83030cae0b4c142834b05663d2c7c588091f0a3e241bf8039079200741ee42b385620aca1bfc6651f1d0d2e0ce87f7036e2022142c023002603fc0ce8f8d050a06da0bfc1a103460c7c1b6817f10bd01ae295880f005603d428e85b50696203400d80090342068c0ce880900d60ac418f836d067720e4159c2e510a1064e06880db01ae00ac295851d033e068400d8023034606740c8818503260c0c1a4834104ae0b4c2da80f5025a0acc41c87f910a20b94404419383260dfc19d880c86ff004c0118686867700ac295851d033a16d41cb8381086e212c172886e832700ac302886f118619e445d40f590622034130886e805703d417a819300560c0c1b1863885670cec1598d011e610ace15b82b31ee50cee7c782b31e69064e01580f506c60da4431827d06060bd436e88610ce621740c98d4481eb0dfc01583690fde021c1bf833b01e90dfe07a802b06d215f446280870a56149428e852f0ce6142a07ac02b06ce03d43d0857d0f7d03d607a802b06d20d8c431830306fe18e60c7817e81eb03d401583650c721fcc1b18365102e2054323815106ce006c011812d02221a5c35a88348d2f0d8c1b2881705c209b4195834d0dda19fc146837f1e6118e634b86a90c8e05440158363069a1e0431c88111ade213231cc0870d5235040c7863910921e644bc88a68c731aa4323815100560d3431c86af1ade2112357c4b30d5e224c3c3478190c220e46a0885912f2063c3c4469780560d8c35a8f710d2e215a142cf531e0a0a147c647358b8202dc7e540f580560d941b1836906ce0d3407a87351022231c42687c110c21abc41947358e6a00ac1b2836306d20d34322878102a2138c3c1884f1026218c41b832f040609b433f86b520a91e0e33987348f031cd4015836906ce19cc3e14735810e00ac1b2836306d20d9c1a6880b11821ef442e882f0d5e2122083c4c5062d03d62f981cf0026008401583030cba135405884b100463504083836506c60da41b3834d0c721cd442788630f8620dc44e879f115a0cac13681510406441404d80f50d4e345c06f47358046004c08387350f5620e44208787013600ec0af47358c8e0cac3c087b70f721eb43d4877b220a09b410187348f030cac32381510f021e544158859112a080c513478182a20cac323819d0f02205c42a87890406441404d80f50d4e442c73f478182a20cac323819d04da1abc3c1882312f203d404d86a71cfe288474046af84da05443238d270d2f1ad435f463980560d8c1b4836710261fdc3d287f9100e1e04185c97900771a9c7e686be805700ac18582f90076021c324864b0fd6184e3f7833b8ce61f8a185c02b06160e0a01dc02b06162212015c0130342006c0d1802100560cf469c831f000600242c78fe3016100ae015833b00750e064618591112d00ee0d0801b034600ec18f433b866e021c19d81598afa14ac292851d0a5e142c2438888829b053410f821d1ea90536749821b1d39))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe7470f442f885e17c240bc01f086243ea40ac5a91fe1204e4e786731399119e2e684669023281c407c6731409041600c800d02091a5e0a982050d2e038c1cb480d8906330a0bfc1df02fd202e079837e900f0d1c3c24687868e16a4343883e892f173424b916d0926020c311861d1002053454848058952019a400c0671c0509d613a80268ee312a41cc8771033e188c70147fd8c3a067a3fdc5af0b3e00e23fccc470cee33621f3c39307cd1fde7b88c308fe7138c26f89e68fdf19d457947eb8cea2d7a3f3c67519b11f8e2b980748fbb0ce456847d781de03c45d644bd897a17d469247d586b21f4e08887cf81e2383a3e5c679188d1f165db831b12c11f0e33989648f8312e44b147bf8ce619e462547bda1820c6a3ddc923062e2dca3dcc4ed195d1ede3398cd68f6b1ad435b867f0dee34aa3a4c2f50e91089e2c782a3034a089a3d9c4e1082e1ebe1e887ad9ee202dc2e09020826734a482a40e781ce01e409943cb8ace432405a430989ee0c0c184901d23160f2a3d5c62d0f691ea632185e70bee14262b9814c810f1344043865885af182c284405780ae0b5a3d2c579141e00e23d0c6270f62127413b8135212617242e2814d152200e213bc2771c491e7e32487d9016a0d0c3028495092616842cb849b00ce0c342f886690b9205323cec701002616842cb879b8c52187c01c47998b1e1c02174c2e910091e5e1ff90c88f2b10842f547938b8a125a3c8c345014e05aa3c7c3490e8e06840ac858506951e362e487468f17131c1214789883e141a3c3c13b1c691e0e1e980388f0313c4854477d8bce1dee2fb818c8ec3012c7eb474381d6023239ec3b5076e145400683a48e470e9428c470f80f640a237ec4c70a0e127430187011c421d8422846dd86a21b0619382e50df60c5a357c373055d109e08a84268d3b132c283469782c634dc0824687840a197e2be88bc8caf0ce454f4613862e1c3c373460d86d645aa303c59d007117f61a280a71fe114ae6d7852a837b01c40fe86fe815f15dc0d88fc7037a02bc10485fb007110661b582ed22d50926194864506a60b8c12484188b77276c0898c7a8b470134508455d8316276a2a6c0c704b5004e00986568a63004c2a6443f8026157221ec0130b750f2e00983ca875f004c21e4399802633f21a5c0131a350abe0098cf8802b004c00a41b78026235a08fc013023d068e0098a548343004c5284125802604920cfc013087d0676009860680c7004c03140678026019a0c9c013149d06360098398830f004c1d741598026239a0a6c0131191042600985a28203004c45a40f5802622c2058c0130e79021e00985fc80cb004c32f405b8026042201cc0130a61009e00980268057019485e40238b821fb2010c13b028e3cc200dc13b028a38fa009c01b02b2004a00dc101002615f4043801300720cfc02d401380421f5c00d8013004600ac3f5818b030a064c3be80f5068e0d0c36581b70f9e0bec0a680ff01de3bf2015c0210fae006c3288679030e1f8a010c01b005602c419c87eb01ea0634309401b803600843eb802b06961f9a010c19d0c1a06743be87e303261f9c010836f033d008600d834b0f8a00843e58261064e1e841a9837703421ad47e686a90e123f141be80eb05ba0aba0d0c02103461f2a0cec7a106a60ddc00d81a1033a34e41c587c5064a06440c9837306de1f2c34682611d520df43848fcd03473dc43ee401b8fd6068c3eb801b0cf206443f1401b83461f5c3f5801b0cf21f8a0d1c7eb034206740158339045a163c00181a3032a184a0dbc7c50fae09840db87ca855f0abc754460d8202006a0cfcf5f0c4e1b2c0cf438186460e020c9c1930fc5089604d8225045115c62788138830f061c00d43a786e20e5a0dac1b5074d090e2788242837706ec30645358a6a086c2b846858c4209dc16a465789a2180c38085a10b2e19741828573200e14c231cc4c107a21242317c53f0a7a19622eac011001a04ca2ddc1571162017a2bac05107f515761b5820504ae077432483470aba22c40ab8a168abb0d1c324836b040a017c81c8d4a8a9b1a743018cf48a5f0dac18a82770c6514ae3ea8e9a824b0bac092452589861d0a164c30d0591147626385748a33131c888450b85d615720bbc4ef02ed0f7618783dc89cb0cc4512428386560a0a0b0c33102c109261ab824888e70bf450f412586d6049222bc2e111e5109e1918518837b14f40de440585de1bf21eec31d0a990f2e27b862f0cd9067e0cf8d6c86970d1c1a543bd81561a120d1c1a10346192c1b4831e872f1924689439586e60c7a1c5c3450715016e295851d03420674115805b1b750e061a98d1507650dfe16f826d1a790d2e2d48dba8043067c0d0802086770d1c3c742af8346067422b41938cee1fba0bfc36b05b504662f0825a82031b3404340b182aa1924213408d864e130c0ae402186e6064a00dc01b011a13c40bf8013033a00840438d4506060cfc08081191022230c09c889b016216ec04d82af10c20b8c74f81ad04363a32157c19f034618b41694101810e006c6a28303011a19d412f88c50afa1fba00dc101011a0abc04382eb05ee33ec00d80230efe04b41de847082330d4c1aa834f0f82231c08c8860855f0cec043427ba2ba141a080c08d010e0bdc31282ae811b0234279810104f640741a5852b0a4a) (ReplayFast.packedGroup 6 0x23cc5d047498636066438d8ba1192a03ac3a448c586661644322822901361a9c356871901be1b5c88348bb91ea0ea435e874b031223121c2c7dd03120ce43a589b311760cbc4e0826d05c219140a7831b19ce1a9c35686ab034a037c39586ef0402214c115865301260e144f648f587521af4271874b11ea242c82a86b5090e1aa4114818f1281242e1ae88f512161d2c493490b89c61d2c1b1862d05de2b440c7830505aa042c0b984870d6a1aa4114894091eb1d2c453835d09c61d2c47a89230672242c17a88d9031e0c34187892720aa044435a84870d521d944a083351c1e02640758093054a2b741184927890e2f82491c487159d242e3a5818f1216121c4a084e320aa1ad4354848706362e52485cb7b12520c5c3538fcd1ee22fda47ac74b06c61f7431682ef15a211d40c7830515522404479c2d501de042c707487f89c621fa46bc48315a51f266518d410906324235ec7c90752235c6a086bc91af19cc3e488d691cf042c0888be909330d8c316849891af121c62e48b78d4e25e23e4c3a9116e35043e487fa916f1f241d48673116e062440748b78f6632ea3e4c3a9116e35040c4865f890e120c4e887b318c118a619e883f0b521a7c314830f0cbd18a619e83830c521f2245bc8b70ce6235c46ec48713b1235e3d9857d14e10d7e1af86471add23264648d8e91ab363c3ce8d94919335046ca48c783122792462c48713b522ee0c788d4830322ec0c08ecd047e3b22461c56b0ab1230619e8605016a1a7c46c82f5061a1d7a3e4c7c9114b1254249886f103521b62438dac8ff7121c43641bf81ea1fec118822f041222940df803883d707ac23548bf92a624442e0896c91773e747c1823d1dad22de0c483a88d7b121c6db4629868e18a2057c2f7015d18e6322863885870b0c35e440f882e103a429c32d10a50b461ad82d0915b213482548558646215240ac34710291a1e34f868684ef188413b48a385be3b02168c11505a10d2e0ac834a910b0d441aa8353134914061a88353134105a61a78168875314041d4483181de383a1d4c831110a19dc33c83a916d620f4446c48316a90ea644286771062228c41883a91ebe097c18187851682223427188ad0f1a1e7c0ac8483162e242c45b8b04915b120c5a9488d84be0c0c3c28483133922164188885165a19cc597883d110120c61d4888d106222a4418867909ee22b4312883d0906324c03f8cac915b20f424189f4906320c433b88ad116b1e743cd48ad994a226c30188070e02073c57e858f044a25b2418c4f71ebe20c4271862504be0c0c3c288ad0f1a1e7c0ac8d95090622d45f68ba3129e22de6839054916b3dc403f86b5128633dc5cb48ad84be0c0c3c2862509ee120c648807f195520c612f83030f0a121c418488d8752223445688131162214424387b3184122ce5e88673179d22c661c8673186d22b61d484f70c4a22b4458807f090620f461148b1890620f461748ad907a22ba446c88d112230a2446c8b1111a22cc45683490f0a1ecc3cc48b398aa1e746cd488d9162097c1818785111a189427b807f04be0c0c3c2879891630ea44e5879d115f120c4e248ad87521ce2455c0a70881227e103820907b10ea61d4889f0efe22a633b8679114f121c643489f87521dfc33b889f11472da43ce848316ad227e1d486770efe227c450cca50f3a120c64a489f87521dfc0c284b50cee227444f835112aa2b8c13082250d82163c05a8baa913f0fc43ce895d096a0d4400e838704c2163c3608483016a2eca1f8c96d15fa0fc444d489d8cee201c3cd489b8906333a44ac8951659225e2418888912b19cc59743a98752121c3bf8893983e19cc6104889988619cc62043a9830a0ea444488918f3a22362418c2291130ea4614488596561e74440c48316490ea626f83a890fb120c4964799890630ba26fc79d1be50fc63cc8386875324cc61a83a9157a0e1c2c784830e0230fa1d4c3470f0a211a162c0f116fd071e0e387f485870fc416282c308e108b602283a883573d240d5822c881f137c20745458a8a0aa2218c47108d61d4c21484308a67192c299482d8a7a266a002c493000911b6864846c8c6f13dc31b446d905a175a0f5c1eb08d921de11885490b6521ce241895a8c53187c3144871942608c231ecc830ce63212314c6290c7a1fec32d486fa0a211aa3b3c5150ecd21b62418c6e90d743e41174869836214dc7f648659e9e422c23848638906121c639867318e121864d286731345217e5aa867316ad2176530867314bd216e08587aa90b3125440d911908d5152611885490455215e2f6898e90ab0cbc196893490a709b40778d1c90a330ac3398c2c909f2e243398b8689031204643407f87a202dc03f484d909a19dc33c8ce2909b31543398c52909710a43ae4847890630fa2b7c605108e15ba424c5e7032715cc0c9484790e24172422c75320b9210e214846b00f642a2420c4b7097224d241ec42909ee1894684883b9a8620e67f3846a896712e4259892c906f2b642f8c6290be10e9e10283a6906716a4380483189062742144c2df051120be24189f2905b082411843958c9608141ca482b8b16342a03ec07d2039048e0958123004d208e33c8ca2903f14dc115481b892a3d1222ec5c308b914a61aa835f1be110c624a84310a511e6e243848318e517c621481b70f36)) (q (ReplayFast.packedGroup 6 0xfcc5f789e7174a2d2432283350d4e0444170826d1ae11d3e1d4801d09c2189c84980830b7e11f44e38c3110fe2c9a270c36f09c1197e3d1874f14890ea61d4818f003a11f432f87f5a2fa36921d4c47d003a0ea40c484d1890e30621d4c4d107521ce23ebc3430c0a02d4175826f0ebf15f43af43a98f360ea23e4c483198d1e6e00e847d0f351ece2be88c08f3735046f543a9803a1e6c23e8cdb15e625942c883a88f3719cc3a6c47d0e93121c63c44d189a200743a48807031236923a4c01d09a2062423e865f8f7e3122268c74910421344343886d0cbe1e6a3a4c01d0e921d3423e818f18911d363a4801d08fa1d323bac6bb0eea0ec23a6cddf096a31244b18cdb13f61f7460290550d6a1aa418b8bb909422d743d98cb28e930074339847d090e31ea023c2e3008d19a62fb86690e3b172401c46578af2018a2a3c3770e7114de71e8ccc8a4b1f5c48c80f312ad13861778ad10c4e0c14041816a89370cfc3258605016a12a42cf849a89a7192c1b98583040a0cfc3d1912d018610f407a871108c90fce4a8831717490fc6192832315510ea61c38cb4852b0fcc1758589203e14da131cd41169d05c638080130b42165c0c3416b85aa0b4c2be85730ab10406105830709a605ac43980c50201007600e83a922e605c433b86791142329a0b8c3a922e600740b88c29112221420b8c171003a1d2c652801d02e219cc3e44171875200740b884670e9105c60c4818f075200742508673052a351c1b287e91a822354270826312f6235c1f881710a4a1a9c6c48b6e87e3120c4a142959296278c4738b9f0f7a20d2131c365052a195c5344171862e220c5cb41218efe22b200ec17107520dc4063874d024e04840c2871d003a13fc8b988ad04c6151c3fa83f119791fd633b884684c7403c07a83471fee098a38ec18902e1137e26f8ac10cf22bfa26fc6770ce62afa00ec171075206140c48467003a137c38e86790fea229a45ac1d902991fd623388b48e3b30e449b83870906163c2c88c430e02315a26fc71d0cee137a38ec6730cee121c60f401d86e2031c3a6812703120a04233871d0fea19e445d8aff0f3a007245dc67908ce227445347f588ce2b04102857d0fe91c761b880c70e9a049c090810b030a062414084670cee19cc38e8abf0f3a222e2418ab68e3b19cc33b820501ea22ec3fa8257070a2f3c7f681cb06b6213c18d82e104da1c74353482b8252222a07dc82b01f60f622a3c64909f2055421484d10c0612bc531844d200a151c2c385b6837f15ac3a68121024e0d1c7fb81be917703d440a480f95fa19dc55e45cb870a19e44b741d98b960762255c9930b222812164c1d522de0b4c08584ab05911d061b5907882e30ea48b9880f02e21d0433b8679114e45f43cd47418e8245f46f94741890e224a34bc62d071e2a222d9c345014e3fc42d98345040a029c2a443978ae6056207dc20d04b103de07d80f704eb030c0628026815b02b41a4864906d6054c05387410d2e01aa056c36b02a6081421f8397015a030c062827490e70dac12d918503ba0402409c0a71029203e0b887388f4b272c33b8a06882f204c33b867914110e1649a8673126d05c60c783a902e21d2c1c284170f4a350441747a5901e282220bc41712d63504439441786ca236420b8d411a8e1e942418bb08f4b138c18d86a71f9a41542418bfc882f1d2c243863c870b0ea41b28171082e0e1446987e911950e1620b83a906ca23640b888dd067a35046a387e9096a0ea434383850d561bbc3d2848313551e961d486870f4a214c2f9865b0b1e22ec1c3897c9177120c4c647a5890626ea20bc3a90e9605c420b87a512de35044ae47a589c60d9446c874b096a1e943438d411a8e23d43538fcd20aa22ea3d2c4e306ca23643a58bc506361a9c7e69055182618b41778ad1060a0b4c0ea8a8a882f05c420b87a51a82121c24189388f4b121c49f441787520d9446c84170d0e35046a385250f4a1afc35a86a90452120c55047a589062dc2292c4e306361a9c7e69055090e120c5eb4417896a05c41d4836511b2138c20b84870a4a1ad435483171725149682a8bde882f1f7431682ef15a20c1416a810b106a1ad4354831704522a9a14ac33d204a0d94102883f067616a414a81f911790e1618b822913110a562d4829485fb10fc066881482e30ea41b2874b02e219cc50388d9178625b427180ef06361a9c7e6905518220bbc29c8afd0a4a17cc68c4171875219cc3a58171090e25020b8c6730e9605c417e89950b220e1c4f642fd89421d2c339817113660c6c35586ef0d5a1cac25a8339040a1f7429c838513820b7417e89ed10a6339c1e884170ca6069467983e882e312843a584b509c6232447a86a71f9a05c482a8ab30b220e1c5fb417189c61d2c1b2862d05de2b44182830705a60b540ef810b02e202cc12e85c70f4a1e6a47ac31704522aa2464c4e309421d2c3ee848717c204441ac8e0f01de2e5235ec11106b220c21d4c3a90e960ea44648d410d7a21b2479cb690ce62d9a464c6bd1192121c59e48c98ce625cc35ec6bd0752063c46448c78b22338a3a4c48718bd1af61d4874b07521d2435e8d410f3522ee2418bfe8e9322ec35e83a90e96329c0c7894d118e0d7427188f317d6415408886b51c1e1aa40778749066e2e82479c3630c5a0bbc5688475060a) (ReplayFast.packedGroup 6 0x27fc26a846918120b8c0c2896706e2031c66f83550c8e09b410b84e519922a4c3c28701060e18cc7fb888e851b0a3c604824d02d2327c26a8af519be13bc0a883550c8e0c9417190550fb21ad47e68bbb0dda1c2413686690cfe084414684570be63532147c24d04960e341478a80871b0e341a48169193e2a042bb81a0842f0d3c192837d042e1c2a126c169193e0af4125c24b18122bd45b088c906a20c940b48c9f09aa093421a89ff030a259c158870b0d52085c44184ba89171844664443589aa10d4126c2df08d1092e57a8b61119205a464f84d50a9a27fc1b6824d196e06144b3814f19be13ac2e0864704060d44192848b0e121dbc36c8667049618540e580df04d63444540454d95ea2d84464824d11ce337a245c66908d31f645dd44358aa60ac2126cb6111922bd4101824d196d085e0a78216851f031c0ea80bd131615341068ff8842f03bc136821685070d545b2421f89de2b1210bc6ed0d5205740ad828b051e122c10f821705050d2e27487b8857b0dcc54982bd03420c141a5819f086a00e21a5c5f708d10af628f85d11001089e6be8b7480af0dbc313868f0d0a424c02b900282d30f6c57a834b12ce08a4354870b101605a466f864706aa089c60482e305622d840638371052a2eec05a84030a7a16da14ac14f064a03bc45d422795ea0d2c4b383db101619241138bbb06860a52113c2290d521c2c17282b115022d844158c7d08fe334a0b4c2290d521c2c35686d70d4e1bcc04d83250d961e3c8678c0902d2334c30a82e3022a0af43738bbb1502181417b822690172bd44b382290d521c2c3538fcd13fe0d4c05f8cd30f1e337c45386bf106a3024085862d071e2a023c7cf5f22e630244398b6086970d2c286c18513fd0d2e1a484d90f1e337c1a58c090d7e1ad40e787d90f0a1bb42f98bbb101633221a5c3db22a235dc1ff834b0b1223d45b0836b0a1a096247ac78f19be2bd446488e7804632da3c7c34907b61e148a88cc907fe1e3c23c8cd291bb1c24246c48d1b11235e1728feb0cd1235648d895f084e2492469c9f708f227c2465c0bf1802155c65748c984c22bd23d6c4eb0f59230618a82730c65089e13582ff0686089c32d48bd8b7e223a3dec7bd1ee122ee261809b02be1aac377868b05be09b41458a1d0359229e1aa864715ea259c5b0820304c208940b0858f016a2eea126c6cb212609344ff477186e61dc424991650cda173c40244bb999218445dd43e789760f4420a83e6855f0d0c15746238b9a020c3118074913b080c46247778eee3dc23bac4c708a11dae3ba83b287c309b41f0460f86a20b7c136876b05610586261809b02c206b21e5c45b04510ad67ac90cf02aa183c15a83ca9047130c6df4253840a075c1298b3101e906d61a385af0369203680c825a8f93003406442a98a860aa22a2c86b062a1512396c62510f10e1e13183f30e5a007423e83490f0a0e1a3e2c57900711cb600e82630e5a1e6e0c783f384c600741f9847d19311d364118c2887e7103c32b83f28e5b11f439643f387e61ce2396cc9b0cf230921f9c79b03120074131840f08fa0da464d894513ba138c64c88d907e62e648498a3101de17340858e0f06ba2d0a32fc115022626da1f9cc9b17c625144ee83f31731172628a85c9075d151e2e6865e852b181414a80b4896b03ac16b440f881e098c00e867708fa3272207c47d003a098c64e8c250ce6326c6a0838789063232131c263070e0074207867908fa335c1a487851019103e23e801d04c60e1c3a68547219e18547ac85bf0cf2335c3658c0302d2103c308880c881f258425a87c5176e1a9c309872d02160174059840f1961151e2a382628e9b0ddc23e87f8870f00743a683870a6211f46f5466985ca0c8c1be45bb8f26208441f84a9100a124c3344387870e06142dd4387803a098c3a6847d0cee259444e8af3196a0e1c241858f0e02331a2ddc74d04c619dc00e85bb08fa45f43e448a185ca0ac22ddc01d04c619dc450847d12ca27f457982290d4e3f347e184870b7522863a6889d04c521ce17182b08f7b3f3c158c32506a20ac23a6c2630cf200743a642638f7a098c4394891803a1eea3fac38719611ef60c481af835e1ef40c7801d0fe921ce00e847d188d1ef60d78263003a063c3ddc47d0f9506be3dd826309fe06bc0cb801d0f7a11f44fc47bd88fa007443983691a82224446c87bc91230cf43d8868f2126124c30090cd22bd21ce439847d100e120c4f7487388fa0da424d88070fba1ef63de848312ad1ef62418bf9175a1ef415941af84c61eec0d787388f971f2c6244851a126106c461850a835f007423e836913f221cc4288cd712c206bc57748518d4e1ac47e6876d10a2189c17786430be6335c0f68aee90e727e43ee88d910a243043e2485189c6415460147bb803a098c3dd847d09061fe46a08cc28f77007423e874e8f6f25b4339896a8e9f1edc66c426384c600740c483a889a30ce439f4263803a098c0c783a988fa1342131c3a909fe098c511819684c71d3c1d484ff04c6065a1f9c4e30d79098e00e83f3092e11f43f98d41090e120c1318ca90f7627ba1f9c01d08fa1fcc1f980830c2a121c5ec8b8d0266274a1f9c4b507e61fcc24389d30f7624345838b190d7a2d723ddc4b51ee221fc35a85bf0d521f843dd861502662e321f9ccb312a2))) (q (q (ReplayFast.packedGroup 6 0x12600680fe800f008c003820500922e0c61380571262130c343877118a201ac21f8bcb05c209b404b888f06e216fc12b8b3f037e311204bc9311392341c35f406b926202cc06389c91a0e17fa02bc023040a0614053806b015a0e2c4e480eb17960694170826d0ee2314435f86b5039e1bb42f982908093008c00380571026065c40a833b00920bf4102834702aa223c0638371074e171c12b81c704a606d43e8405780ae008c0038771012e08140cb8155111e031c1b883a704ae15ac0df80e70306124c1cc40978046027c21f4057800e008c056805705c60b945ba4057804602b46048bbb00460d1c0538ff10b3e08141c581a500d603ac26c818502a61924191826d05161bac7e68807039e1b1c00f80e507b212bc26d905513fd001e011800700ae16a4380828e80af3134003c023000e2eec2d487010505001e0038023068e015c2d486831066400c32d84b10be6115c18b86ab0dde214c1cb4057812e001c22f802300ae27fc08285d919be2d843238323068e327c6048cb712ce130c13684eb07a217040a780ef062e1a9c35588070952037c38286ef02063324100885308721c9478b4105868e19241ba84fb219e20142cf820905960334118405780ae025e0038023030a029c03580eb039e17cc4ff809716362d2c1bf84ed1b121baa04bc2e506463024136837f02221bac2468d70800f008c0038833051e001c01188330506008c00388330d06115c01188330d062b6c17283230b5220fc41084b1092617cc0cb836d062e1aac3778293034a08bc05080a5019a047c0c1405782da065a003cc4d000e015c33180230a1a2eec5b0896705ca03bc403810315020bc42ec8cb70b823c32003cc4d00ae05b40cb836109de191c1568023014e01ac0758c9f17762d8465b82e507a2170405b8f711a1a1ad435c8807039e105437686db0d1233242f98d3d08220ee417f8007049d015e02b8023068e337c3c286cb1ebe234a02bc023068e015c62887851ebe025a02bc023068e337c3c28f5f19a6376435a86a900ae259c19386811991015e31381350046029c03580eb068e1e141b786271ebe1a3c3d88399020a424c66985f3214215ac6ec805705b61ad416e826b0dda34f46a9402382d2008c1a1861b02c2008c0b487b302d2008c1a187850d1a1f5c05a824b029a309c5f28c8f128e1cc417186a90e1611e41588c97168a144406388b514c90536125816900461f6424980b50b1e0d0c3c2868d035a069c61e822516a2053453a41a788f205a401180b5034e05a401187d9092602d42c783430f0a1a34622822516b229e40a6c0c706e20bdc0ec81830ade09cc0a641ad82d2008c1a187850d1a256405a847912be069e288850880c713542d386590bee186c1818a930f26019c39980388047018c0118d4115ca1214565402382d2018c7028189004635040d38217035a246c4d68bbf00760932113d0c1106906b60b480630312008c0d382171c0a350419e8227035a0a5412686a71f9a1afc4cf8ac313050a5619e890f1586238a113cccb090a320210bcd41067a33943a58d5311c6260c53a8d8714f106b6136832b06b6191c13f820306be0c0435a868b0d7e0934467402382d2018c702802317ca35045fd81a7124a08a404d86ad0e562fc41f38bda834f063c031c06302c305a42be8a1480c706b4011816900c62e0c5ba891b05061e742988e090f0a1c045da8bbf17360c1c2c78229044a1a9c5848fcd0ede089c1d888bd1359018e0b480630afa292a031c24b035a008c0b482e500c61e742988e090f0a1c043018ac7060a0c0c18385a102c209b40d3814f01de085c1308295018e095c31981cb200e185415d86f50d5233bc1c64295829e2b1c5b286470529069e4af89690c2e2cfc46a85bf04c2223c4874161958e24946008c0d17ca139c323822902c21a9c063888f0ede18cc2df86d1200d018e0b48023035a092c172832b0ca2040c56d8397069e09b4245814f042e09840318497030e031c12686a70d5a1aac39586ef0516069c108821b0432037c68b8647091e34d406b8ccb0cf63284676877907d61a5483e406386562d4448184e50436191c6ba8b650b42018a245c1ad08af2564242893a872f2fec2428bda871b0cac37691590cfd0a560b082950c1e2d120b0cb1b17ca080c130816085072ebc2428b8e8047351c011418789aa169c2108a930efa1962011c169071a008c12580c70502153c1b587010f0a165c2d0852f060e061c50686328497065c0d6c39702d1008e011838d1495008e1c68a1500460e3422b846902d21e840d6848b04960a0a245c4d50b4e382432c810315b6190477e41ad977e2c2448d8355056206b43858b9b0d5238244418bae850719a4158828284971c2c354824a88d309845144023871a0614011445785ca28d2011c1690f4228545428a29130609840118a6c886b13bc3d7438d8afa05a621a838d19be2bd40b48c4d08ae10d40b484751899115e604818f0312259c4ff86bf0d6a1aa4441848a886b05a46268cb715ea2eec1c68cdf150235046648647067a1fa45618a8d069a0d9c0c78b61181227fc4b382e104da1394011438d950205a428d8c4c864b28d41368a40823b0d8408e86170ee60ec2147cc3d090a306a146c42914c509364418229191d092e532822911c505a60b48c9f15ea092c126828f051a) (ReplayFast.packedGroup 6 0x98e1ed826285fb124c42c415782ae205a15dc52b0001093e2c88c52810710842e680830c3a07aa125c7f7164d08e62e681f10a7a200210bc24f1341082e125891083e317342f341a783e20aea051c3730935009e32583730b060cfc055802700be0e52013c33f040a02ac05182710462152411c80268187030c1c3414d87ba4052061c0c304fa085c350848709420bf41b985cd095a10840f540c3870e069c13e82170186053442687e522e6367433c8846829b063c061c27d042e053425087388147082c06183d50146024211cc0c5118106e626e87f2829b08e42be814d0c2209f410b81b904710bf644986790cee321a11cc27d042e06240a6861106e221347ac84ad033e18444268e15219d053611c827d042e05342be827d042e05342c981b98312033c0aac4ff012905360c285930312031c1b884ff029a0554090805d1eb212b40cf85d520ba06e467f42db8b9619dc1c242cb916219e433b8cbe8577096c12b855f07b90a566d4850e852732ac078895285230cc425c815c84e3081419f871084a7303c3398c10842f11f407ec0fd04a6085c46c8291070d085e129821701fa0cdc093806b05260a5413882bb09c60d7423a8a2305960b6c3398c0705ea236408887d3061a383c4148cc685b70cdc5788c0506620acc17a88d90d6a0c34354888302ba20a466242cb8f86258a15dc29313f619cc51189fc852b063c07e42939c0a0e1a129c0fd042e069c19b8cd70ce6237c66c421781fa094c3a5801d042e00747028862842f133c21482f50c161d7410b8e170afa0782129c01d0e96121c12986110c79094e2c982530ce6226a11dc9eb0b82281a0f5c5e7035f15cc08440fd81fa098c035823b01fa07ac0d782930cf2326a149c79f0cee32720d7c1af184907ae07e801c836b3d3c0f540fd81fa164c1d486790e9103f6149823b024e03f4350828f115103f607e86a110820a3c4588217070a3dc46b286b50d52057407581b50d02222207ec0fd052a19dc33c86a1051e120466842b589062ba214ac0fd0d420a3c44b4293847601ac3508293138e19e44fd42938d420a3c20b4291861e0c0c88d428f8a221e343a385c50f8908ee11d8c470cf2069c66b423b84760072145c87f197508ee0aa85930c96189427b825f0e8e0c4411d828b0cf2094a145c15504be0c44325862509ee1d1c11d88468507272c33c8a0484ff120c6204271896e1f02129c4831999093e4e582611325049e093824f04a62c343398b0f0e9611f45834253824e093c6a084831609093e0938b010cee19e45858b0f161a09360318386824f093417a833700d6069c12984e3024e19cc511824f16be044c0c788d9122a0c341a68e0f01d603c4152860b10bd093e1298a230ce61e6c27181a708ea063c46c8b21122a0d340888e0f01d603c40da885e824f0934035824f04a61e6c0d382f5066e288c5b5812716ba11d421088d9163e0c34187876b08f2446c2df885f0bce182c3af412796d60cdc13888350d6a1aa40c788d912260c3c25c911b1532049c1988389036909c608581110f562c7a129c1a705ea0cdc39f8860849f069c51188f2849b01ac27f8197070e1f94436412792262d544418a9880d70624093806b170a0624093806b0afa28ba112cbc30ce62f02093c12700d606141f9824d0cae0892126c189049e13fc32b81210f7506b62e08c3482ab213426a824c824f01ac0d68189081e0554339847d024e31220aac18918ae11f43df8127912e13e40aa81270c9e0f4c3e641d986ce2362035c06b04a619e40ec8263173d094e129837500d609c4031825f08fa2eda138c25300d619e432b8bc084d321d45e2425380d619dc5e1857d147109363ec884c844b02ac19f90cf1eb2159c236406b844a0934035824d049f1e7c1a186050cb63d643e38796849b195c1bb84ff0cf2048423e8cd68497098447e423b8f9a210c6d184a4847306141f94225835a22a210bc33f22363af410485730bb9049e27c8837085217c4093876308d507661f985ef081d073e3108a0e838f19dc33c8bc4837f19e45e041b58c16200a0d6c593081d069e30287d9039e13541f941a582a204443da816f047a08e48aa4169884202ac2d58575077905861a9852282a7075417886270c6218342bd819e829b1b2c456413586ba449a08fc26d0c8e1afc1c686b4820b0cbc322876508ed039e1fd9037073a1e0a072c3051dd103860399035005d02b602783a48047003c3e4400780460214003409f813e051c0a48e3a813f3c340a28e5e812f038483a406b8d3e0ad200dc01b1db604fc7184057904a306a012ced9027e38ba003c0070046009434f8a80804b001c011860505ee1334160886904e2029c05287de800f001c01283650fd228d401280070046062429c82dd06ca1fa46a38d41040a063c52088e3130609b40cd88b714e900960118007031e0ddc6a08d470206062401285bb0c5204c4289805715b614945848b75135a2e9c39a8bbe80af083c3288edb0cfa1de43748268804b35040818bbb1a8e30246a08adb004a176466f8057121e267c1858b5080af09fc4b3832d13fe0d6c13682e10c8e044427786bf02661ed43328f04804b350456d827f1a8e00943a584a706d20b74098851303ca259c6ad8edb1db20cb4604826d00ae2d144cf8b5909860d6470540578a2608ec3da88cb1305)) (q (ReplayFast.packedGroup 6 0x90c6294253890a307a126c53d0599092e326864f007108963ea8b5284170c9c37d8730837f06fc0e141c789960e620e1c373219506fe3fe916683730c0c75f41ad886e086c10e8e8c8343007458d8bf10f7a2aba0c3c01d000e2a0a0c1c01d2129055630190f70e0100162d38287000a1d842f54129803a1e9a093c01d1495043600e898281fb186440640c38bbe21c205dc675140d02d600e8cb8815306b4595408385be020a028c493093a01442d1844e81070c8c413406b81a202ea00ec06b0106007406180a9016a0892054c06b003a02a405acd410ff502a603580b5031e062417c801d0152020c40887b709c60c6c3538fcd0566094c3168363151a0b2418288f305aa0d7435940b5803a02d40618a36816b01ac05a833d15a206240c7801d11ca261425c80ef03861a9c7e682b3148500762be806b0152007470280b58106121c42e40a9810601ac23e80a90e9e0cf40618bb7081e063c26a89610cba0c6c2f986ab0dde214c6018a8d14f502a6041806b0152381420740a98afa11f40418a7f0ce629f2041c08300d6063c3a5847d12c2030c5db831b0d4e3f340548b5b031206e44fc90551806054c53d40a988fa01ac3a58083031e258418d86a71f9a06244fc8f711961020e0358387031e0da43a5847d00c6062446c81b909c215f451988e114fa260435e8a3e80d701ac09480a90106030c75c408381fa04a403580a905ca020c0aa8085101e135433b80b507720c6c35386a91f9a1c2c1588b69024e1e947e1810d02161a5c608412786361aac377827d09f20dc406382810306304442985f3051a226a07ec12900d602a4041867706921e1444d40a9825202d4041806b08fa45cc3a3877f01fa16fc0548127135e2ea443f8b9d010a0e72054c083016a097c18187850e8e16fc3bf8f5f22e604a40358155010a135432e85f3015212e41d3818712f219843538d2f17e5061e1cb8b52815301ac0418129016a1dfc0aa874704be0c0c0d085690b7e11f48b980fd0c4a13dc7af80a90415055600e80b4825301ac2438c1c815302a421840b5810601ac23e87f902522edc07e868d016a164c05189610b1e32643fa8aee825311f403587f901060ea41318c99057a02145ad8cb115de0d4413086690e121c2c7e686a91ee20c6c1a58960810701ac23e84ff115a020c8b9812901fa06fa094c06b09fe11f404181210506138c456825f06063d7c1c5862509ee04a433c818720aa120c35a81551999061e27f806b115a11f40419173025219e45b3812105061d1c2df828b0e9904a603584ff08fa020c090828309c622b412f83031ebe0e2c31284f70252415424186b5187e05563548d0910860c6c80984d7070904a6035889081071f2c33c8cd680d7020c0358155030e103a035c083025219dc035857d145901ae041847d01fa092c00e8169025219dc1f8824d04d201ac4d981c71552247c3ce826109720dd45d5845b0d0109a6126812906a219dc23e80fd049600740b480830afa09a447484b90d8109a61308a18849b04a41a8808308fa03f4125801d02d221d413484df04c219a43848fcd030a093420b4129849609fc00e84ff0522055430d857d032e0c1431681290d920b0c07241558afa020c0aa42918afa13fc041824b003a21d404a427f84960074041827f024e2254588879d10ea0a1c13682e1164a3544482427f88fa03f4125801d02d2020c13f82cb056a071c4d3891716da2a6c3ce82b3058a430414842b584fe020c19d847d01fa092c00e816905690b2e13f8083067611f407e824b003a05a403582b5856a1e74143857d0be628ec259887d058a070c35586ef10a50ad645984df05b621541368203029e0c6c35380df0c8e191462b427f81060cec23e80fd049600740b48875038e22cc26f8185082e054415983430d6909367b882ca849711f4041857d049619dc53f424b88fa2922041c083049a11f407e824b024e0d7c1de84e3003a3d7c3a381690b7e09fc33c8b79154e0b8c1ea427f907a120c5bf424b88fa03f4125801d0efe3d7c3a3825f02d216fc1a6883d04fe19e418084e305ca0ad444683d584c20ac43f687091b122fd2180c6790afa261a13fc8af02a21e64445827f0c8a22047b886b51a4e09b42be8a3a849711f407e8263049619e41728b5d193605a45788cb305621c243858fcd0d523dc418d89fb030a258a125c26301fa3124612816915720c04497831b0d4e3f341258657138d0c062108645164e061405489c702a20d7412586b50eca349c1368bc90f620c042f58c3b0b1e12f21decb810cf22ee21dcc96d0cee24ca0dfc1bf17090ec61ae811310610e9e28082170d810e763f88aa4872f32ac3f88ae6841724444a988d110fe2524042820b0fda23f21cac3051bc50e2e27f88ad0713059c6074385926619e44b5437597661b745ab42c586ea0b120e3c1c7109d0dd607780f312590db608485e686bf01ac1af4367821217aa1afc9a70cf226c21a5c5ef22fa20ba1a1c34318ae2cb41af8bce868719143398b2f1ade2f42041c083070d09a633c867704d23ae2180d0930f62189c18085c50bd606dc743810882d315f40b4423b8476268219dc529165e0d5c5e841a78a86069a198c36b22d10cb62768d0c8657382437e4271814a09c210fc4e3043d0c2e271834a8603147c2e442ff824e2c2207ec27d01f9) (ReplayFast.packedGroup 6 0x20d41ed8547077109e62178279025d196e1b5912884a3094477845198a32051409d8e288a3339f409f8e26809f013c391402180423b6c0a08efc809f14640278e108c630a0c07786308c9f2f7449e8c1d18de0d3c105464d8c9a3cdc09f8e588c9b05040a48e448c9305047d646078ae615e4125448d81e212322d6c5ad0c0d04a609484368a8b0cfc1178545045518f6278869c8c6710a414c456d983224ac27481131c1d140679c813f1cb50a8e2808a6e84e70cfc13985fb054514068708984889f1404193837d0e121c2c7e686a90e6227cc5a98f7119550fe65158a6f0b822a221ebc90710f102a60548c54871f059416c435f8cbe04444ee4207948e0b8c51e40bb87f2190a050c0bb1409024610380a101220f5c43b420986be05540ca8c2882ab0d7c2b6844f194a322c27583550c6632640aa8c910412252439886a71f9a3dc482a8173168e2f9c085862d071e299a104c19106bd05562278ca506be18cc64c8429098e0554104456d83162782227c35f0c7a15b427e8c9082af10a409687532026055c2278517074913f6279872d0c4a13f22b6c35f0c9215b44f0863d22e62d1c39886a71f9a3dc464546498322252231ecc990c6711fc62d456d83160d7a104c675194501f6279830f040a082403e90ca876b0ed42b6856910f118c614180f312b515d600385748c530694041461d8c16384230dcb1d0512244207ac0f51059185e74483cd078e3e42306c00708bd0b5e16b860d13250b5e577843102a213a430b801305ae2af41a981131bb206dc35a82830d521b343988afb15ce19142628e0f098e182c0758451084a12743818507083e2b5c1e88ae085af10c430b81b705060cdc17a82d7069a0e0a16bc4310c2e06dc14186cd15f60bd45778113002613a40b68e0f050203ac57382d70c1604c415381cd0be1185e0c884308c1b062c21841b7836e119e5738485159906de00980ef04fa119c57781b715fa0d84277860d1c1e34fc57d460d821604443c0862d156106de21484f1098e1894396825f1a122bac2b4831114c6462c0db446788fe2b321f5c3611c1505c62118abc8027004c466818b07d5004e00988fc8107044404188dd1145004e30688f107d6119c47b84c7048623e40898dd908461adc17386f71202185c366801302e223b430a870711dd119e30d860d11e20d4c1f58243099623fc6c586450cea24042338f5f051e23ac47788ed022209b417181a51145186e23c88f88c2f19d447f460d832a0faa302ce85028e3a7a2ffca970b222d1a2f8c5f10292051c71645f19c82051476e45ef95fa231c65244ab895627822eec8fd221e25222aac2e104da17d43b4453384da03bc58a44bf860212e405b82fe88cb15f4208436d88420db218fc113021906ee19f831f08ca06ec05283050e25124638d834a89070e147b883a6861315f404a4287832224ca141c4830356062c4d7428189d2044c3e741ab89060a045c28287123a05440d58bb1097e1cc435386b11f9a37645db84f105062f0c32384ef106a1afc0858b770c5a11bc40d84250a0e124420f911717390a0e1408b85050e24740d58bb10e621a9c7e68dd9176e3d7c5bb828320a906ae2418281170a0a1c48e84c70aaa2edc28e8429083e03645ce8ba909da17745e18f5f16ee415435a86a90452023455280eb00be113c22885330a96227c18481aa8bbb120c2aa8bb70a3a107c2148483098e0a045c2867502aa2f022aac47f1721007600e85548bab007456d4057803a015a192c01d064911a600e8468800f007400345d1803a2062289c01d0a25172e00e8d808b93007469945c7803a19c22ddc01d0e6d16a600e8c008b47007454a459f803a267a2c9c01d16c515d600e8cdc8adf00746444553803a19f22a6c01d1981152600e8b1a8a7b00744924531803a2dd2297c01d17c914ae00e8bda8a5300745e54525803a302a291c01d1819147e00e8c6c8a370074647450d803a27c227fc01d17f513ee00e8c3c89f300745a844e7803a332a272c01d15d9138e00e8cae89bf007463a44dd803a27da26cc01d1889135e00e8cd289ab007466a44cf803a2752266c01d13bd12ee00e89bc897300744d644b7803a2722259c01d13fd12c600e8c4e894f007461344a5803a306a24dc01d1899125e00e8aa2891f00745cd448d803a2eba245c01d1769121e00e8b82890700745dd4481803a2ef223ec01d177d11de00e8aae88bf007457b4457803a264221fc01d15bd10e600e8ad4886f007455d4431803a2bd220bc01d14f1104600e8a34881f007451443fb803a28521f9c01d14810fc600e8a8287d7007447d43e7803a246a1edc01d15090f6600e8a7487ab007447143bd803a29921dcc01d15010ea600e8a5a874f007465b439d803a2fc21ccc01d18650e5e00e8a6c871700745a24387803a2d621c2c01d16c10dd600e8b4a86e30074594435f803a327a1a5c01d12cd0d2600e8cc886870074604431b803a27a2180c01d174d0be600e8a0085bf007463f42db803a3142165c01d14050b2600e8cde858b007465042c3803a338215ec01d16c90ad600e8af88567007463e4291803a3202146c01d171d0a2e00e8b36850f00740c88bba850713b45d44281803a06545dd427f9906386460e4269840a343c7f84253983e11fc1298c4884c713243c44253803a313c1298c41098e)))) (q (q (q (ReplayFast.packedGroup 6 0x37240408c77036a4502032c047017e3f840d9813d00c60d4427980650e161aa40a983c509fa036c09882090e86006a0a9c06305c60ddc32740bf8992107c173406585c60df2023c1b308f6011c05f841f00ca04f403183570d9a0b8c0a98a9d050a2e2a0a9c4cb027a018c09081d30cba0c0c33790cb04be178430a8c7705ae098421341218be6180c09086610986316205fc1b300ca04f403186cd226244f489b85f305061984637406580ca02fc55a9131183902fe09e806300ca1b345be826d06ae132c10186f110a617cc0e9865d0cde178460e404780ca011c5918d211839011e0d986cd08f604f4031834f0316108c06a8b3906e61abc8b981c3060e3c7430a82570396011c37c86bb02a626a405f8b8c836724f42be88da80c72f74295806317b213c42118205178e06cc1218e5d17c2125443c81bb9072206a031c52b032224842118205178e06ec4da835300c62f7c1408bd7098e06cc1738be08377062c295406383762f74108806317a5084629581bb17ba348458991311556062c4da819112420f2c5ea41bb840a2f1c0dd8be0840b0654295420187a20cb20ddc1b317ba108c29541b38a5619d45ee8bdf065618f45eb847917b1059e1d28f070745028e1d984ce812311e463740799fae152c058844907a60e9202ed1250371009e269802701460dcc138864b0b0609d480785cf0b66081412b833f012206cc0eb88e502ce09c432583730b0609d410282570146009c19f84d3012206cc0eb8a7102ce09c432583730b0609d410282570146009c19f84d3012206cc03c805d0cb6403c134809317e627ac04c86a71f9a45cc1d98cb082cf06ec0ca82710c960dcc2c18275040a028c013833f09a602440d9865b201e09a4049820109da084404c86a71f9a41540b3421184e2192c1b9858304ea081412b80a3004e0cfc26980910366075c5348201014606ec0ca825309da0dcc10282710c96160c13a8027067e134c04881b30cb6403c134809310461a9c7e69055181d08062698027067e028c1b982710c96160c13a820504ae02440d9807900ba075c4c241bb89a6031a0d9c43d0375067e1948333086d067625c848f060201fc17f4119840a035406c81190372095a0cdc579031a21220c3c0f311ad056e2be80c682a70c9c171834f01de09b415c86f50dee1aa4376870d02b60dfc299831906f904866758852821f031c2be818681ef001c18440c78aea054c1a180f7096604441ac80c7021e04841d3413386b2054406f8201033504862768831058503de0c480c785da04841c280f7018e15d40a9834309360d3c087805d030a042c1a584c50b62184a07bc5750c8a043c13e800702420e1424d832302a60d0c1a782e104da12cc0a8811105da0dcc1d384ed026605cc418861522e61ad435b834b1c0619b426b81310cfe1bdc24e8493070211e410082b90692072c0ce825701ee1e4422a84311ff606cc10882151e4d048624d819f09660484176419f821e0c8c0a98343069e0b841368083034a19142ba412182a60d0c24d834f021e001c2ba8121219e135c0c28615022a0d2c2628612821f0a0c0cf83b902a60d0c0c484b306b2063c1a58223066e15d41798383061a0da416484ef1c1e1f54075810f0691088e0a9834302220d7a0cfc283033e088a128c2cd01563fb2111c22309ae11fc15942238936054c1a182e3000e0bb411191730772097c3a38385061a0c3c15884310b8606c47f68fc701560b32111c15306861c247e68251044612ca128c0070241088e1749054833f0a0c17b83b883331d9436a83330caa18d41114153800e054c36581891159054e0cc8575000e0a0c2598153067a22b20a9c4b3033215d41418f5f09ae13a40a981dd031e0e141d8834a82a73d7c25981990936424c0cf83a70966066414182e50772054c1c287bd0862029c1a2857708d9067e24d835309ae15d4141834b098a382a0ccc2d504de001c2ba8199093622b436590930f62192c1b7850b0836189c1d384b30b7e15ac25184db0bb612b40858353086205cc3f886b5070a1aa4128819f0e820d0440e80eb092106664438575059206240c784b306960db435a86a903321c6c25a834886db219c41a885b09ad0d7e0c484b2867b063c0ee834b020e1a9c7e6848285db001c45642e989da0e9a16ac2f107710b0e0c7834a84f329ac0898115137109561af865f17c507760ca81428393092c230414383ba185417481c90586063c0c486210c5618b43ee8143097211f42458497043e0d840898867044e1aec3ad836c828707740c781890392050c12a83d5021a0f6c31682788587050c1dc41c98c4e07720a1c2ed03aa07741748365070614e418283070312050c05e80d103fe150c0e4862d02c909e620b84c507d5095600383f103aa062417c8693080a0b0a0efc4cb000d077617781dd032a095420c83b883bb0654003818904aa0cc40ef81dd08320dac0c782e90a7219ac1c1830506420c1c16a910d021603542f3858f085e0db413c85f3067a120425c83e708fa13142ca8834867b001c19e442f88be089c19ec3f107aa04341ed80ef14a60d84707425586d6063c174838303120654182833d05a60b540ea8255085d089e25c83e7091e11f4113822888bf117c0098457092e0ad481383611061151e0d68808885f042c1f883d50822043408386a71f9a) (ReplayFast.packedGroup 6 0x6c4186830f0196170c12840bf88fe009a051c1dd014502e61d680268147424c20288c31461024615f80911d1e086c7534091843208747b2408783c2379202bc18b00ae031c3bf818901ed015e0c580c7019e06240c5810f004e015c33a847f09a901d61758125054d01960c1812680c7001c04a40538726009a023c26d06a60b941918628804f009c02984a5008e30840328c1909fa009c02984a5008e30840328c190efe270c09e8063182e066c0d98087183e1f542768c1480cb009c02980471842129409e806300a6009c0ac89c3010e307c1ac8064808f009c02980911832011c23c8c16808f014c01381591386024460c807500c60d6c0238c1f00cb019460e4091804e014c25280910316270a048c02700a6129404884c704863072048c053004e305c277807500c6066c0d980870faa307a043c053004e045203ac053004e129403a811b183d011e0138053008e129203ac053004e05644e1836109de12940cd81b3183a108c0328c190c5a008428e810b0f9e305a032c459033606cc262802700a61294211856d1c160a040758b7d017e305a029c195033606cc03a828d000e0b7c08386a71f9a014c03280630e96137c0c480a280cb014c03a828d033606cc00382df020e1a9c7e6814303123d7c14584cf1af2137a029c075051a066c0d9800705be041c3538fcd098a0a44032806306c60bbc0c4814315a2133c4cc83051c1620d402984de80cb001c16f829100ea0a340cd81b3020e1a9c7e686bf00c901d60cd81b3066e11d40c48063021e133c088835914460a4427782f511b21f54707830d1052147a032c189099d009e05c8155010e009c03a878b1909009e0aa8087098e009c1738423031606440328b38810f021c0138155024206ac59c809118ee1dfc0c880648123021c09080910357009c0aa813d1fb6018c0028423032206cc7f081ab02aa0b8c1058c6b02c2062c4e841ab89e605ae02d816a824302e40908c8482bf166c2e285e6810f02e40af8087024315f4530408782aa057c0908087004e13cc0c8813d078a06cc03181ab16762ccc144847916060a3c59a41ab82be021c0aa81910366195c0aa84f3078a016c0b581ab0afa295a0d5c4790e621a9c7e68c631ee2274a0b5c625107611ba0afc1550322055405c8c85004e2ce40c580648243009c05c8155000a1b3459c8c850506098409e8acd032202140319137024206ca043c155084602e46428191004e2ce47628155084605b4032402782aa06440d581551a42319c0d981b5035605546908027083e021c04d8208810f05540da841f036606ac690808709860822043c1b302d613b4013815f0d4e3f3421d80b30d5a1cac0aa81b5083e072c20981ab06e634842798c830412132c35782af07a20fa480e866d060e0a0c2c785670b9e19640438a5d0be631bc05e866100c5072e0da841302aa06ac6908027098a107c1048c670b2208a404d90fe836b05540d58d2109e645cc1e2809118ed06ae0d580b9190906ae05c81ab000a321a0d5c0b9190a06ac0aa80b90ae201d20d5c0b918be009c0cd81b304521ab4395859101361c6435880b902d63214262815500ea13c40a88423078a31cc63484ed07a245ec31c419b832205520b5c0b902d615740aa416b82aa062c0aa8d2113ad009e05c8027159e055405c807509e23214211819b00b6148430f8d310e1e11ba013c15902aa34844eb8acd06e60554279866d0c2a34840139173027a2e4463b858d00c505660c58154817302e400280b90cea15f452f40b98cc605640aa816b083e02e20b5c66302aa0ddc13f863d18ee011c048415986ee09fa0aac0c70afa0ea20a9c8570c8502e60028377008e06440a980b908f231da05cc37709e2011c00286470366062c0a9814f13ae055439884ef0d4e1ac46338fcd017220d435f8425021644fc0314153800a31ba08dc195022b001460e40478d9a00141418005183a45f40238d3f00ea06cc3c28321060a44f430186cd000a0d541728c7705ae062c4eb8e0b02c20f842618a5d04c2018c0aa8b39083e34146914075822a01d40d94115822a321c0028c84822b0a4408a81951841045663d8291190a108c2ae84c505220d4c27481130502382c7078c73172a03ac05fc4c700b6046a03ac1910521016e24a8e94804313c413d4005817e194408786cd032a15f417d84230322132c31e818b026244c400285e70f5216842d385970ae60cac1d0805b02060c0c183802100ea25c40a98159022a035c2f8414b82a604561fb814b02b225d408a898082b3044c0888a3e82a7095410383f71db9052e1ef8ee0817f02fc00384230996141c24e82770a1102fe00380050bce132c0e990030c8218ec1828303060e468c0b54005800a001a040c12705ca1042035c5d5091a0f9a01ec13102ca01b41788088800b15f42ef81d301021904265900306060c1431d816b0ae618bc2fb80390b0202fc1958507000a3dbc0ed81590c7a4104366913121d213d42df8651020604c4010814b07ee25c411b806b007a044c088827917922ab43f88b18807b3b8c01e8ede8297296423c8a56817f108c00340a583a6001a040c6010ef5019609e806306a208d427981b3008e3f8405f82e300ca098464189d714ba2b343228111034a09ac13681ab05ee06c419f82c10b860a84305886b01d631bc052814b0502)) (q (ReplayFast.packedGroup 6 0x1dda0f0c0c70afa0f520d8c4c3045243f40d841df834a066c72841db8606439a0ecc6750a45074e2788dee83970c0c80741379c2204dc3ba41c7810a1d9a0ddc1bb1caa06947cb41bb834206ac729417d80b6101a015c02b056e05f20b1c1631131068e26680570715045e08b81a3048208f479741a39d6608fc75b4193979a04444e541179e523ccc1238eb48107020c623403b83b206542be810d05ea23640c78339061e1f742be803b032a043c1a6830d09a207640c985230a7a13bc0dd811701d608ac70790a30a26068c321419385ea23640c78339061e15f401d8195021e0c341a684d1022215f40dd80eb022e08ac85186430346087c70783d4822f045c13981928077065408784d10fba06e404983f307aa0f6c01d809883770a942fd8192836b27cc2be897e83673efc0cd8fb880270cd4199801282c3049c20b8161021906c604d859107d1059e022816680bb0c3c181805c804f0f3401341ab879e009a0d2c3c7004d06861e18026833b0f04013419b877e009a0c3c14f1139060e19f881e82e305c421b416b803a0ed20b4c5df0499054e6f3833a828b150483441358d9a001a08fc359023d03ee1b9862281e7053c46240ed811e03ea04fc18503221372041c7e719ad01fe3f58b5c8093150405640198032012203ec125121101664fc801d12c2300c03e8c46803b00740c8801d09ee05ac3a5801d22e61dfc211805904be0c3c06c830301061cb420f8551059a08c410b841309fa04f404f84f70c4a03b4141820900fe2d4c5b3861b165503b63a5801d22e61dfc211805904be0c3c06c830301061cb420f8551059a08c410b813d12a630d403e8bf28107007412f83030e5a132c23d9003226a1804042841f22fd016600e825f06220c0c8b9872d013e13dc312883d0106141c2af80590bc6009c2eb90030aa2162c076815303fa040c20f8f6f0036414430b4083803a1cb427b8625092a06ea023c3c9004d00768b9810f003a1dfc41e81430a1900760418329013e007417f837505ca13b47af883d0a9213e413690550bea34ea00ec77f003a020c322809f09ee18940638f5f04be20f40b480f31ee21ad43548765008e123c0ce80a7882a009a023c645008e041c27f853d097a029c0a240f38602011c1ce40838e960dc43a5809f090e0cbc3bf84b709ee1ec441e8529073213ec2fa826d05c204440798d1f026900763bf8007013e13dc3a5801d096212dc1b88437090e19140cf815104061ec441e852909f609b467885f501e60b8485b401d8efe027c0cd801d0c1a125c22b8645008e3d7c23b401d8336027c00390990efe00740c181a50342080c130877f003a027c41e8083097212fc124408384da0984041850d0bea061a0d0c77f013e3d7c25d853105ca06820d2c20304c21dfc003809f0c4a0be4240815101060b9450d85250e121c2c1b7863705e21b642df8dcb08e619fa0cdc09f000e42643bf801d0b3e164c2d182ff0c8a3d7c41e85c90a920dd427c84ed0bea09b40a8905501e61ad41c688d683071dfc7af809f0e961044093810d07e6103c0a58082813f0a3c04f41598aae0dd20aacf71072d052e23483fa813f027c06341458b1e06e2065c0cf0a0102be854842910dd027e27b8625027a1dfc04f80af05fa141a057c625013e0a3c396855f04be0c0c18680af1b5215fc321829f0c161dfc8b9813d0322036c4228899017721940ff40af8e5a157c147917305ee0fba04fc4f704c60a3c12f830d06061cb404f855f0afe1824154409f8c4a0a3c12f830d06061cb436684f705ee093415080af03f6064408d905108d6016c06c80bb0c0a0a3c3bf8209013e43d205dc28f0efe1b34255809f818e1d2c366813d0712031c31282f70c86182c3a586cd013e314c61f8c3509da1f54143409f818e097c8b9872d05ee1b34171807d0196064400989110f7a254a03ec0c702aa051406384f301761cc45158a77013e0f14042807d150e041c14140bb82220d640b686a71f9a0a8c0b7407d818e01f405d8027090a29da05dc33f0c16107c06c80bb052e08aa0a2c0c709e605640a583c50826107c06c84fd0412060c14186cd05ee182c43481448307130c06384f302220d643098e0b0c2a2d6c03f8cb082b3031c0aac1c31c2a06fa0a5c2e302da113c19382e302220d640a18b53013e02146668645008e0694141826b05ee0cfc0d882a101d6383c2768caa828b027c08882ad02da2d9c0a28b67018e13cc1e284fd083e2d6c09885b90bfe009c1da8b4d075a3d020a2c22509da2d3204fc0c7013e098416b84fd08cd050e2428026813f0c9c17183590106286c0b0820b05061c243858fcd0d5241547b8848902ba03ac65580c70c3a32c2042c08501b6027a08dc11b028217c204fc3470f0a050c0038085032244c40ef834701aa400c2d781c70d9a040c2bb855f0aca0f5c04f825b07f1050e0ef83471b55049600880190111046e2f8813b027e38ca067c149019d044e08d813b028a391a064c23b02261d1200fc01f00320322090ce3b0276392208dcee1027e38e2042c007010a190489b4085800e1b344038191020602140ef8347200618f489b84a9038e15dc0ca811b0ac618ec2b2818b004e048450580d704563bc4098814a82430fdc11b411b9bb60fd411687250316003c006913901b904564e58113188d033e0a08e468197) (ReplayFast.packedGroup 6 0x4c03581f101be128403140df802601ac0f8806300d615f400981f103ba027e087818f03c2014e053810d07e60f6c029841080d7040416e80f3002615f407d806306ca163c001806b0bbe1f8c18a83070af215cc31f8a0d039101ae07980130afa03ec03184a1031e01ac0f0810f0b1e1c6c35386b11f9a1db406f809f01e6004c2be80fb00c612840c7806b03c2043c38d86a71f9a163c06f84c5066a0d9432280a704da155409981b4820303cc009857d01f6018c1b29025060e177c3f140f383ba453c07b40df814e11f429886bf097102e61fd80b9014e037c0aa810c817302e445c838a81bf1ad43548229077902e605381590b3d02de2bc8573035e06340a687c4816b035c07340a7818e15f40c480c7000e195c04a409f897a13fa032c5c1014e06d202ec05d0449017e0d581a1008e398a02ec1ab008e39aa029c4ef0d7901460ab91208027108c02981e10026078c003842100a2104c02e842300a6004c0cb85e31eb10176094805d0cea019202ec2c503620f4405a40538846078c0288013033e19140038421030a037c33a805306a2017409482cb058a02d410182610f7a16442608f71040a0b740ad86b504d60d040cc405d81be014c1a88421030a078c2118051048600743698dff00ba017c7b88457099a12e404f80b7040609842c884c101721c2c6e9810480bf0c6c6bc84e280bb108c21080510d723f34344870900be02dc02e843f11420c0202ec3d100b902de22b88a10971017e21c88a1091d017605b84ed02a200740f1864508460144209832d081a16fc05c909309ca122c30785a880a7108c029805d003a0932029c1e301be19d4210818508460144009819f0c8a001c20985cb02520b2c52982c5016a0af40a884c10b220f4402f81d905c6415435a8fcd0e521c241f483e51436014c10986d30cfe09b412340df8842061400981e30c8a108c0288413073210dc25384b7098216441e8815109da037c1b8805d00be076482a86b50e521d9438183e503da10941c8814b0be621ea06fc399096e13b425383d1046a02dc7b882490d720074344820b09b101961cc8031094d004e21181010232037c0f184230842104c0b684750842108c08c810702ea037c0a78203046a004c0f18413040e01942dd80f282eb1334103852e820f108408c80df029e080c11a81e30846104c1ae816d08ea0194079810708b615ba0b6c39d006214ba08cc14f01be004c0f184230842104c1ab811902da294c088818f03c21f5435e90551c1e089c35a80eb066e236417a86a9061a08a4152860b0a3504660808175006204620bac1890635053e06f801303c6108c210841302ea061c1ba814f0715061e06f81e308461084209805f031e14bc1ce803103c105d60ba81870346053e1e8814e830f0dd402b831a82eb294c0c3817507a20dd40c784a103c21af41804187829e05d61c5818f0942078435e848e829f06c408040df8026078c211842100a2104c21c843f056a0f4427581c10f5a168c02f818f094211dc0f086bd092d004e211818f03c201740f1842100a2104c00985a306ea0e2c018c3d10361004e27084210846014420980df002610e421f847707a202dc10081110b7e00c482681748027108c0c781e10842037c1ae84e103c610cc02880130c8a104c10181e5029e06c40c383d10601053e0a7848f19d214ba0f2c423031e07840f18421082614b41de81b107a20e5a06fc42301be14b40c4810c81bf108c06f81890971037e27084210846063c0f0814f03c610cc02880130c8a104c0c484bb099a115c18d835704da026c2c8820307a2037c39383e883c7108c08741c18312115a0bac0b909c904660c484cc8203063c0f0405f83ba017421180f680bb1794211805101aa03643d185cd04b615f418385cd00ba1cfc31f87e080bb17341218057032e1104080808105f607042a383fa80a3036402e822f023201442be842302ea1a943ff800d00bd05d602b85fd032d017e50882eb00bd017606a80d9023201442be8423000e17842d2859b012a090c8a28f59075e07940f1800d00ba22ac0cb411980a215f406c80d502323ffc2f0908882331f743524065840e123c18084bf09720f441ae84ed02ea0cb435c85c10d1211f42068f5f0172122a028c4230afa10841de839707a2046420784130bca178c032824301b206e4117901d093a124c14c805080cb001c1f883db0b820cb4086818900c9017e137805f0bca159430381b90ab21a1422e424d817e0e1a124c37105b60e642538435096d014e27380530589081e0c48249030a081a124c18900c5056e124867505ca1202031c15b00c50926172847c848f11f433a84868487007411cc143017e153207dc0fb0b1208e211fc01d0afa153a11bc15f04631c7442441d983b214a20d9c0db080206cc02381a11f65070e2af857f220238540e1419d9c663c2c0ce8f08845b3e8c0138e5a844b08947de41a5834a39ac0cd8e74834b06940138fb68057156c2f4802a845708ac73281a51f6108ae013819b1cdd08960138e76838721e40e18550844729fc33a8a7c843b06840238e631c6a414409d8e4284370d8449988310505085e7da81a51cd108561048cbb0b222b82108c2111ce2066c7334211804e06947d940a7814e08020a5c4fb00a6129a093c14b024d082e05c840c840f1b2c0cb420582a2))) (q (q (ReplayFast.packedGroup 6 0x4e42ec40038026009407d8da3002e3f940798063012a01ec820810501f2392c80c90bb0756016402a85bf013e0364209823503b607147f880650006118c00388431132046c00d81f90c820bdc3188f1b1d0a0c6477940658412177410a84ab07a213b4205872f0d521cc4046853701d6058202cc02501f640ec07d8025010a05a202ac055013e004c61a80fb04120f4401285bf082602544e5832d165601642a0812a80b3015401280fb00263fd41d08059014e406a02cc0fb00aa3d24009809f00c624cc1048c3507a20364209822f0e0205c40d8825280ab027c0098c3501f608241e880250b7e104c04a89cb065a2cac06a806301b613b402a803b000e157c2bd826702561b9462a8ff720361cec1ee82110aa602f42c88bcd032605c4043821a80ab027c0098c3501f608241e880250b7e104c04a89cb065a2cac031893301aa13b406c83ab203215a409c840b03b6406c3978ff10d5208a40b84025802600942b080df0aee050c05f8a7b015e29da012c02501fa3d643ed804d80c6007404f8013017e0162012c013013e03ec05c80db0af60244009809f01f6037c04a806301aa03cc050802500aa046c02690190ec607fc44c8633003101360a590ef2242372444c804d01750156009809f01f60824085905100ca05ac01d80a9047622fc442837906f6130c02a80eb02ba1a9c7e6816f106a09045b440658742060c214813c80ab03ec009820902c20674078829316a601946674025802603ec04f809500c60354050857b0412190431f82f703e6013c1418f6f020618c4012810b20a205ac054823b117e0c8c261815d0d4e050c7e68835199d009607d801304120364238801b0a321d8c02a802501363c5c0138120813722fc04d8232814315ec1048dff015a0bc417b81f302a604c414180a1009205ac11d88bf04421d12050c0a1024202fc09f811716b502b60bc80ad074a059408d417982d6028605f8744812302440bc857b049615ec050805701b203ec00980df01b6018c06a80f304b63db40f981d503ae05f40c1803b06f601420c1c0ad074a1d4c08d417d81b203ec0098085039621aa028c1430076002402881ad0b6e16e42018587026a0c0c257865d0f0a111c318819c80a30b5c0288ae682f3004c04f80fb017302e42bf853f014a340a048c0d501f6004c104809f00c624cc2618c3500ae272c27680a101b2096c7b680910af607cc0ea8bcd20aa1ad43548229062e05c4141808510d6151414e81828123004c04f8c3501f6082406c80b90afe08bc29f8171014a026c048824f1d56102473d416b82d6066c10b417782f2044a0bacf6f01461cf20b6c095071d017e02f822a82d7085c0138e7282cf041402d846a82b704140ad4161885203020afc22d008e06ac72b415b818e03da061c15b0342030a0adcfa303363ea20acc1590342011c7c841599f2e066c7c940078386001a0abc263000d05560b38006829f388c003414d82fa001a0a5c407000d03060608006827b074c0034137826e001a02dc05b000d013e027800680430084003413982d6001a099c1b7000d04ae0df800682530b9c00341279a42001a08ec13d000d0466575800682230914003410f88f6001a086ce21000d041e09c8006820b13c40034101898e001a07ec4f3000d03ee20f800681ef141c00340f38a0a001a06fc503000d031e26480068187011c7d040b98e3e029e0e383fe8147147400340a18ac603f204fc195000d02560c58006810f001c0c889331396415435a86a90132024c3488a4c8103095c12e8ff50fa101ae14d844d0eb1019e0038139083a0d9a031c191000d014e05089ca807700ec0ef8f90800f001c063403b83be009c729400780a6001c01d857d0026018c11f815f0af2019c0358a0d060a0c3418a80c30cd501ae2bc823680a7001c01d801300c608fc0af857900ce370c1184007807603dc003857d007601ac09380a7003a214408785c7033e0582003c57d0076001c04a857d0076001c1f8819f00d6049c00e803b0afa029c0408160807701ac2be80a70076028c00e818f06d2043c28981e111b20434208830b10621af41ae85488077014c2be80a7021a00ec085811109320fca01dc57d07b6029c08684ef06c2001c1f8808707e6027c0c7803b05ea0cdc46c81e1061a1f5414a860b07b1027e2be83db014e04341b084ef013e021e2be80a7021a001c06f83f080a715f40538007010e014c05c85bb07e204341f9831f043e037e23a818f082220c40f040b980d615f4207405380d615f4207805300d615f415686a5014e04c42e880870af2045c059810d07b605dc35b86f705a211e420883d900760bd419b88d90c160c3428740878afa105a029c57d0b7e021c05c805305ba0bd4053810d07e60f6c192811d082d014e043857d00a600ec19b88d9061a0a54305823880a7063c0f0857d0172014c08740b9810e01ac2be836305de11d40c781e101721d44085857d014e001c23280ef021a0f6c1b0821f1c1e0fc205cc36315a20bbc05c862b031e11d43aa81e7059e006408d40b9860a0e5446182d2810f01ac2be808706c62b44177862d060a0e54169812b0ea9021e2ef808701be01ac2be818f0076078405c83f2810f004c2b985790afa037c288803b05ea0cdc46c8039061a0a54043863b114a3f0206fc18f03c2043c2be805280d7) (ReplayFast.packedGroup 6 0x984005400d800606ea005c7ef15e100260008003001205d40ad8076801300040018541019a025404f80090022002c8768023001a04440938143017e30ec6638675198900360a180bf1985002e0018001012a0024008809f0202002c00680850b560072006c0950032007c0318003001200040088015073e0404006842b1b8603fc2fc8450801b000c00080950012004400a809f019a003400b800b0042004c0008541007206bc2b285b5026a1e142bb80e505f50086005809f012a000c0048001002204042cc859d003b02fc09480828017025400180010012004406681010015006600a809f012a03340018009000200440068017073e09d4062801901c600740bf8721002615dc17d401d8006027c0668001012a0024008839f04ea003400a8017018a0064071844b200e380c07385ad0212006e05f8082803310b40748e8b061a0c5412c856503d207cc08d4017820200042a080730262423409780e1085a114400b856503aa15fc0e78066802f19041984015820203340018001012a0024008800d0ac200540398131211a04bc070836b059e10b412c8451041a02c200ac0030c7e004e06581a10c9900462a083a5009200440b281770356068471b813b1c8900260008541019a02540828013020204640a784290ac201cc1258009095e023c017801500220e7c3a9817b059e03b200ac105020210a4257808f00e6048c03c8015026d004e082800102ae3dba007c00301450036001800d0bbe17ac083400d8abe031c00085410006003409483fd07a6174a006c0030abe16143ab803901fa043c0ab8526801717ac07b40078202031c84e4001801a00042b180070c32002a000c00d0002000c02f80d11daa066c769400d8002000c02381ab001e017c7e48e2a800300040598003000e037400580470356087405f800300be0034721814102be18fc3208e6d00560172005c00300be158c03180dd00160034065863f0c820084805810d113100362b18445014642c2005c00300be41440894007801e0034200800700063c540a3813b1f463cf404a81fd001600f2003c19b001e00340098147012a04ec001840101863cfc0fe80070079004e00184011e3100360078003080200340098f3d03363cfa009c04100060254031905d014607da007c0470342003c0208401001a3cec04a806320ba07dc2de81011095003600181410186018c0fe8641024a0032007c0130006003c02d80c0802706840238141028e3b7c8288f12801f02fc0a180030802030c0fe863f02ce29ca000c0b3000600040078017008e06847be80710d46028c03180191df2051c09d8f7900263caa00cc041037a41747bc81411e55005e001800f1efe066c7c080710d46028c03180171df601040de905d1ef6050479640178006051c09d8f7b1e5a004e04a81fd024a01a41fb400f801e3dfc0138e4e801f011c0d58e4c8003000c000901900bd00060078047000201bc0f78143002615940fa86cf03a215fc09287ff007e145c29f80f500ea114c03186311dfe3bb4741821915cd004e02081d0801f003c0a181ef00de0004001856503ea07442bf871f024a00fc020853f01ea0aec2298ae6801f000c02f80dd0556003c051815f019e051c0a490b11c71003e7b1863f004100360868758800f016c02f8125020a0534235806d0d3604b416380071e31002e082805f024a016c0a6846b00da1a6c09682c71e2a001e0a380c28003018c04a80030002011c0d080070016003402d80bf0286017c0078f3b028204ec0618f1303fa1bfc00c812514e60404035400f8afa05b2006c05f0afa016c0a68125027a1c52003c0010356011c06b800300be1d8c03d80070f0e390a003c00301ae017c00381628003000406b800300be158c0318007001a0edc222889902250006001800b02b20004752819b1d45002e001800f01ba003435140018006003c06e800b00de07bc0fa80010ffe022401a8219046a010413286e10d3240ac01681a91da63c5404580ef0139003e00180d100be003403b400b8006050c06e800f1efe3b4c0058029006600d478a800120ae07ec20080c305b2050479e400b847a022c03080030016000410c853504663ee42ef8fba801708f400181cd03f6010c10782d904ca3cf400586de801f000c0cd8037001e00040e681fb0086100410782d91f023b5479f808b047a002c36f8264801f00dc001821921ba14ec36186c50dc61c5c132839b03020f8c2ef81b2801b003c00180070026005c31f800c802f000c00b40138ac60b7432183bb0802018c16e80130235005e200815e80272264814400f800618ec006d0510041001e00180a31bfd000e07d80031ede03cc06a80df0006009406c80fb0026001c2a58443074a003c0068fe5001211248c585ed0c960c4c18e80810bb1001e009806301f6000c7a48059004a082406c8413014a001c00e8ff5009d001e11782d7017e32c44b0803119ad000e02c8055004a027c06c80fb0026000c00b805701a6001c2af857b02563fdc2e983dd0b16037c06d806301aa03cc01d80bd06f6006c11781b9034d006e108803b0af604ac026801b017e050c7b681a703b60c440e284af010610a429b404d8422190417b80a5034a0a0c02985dd0bde194c09980ef02a2047c607401ba2ea014200bc095002600942ec811d0099000e01280130006)) (q (ReplayFast.packedGroup 4 0x31c00185df01ee035c2f540058002001c004804503a20014005800d04b602fc5ad400d81a2001a005c00701a208d400380050006000475680c702520254004800d03ee051400781fd017e049404f8063010618444844005800600040038ead018e04a404a8009001a07dc351804503a2051404f80d10afa00140318ebd03d601f46e1863f0022060408b81a1017e05040058f868023000400380031d5a0344002809f018e04a40038001008a074412d8009017e0042006c001000e05147568003001a12741f68013002a17e40f54015800e00040a28ead001a12741f680fd0012027c301801a8027003400080071d5a004c2ef80d70f29004e2af8001000e3ab400680fd093e031c001901b1de90036000800d000d003e0038001012a0024351804503a2000c0c0811703420324324400d82ae3ab2004c007020a000400480030146001c000804500c6003c87680970a2a0032007c4291b910036748814a8013055c0aa40078002000c00480dd009642cc05f80010006002406e8da10e02001c094800f0096024c0318095013e367c6ff80ab001a004c00a8c4b04a624bc4e384ef06c202643538fcd0d7e05cc5e48115039e02da00ac00f0006002406e80011b421c040038129013e020c2be82228027020c2be800b002301fc593400b9492) (ReplayFast.packedGroup 0 0x7000a157c0008ead0012000c0638129203605147fb80b48013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29272 : (runProg 6 (evenMask 217) (s29272,get4 s29272 0) p29272).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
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
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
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
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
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
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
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
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [60] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6215 := (m.poolC false [9, 53] [60] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [12] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  intro h12 h20 h44 h56 h64 h72 h80 h88 h100 h103 h116 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u76 := (R u12 Z565 12)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29272 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4336,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1042,Z5305,Z1042,Z1042⟩,⟨Z1976,Z5693,Z1976,Z1976⟩,⟨(R u124 Z2983 124),Z6540,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z141,(R Z4562 u100 100),Z141,Z141⟩,⟨Z1310,(R (R Z5408 u20 20) u56 56),Z1310,Z1310⟩,⟨(R u44 Z2253 44),(R Z5782 u100 100),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3319,(R Z6905 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R Z507 u76 76),Z5101,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1483 29),Z5510,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u64 (R u44 Z2452 44) 64),Z5992,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,⟨Z3591,(R Z7230 u88 88),Z3591,Z3591⟩⟩,⟨⟨(R u80 Z760 80),(R Z5202 u20 20),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u80 Z1644 80),Z5602,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2681,(R Z6246 u88 88),Z2681,Z2681⟩,⟨Z4130,Z7597,Z4130,Z4130⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4384 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1116,(R Z5331 u20 20),Z1116,Z1116⟩,⟨(R u72 Z2072 72),(R Z5716 u100 100),(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R u124 Z3029 124),Z6674,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u72 Z276 72),(R Z4630 u103 103),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1354,Z5436,Z1354,Z1354⟩,⟨(R u109 Z2320 109),Z5810,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3384,Z6992,Z3384,Z3384⟩⟩,⟨⟨Z551,(R Z5128 u100 100),Z551,Z551⟩,⟨Z1500,Z5531,Z1500,Z1500⟩,⟨(R u113 Z2512 113),(R Z6056 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3647,Z7310,Z3647,Z3647⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5231 u56 56),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1759 u100 100),Z5624,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2771,Z6370,Z2771,Z2771⟩,⟨(R Z4190 u20 20),Z7688,(R Z4190 u20 20),(R Z4190 u20 20)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4434,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1158,(R Z5358 u20 20),Z1158,Z1158⟩,⟨Z2156,Z5736,Z2156,Z2156⟩,⟨(R u124 (R u116 Z3093 116) 124),Z6768,(R u124 (R u116 Z3093 116) 124),(R u124 (R u116 Z3093 116) 124)⟩⟩,⟨⟨(R Z325 u8 8),Z4706,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1385,Z5463,Z1385,Z1385⟩,⟨(R u45 Z2337 45),Z5838,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3489,Z7086,Z3489,Z3489⟩⟩,⟨⟨(R u44 (R u12 Z575 12) 44),(R Z5156 u100 100),(R u44 (R u12 Z575 12) 44),(R u44 (R u12 Z575 12) 44)⟩,⟨(R u93 Z1532 93),Z5552,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u116 (R u113 Z2551 113) 116),(R Z6122 u88 88),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,⟨Z3763,Z7365,Z3763,Z3763⟩⟩,⟨⟨Z930,Z5257,Z930,Z930⟩,⟨Z1822,(R Z5648 u56 56),Z1822,Z1822⟩,⟨Z2807,Z6420,Z2807,Z2807⟩,Z4246⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4506,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1203,(R (R Z5381 u20 20) u100 100),Z1203,Z1203⟩,⟨Z2209,(R (R Z5761 u100 100) u103 103),Z2209,Z2209⟩,⟨Z3209,Z6836,Z3209,Z3209⟩⟩,⟨⟨(R u65 Z434 65),(R Z5082 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u12 Z1416 12),(R (R Z5484 u56 56) u103 103),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2385 45),Z5868,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3546,Z7180,Z3546,Z3546⟩⟩,⟨⟨Z696,(R Z5179 u56 56),Z696,Z696⟩,⟨(R u29 Z1569 29),(R Z5577 u56 56),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u116 (R u113 Z2603 113) 116),Z6182,(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,⟨Z3868,Z7529,Z3868,Z3868⟩⟩,⟨⟨Z981,(R Z5281 u56 56),Z981,Z981⟩,⟨Z1940,(R Z5671 u100 100),Z1940,Z1940⟩,⟨Z2869,(R Z6480 u88 88),Z2869,Z2869⟩,(R Z4292 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4346,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1077 93),Z5312,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1996,(R Z5698 u56 56),Z1996,Z1996⟩,⟨(R u124 Z2987 124),Z6562,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4574 u56 56) u100 100),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1327,(R (R Z5414 u20 20) u56 56),Z1327,Z1327⟩,⟨(R u45 Z2297 45),(R Z5791 u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3335,Z6946,Z3335,Z3335⟩⟩,⟨⟨(R Z511 u76 76),(R Z5107 u103 103),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1487 93),Z5516,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2490 49),Z6010,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3614,Z7238,Z3614,Z3614⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5209,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5607,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2714 113),Z6258,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z4142,(R Z7635 u88 88),Z4142,Z4142⟩⟩⟩,⟨⟨⟨Z35,(R Z4392 u103 103),Z35,Z35⟩,⟨Z1140,(R Z5335 u20 20),Z1140,Z1140⟩,⟨(R u109 Z2110 109),(R Z5721 u56 56),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3033 124),Z6715,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u72 Z288 72),(R Z4658 u56 56),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1358,Z5442,Z1358,Z1358⟩,⟨(R u109 Z2324 109),(R Z5817 u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3452,Z7011,Z3452,Z3452⟩⟩,⟨⟨Z557,Z5137,Z557,Z557⟩,⟨(R u29 Z1504 29),Z5537,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2516 113),Z6070,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3672,(R Z7320 u88 88),Z3672,Z3672⟩⟩,⟨⟨(R Z904 u20 20),(R Z5237 u100 100),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1763,(R (R Z5628 u56 56) u103 103),Z1763,Z1763⟩,⟨Z2775,Z6386,Z2775,Z2775⟩,⟨Z4198,Z7697,Z4198,Z4198⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4450,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1169,(R Z5367 u20 20),Z1169,Z1169⟩,⟨Z2179,Z5741,Z2179,Z2179⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6775,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z352 u103 103),Z4732,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1400,(R Z5467 u100 100),Z1400,Z1400⟩,⟨(R u109 Z2357 109),(R Z5843 u56 56),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3498,Z7099,Z3498,Z3498⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),(R Z5161 u56 56),(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨(R u93 Z1536 93),(R Z5560 u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2555 113),Z6134,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3816,Z7493,Z3816,Z3816⟩⟩,⟨⟨Z934,Z5263,Z934,Z934⟩,⟨(R u44 Z1829 44),Z5657,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2818,(R Z6450 u88 88),Z2818,Z2818⟩,(R Z4257 u20 20)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4526,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R Z5388 u20 20),(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨Z2235,(R (R Z5767 u100 100) u103 103),Z2235,Z2235⟩,⟨(R Z3258 u128 128),Z6844,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z455,(R Z5087 u20 20),Z455,Z455⟩,⟨Z1440,Z5492,Z1440,Z1440⟩,⟨(R u45 Z2395 45),Z5958,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3551,(R Z7203 u88 88),Z3551,Z3551⟩⟩,⟨⟨(R u80 Z712 80),Z5186,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1583 93),(R Z5583 u56 56),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2613 113),Z6191,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3876,Z7536,Z3876,Z3876⟩⟩,⟨⟨Z986,(R Z5287 u103 103),Z986,Z986⟩,⟨Z1948,Z5678,Z1948,Z1948⟩,⟨(R u49 Z2895 49),Z6496,(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R (R Z4300 u20 20) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4362,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1096,(R (R Z5319 u20 20) u103 103),Z1096,Z1096⟩,⟨Z2003,(R Z5704 u56 56),Z2003,Z2003⟩,⟨Z2991,Z6586,Z2991,Z2991⟩⟩,⟨⟨Z244,(R Z4586 u100 100),Z244,Z244⟩,⟨Z1331,(R Z5423 u103 103),Z1331,Z1331⟩,⟨(R u45 Z2312 45),(R Z5798 u56 56),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3353,Z6951,Z3353,Z3353⟩⟩,⟨⟨(R u12 Z518 12),(R Z5111 u56 56),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1491 93),Z5521,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2498 49),Z6022,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3632,Z7246,Z3632,Z3632⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5217,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1712,(R (R Z5613 u56 56) u100 100),Z1712,Z1712⟩,⟨Z2754,Z6278,Z2754,Z2754⟩,⟨Z4154,(R Z7643 u88 88),Z4154,Z4154⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4406 u56 56),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1145 u88 88),(R Z5345 u20 20),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2122 109),(R Z5726 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3038,(R Z6752 u88 88),Z3038,Z3038⟩⟩,⟨⟨Z298,(R Z4680 u56 56),Z298,Z298⟩,⟨Z1369,(R Z5450 u56 56),Z1369,Z1369⟩,⟨Z2329,(R (R Z5824 u56 56) u103 103),Z2329,Z2329⟩,⟨Z3458,Z7054,Z3458,Z3458⟩⟩,⟨⟨(R Z561 u76 76),Z5143,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1508 29),(R (R Z5543 u100 100) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2521 113),Z6094,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3684,(R Z7332 u88 88),Z3684,Z3684⟩⟩,⟨⟨Z920,Z5245,Z920,Z920⟩,⟨Z1788,(R Z5634 u56 56),Z1788,Z1788⟩,⟨Z2780,(R Z6404 u88 88),Z2780,Z2780⟩,⟨(R Z4213 u100 100),Z7733,(R Z4213 u100 100),(R Z4213 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4470,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1187,(R Z5372 u20 20),Z1187,Z1187⟩,⟨(R Z2185 u108 108),Z5746,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3158,(R Z6819 u88 88),Z3158,Z3158⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z5069 u56 56),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1407,(R Z5473 u103 103),Z1407,Z1407⟩,⟨(R u109 Z2361 109),Z5852,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3505,Z7128,Z3505,Z3505⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5166 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1555 29),Z5567,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2575,Z6150,Z2575,Z2575⟩,⟨Z3830,(R Z7507 u88 88),Z3830,Z3830⟩⟩,⟨⟨(R Z960 u20 20),(R Z5270 u100 100),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u45 Z1873 45),Z5662,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2831,(R Z6456 u88 88),Z2831,Z2831⟩,(R Z4264 u20 20)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4540 u56 56),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1286 93),(R (R Z5395 u20 20) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2239 u108 108),(R Z5772 u100 100),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3263,Z6851,Z3263,Z3263⟩⟩,⟨⟨(R u12 Z472 12),Z5091,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u124 Z1448 124),Z5497,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u109 Z2409 109),Z5974,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3569,Z7207,Z3569,Z3569⟩⟩,⟨⟨(R Z746 u16 16),(R Z5193 u20 20),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1593 93),Z5591,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2617 113),Z6202,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3881,Z7544,Z3881,Z3881⟩⟩,⟨⟨(R u116 Z1019 116),Z5293,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1962,(R Z5682 u103 103),Z1962,Z1962⟩,⟨Z2942,Z6514,Z2942,Z2942⟩,(R Z4312 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4375,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1107,(R Z5326 u20 20),Z1107,Z1107⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z5711 u100 100),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R Z3020 u60 60),Z6610,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z264,(R Z4608 u56 56),Z264,Z264⟩,⟨Z1348,Z5429,Z1348,Z1348⟩,⟨(R u109 Z2316 109),(R Z5803 u56 56),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3373,(R Z6973 u88 88),Z3373,Z3373⟩⟩,⟨⟨Z525,Z5121,Z525,Z525⟩,⟨(R u93 Z1495 93),Z5526,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2508 113),Z6046,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3641,Z7257,Z3641,Z3641⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5225 u100 100),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1736,Z5619,Z1736,Z1736⟩,⟨Z2763,Z6358,Z2763,Z2763⟩,⟨Z4170,(R Z7655 u88 88),Z4170,Z4170⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4422,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1151,(R Z5351 u20 20),Z1151,Z1151⟩,⟨Z2144,(R Z5731 u103 103),Z2144,Z2144⟩,⟨Z3051,Z6756,Z3051,Z3051⟩⟩,⟨⟨(R Z321 u8 8),Z4692,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1381,Z5458,Z1381,Z1381⟩,⟨(R u45 Z2333 45),(R Z5831 u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3464,Z7082,Z3464,Z3464⟩⟩,⟨⟨(R u12 Z567 12),(R Z5150 u100 100),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1528 93),(R (R Z5547 u56 56) u100 100),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2531 49),Z6108,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3733,Z7345,Z3733,Z3733⟩⟩,⟨⟨Z924,(R Z5250 u103 103),Z924,Z924⟩,⟨(R (R Z1814 u100 100) u103 103),Z5641,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2784,Z6412,Z2784,Z2784⟩,⟨Z4226,Z7743,Z4226,Z4226⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4486,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1196 u88 88),(R (R Z5376 u20 20) u100 100),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2189,(R Z5754 u100 100),Z2189,Z2189⟩,⟨(R Z3205 u128 128),Z6830,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R Z5075 u20 20),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1411,Z5479,Z1411,Z1411⟩,⟨(R u109 Z2365 109),(R Z5859 u56 56),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3536,Z7175,Z3536,Z3536⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5173,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1565 29),Z5572,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2589 49),Z6170,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3856,Z7514,Z3856,Z3856⟩⟩,⟨⟨Z969,(R Z5275 u100 100),Z969,Z969⟩,⟨(R Z1920 u103 103),(R Z5666 u100 100),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2837 u103 103),(R Z6462 u88 88),(R Z2837 u103 103),(R Z2837 u103 103)⟩,(R (R Z4274 u20 20) u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4552,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1299 93),(R Z5403 u20 20),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u44 (R u12 Z2246 12) 44),(R Z5777 u100 100),(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨(R u64 Z3280 64),Z6887,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z495,Z5096,Z495,Z495⟩,⟨(R u124 Z1457 124),Z5502,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2421 109),(R Z5984 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3578,Z7217,Z3578,Z3578⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z5198 u20 20) u100 100),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u64 Z1621 64),Z5596,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u124 (R u116 Z2665 116) 124),Z6222,(R u124 (R u116 Z2665 116) 124),(R u124 (R u116 Z2665 116) 124)⟩,⟨Z3892,Z7578,Z3892,Z3892⟩⟩,⟨⟨(R u116 Z1030 116),(R Z5299 u56 56),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1972,Z5687,Z1972,Z1972⟩,⟨(R u124 Z2975 124),Z6526,(R u124 Z2975 124),(R u124 Z2975 124)⟩,Z4322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4338 u103 103),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u29 Z1044 29),Z5306,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1983,(R Z5694 u56 56),Z1983,Z1983⟩,⟨(R u124 Z2984 124),Z6550,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),(R Z4564 u100 100),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1316,(R Z5410 u20 20),Z1316,Z1316⟩,⟨(R u44 (R u12 Z2255 12) 44),(R (R Z5784 u56 56) u100 100),(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z3320,Z6907,Z3320,Z3320⟩⟩,⟨⟨(R Z508 u76 76),Z5103,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1484 93),(R Z5511 u100 100),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u80 Z2470 80),Z5994,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3594,(R Z7233 u88 88),Z3594,Z3594⟩⟩,⟨⟨Z776,(R Z5203 u20 20),Z776,Z776⟩,⟨(R (R Z1654 u88 88) u128 128),Z5603,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2682 49),(R Z6248 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z4134,Z7608,Z4134,Z4134⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4386,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1117,(R (R Z5332 u20 20) u103 103),Z1117,Z1117⟩,⟨(R u72 Z2076 72),Z5718,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u124 Z3030 124),Z6690,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u72 Z277 72),Z4650,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1355,Z5438,Z1355,Z1355⟩,⟨(R u109 Z2321 109),(R Z5812 u56 56),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3385,Z6993,Z3385,Z3385⟩⟩,⟨⟨Z554,Z5132,Z554,Z554⟩,⟨(R u29 Z1501 29),(R Z5532 u100 100),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2513 113),Z6058,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3649,Z7311,Z3649,Z3649⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5233,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1760 u100 100),(R Z5625 u103 103),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2772,Z6372,Z2772,Z2772⟩,⟨(R Z4192 u20 20),Z7689,(R Z4192 u20 20),(R Z4192 u20 20)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4438 u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1160,(R (R Z5359 u20 20) u56 56),Z1160,Z1160⟩,⟨Z2170,Z5737,Z2170,Z2170⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),Z6769,(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u72 Z329 72),(R Z4714 u56 56),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1394,(R Z5464 u100 100),Z1394,Z1394⟩,⟨(R u45 Z2338 45),(R Z5839 u56 56),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3491,Z7087,Z3491,Z3491⟩⟩,⟨⟨(R u12 Z579 12),Z5158,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1533 93),Z5553,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u116 (R u113 Z2552 113) 116),(R Z6124 u88 88),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,⟨Z3767,Z7490,Z3767,Z3767⟩⟩,⟨⟨Z931,(R Z5258 u100 100),Z931,Z931⟩,⟨(R u44 Z1823 44),(R Z5649 u56 56),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R Z2810 u56 56),Z6430,(R Z2810 u56 56),(R Z2810 u56 56)⟩,Z4250⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4510,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z5383 u20 20),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2229,(R (R Z5762 u100 100) u103 103),Z2229,Z2229⟩,⟨Z3211,Z6839,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z440 65),(R Z5083 u20 20),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u12 Z1419 12),(R Z5487 u103 103),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2386 45),(R Z5871 u56 56),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3547,Z7183,Z3547,Z3547⟩⟩,⟨⟨(R u80 Z708 80),Z5181,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1580 93),Z5579,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u116 (R u113 Z2604 113) 116),Z6184,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,⟨Z3873,Z7531,Z3873,Z3873⟩⟩,⟨⟨Z983,Z5283,Z983,Z983⟩,⟨Z1943,Z5674,Z1943,Z1943⟩,⟨(R u116 Z2872 116),(R Z6482 u88 88),(R u116 Z2872 116),(R u116 Z2872 116)⟩,(R Z4294 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4350,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1082 93),(R Z5313 u20 20),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1998,Z5700,Z1998,Z1998⟩,⟨(R u124 Z2988 124),Z6570,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4576 u56 56) u100 100),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1328,(R Z5417 u20 20),Z1328,Z1328⟩,⟨(R u45 Z2300 45),(R (R Z5792 u56 56) u103 103),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3337,(R Z6947 u88 88),Z3337,Z3337⟩⟩,⟨⟨Z512,Z5108,Z512,Z512⟩,⟨(R u93 Z1488 93),(R Z5517 u56 56),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2491 49),Z6014,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3615,Z7239,Z3615,Z3615⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5213,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5608 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2719 113),Z6262,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z4146,(R Z7638 u88 88),Z4146,Z4146⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4394,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1142 u88 88),(R (R Z5336 u20 20) u56 56),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2115 109),Z5723,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3034 124),Z6738,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u72 Z289 72),Z4666,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1359,(R Z5444 u100 100),Z1359,Z1359⟩,⟨(R u109 Z2325 109),(R (R Z5819 u56 56) u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3454,Z7027,Z3454,Z3454⟩⟩,⟨⟨Z558,(R Z5138 u100 100),Z558,Z558⟩,⟨(R u29 Z1505 29),(R Z5538 u56 56),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2517 113),Z6082,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3675,Z7322,Z3675,Z3675⟩⟩,⟨⟨(R Z906 u20 20),Z5240,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1765,(R Z5631 u103 103),Z1765,Z1765⟩,⟨Z2776,Z6390,Z2776,Z2776⟩,⟨Z4202,Z7700,Z4202,Z4202⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4454 u56 56),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1170,(R Z5368 u20 20),Z1170,Z1170⟩,⟨Z2182,Z5742,Z2182,Z2182⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6798,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u72 Z380 72),(R Z5057 u20 20),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1402,(R Z5468 u100 100),Z1402,Z1402⟩,⟨(R u109 Z2358 109),Z5846,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3500,(R Z7107 u88 88),Z3500,Z3500⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z5163,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1552,(R Z5561 u103 103),Z1552,Z1552⟩,⟨(R u113 Z2556 113),Z6136,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3817,(R Z7501 u88 88),Z3817,Z3817⟩⟩,⟨⟨Z936,(R Z5264 u56 56),Z936,Z936⟩,⟨Z1831,Z5658,Z1831,Z1831⟩,⟨Z2820,(R Z6451 u88 88),Z2820,Z2820⟩,(R Z4258 u20 20)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4530,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1254,(R (R Z5391 u20 20) u103 103),Z1254,Z1254⟩,⟨(R Z2236 u108 108),(R Z5768 u100 100),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3259 u128 128),Z6845,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z459,Z5088,Z459,Z459⟩,⟨(R u124 Z1443 124),Z5493,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2396 45),Z5962,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3563,Z7204,Z3563,Z3563⟩⟩,⟨⟨Z722,(R Z5188 u56 56),Z722,Z722⟩,⟨(R u93 Z1590 93),Z5586,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2614 113),Z6192,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3878,Z7537,Z3878,Z3878⟩⟩,⟨⟨Z988,(R (R Z5288 u56 56) u103 103),Z988,Z988⟩,⟨Z1949,Z5679,Z1949,Z1949⟩,⟨(R u113 Z2921 113),Z6498,(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4306 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4366,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1098,(R Z5321 u20 20),Z1098,Z1098⟩,⟨Z2030,Z5707,Z2030,Z2030⟩,⟨Z2997,Z6588,Z2997,Z2997⟩⟩,⟨⟨Z247,(R Z4588 u100 100),Z247,Z247⟩,⟨Z1333,Z5425,Z1333,Z1333⟩,⟨(R u109 Z2313 109),Z5800,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3357,Z6956,Z3357,Z3357⟩⟩,⟨⟨(R u12 Z519 12),Z5113,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1492 93),(R Z5522 u100 100),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2505 49),Z6030,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3633,Z7248,Z3633,Z3633⟩⟩,⟨⟨(R u80 Z819 80),(R Z5218 u56 56),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1723,(R Z5615 u100 100),Z1723,Z1723⟩,⟨(R Z2756 u56 56),Z6350,(R Z2756 u56 56),(R Z2756 u56 56)⟩,⟨(R Z4158 u103 103),(R Z7644 u88 88),(R Z4158 u103 103),(R Z4158 u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4414,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1147 u88 88),(R Z5346 u20 20),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2128 109),(R Z5727 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3042,Z6753,Z3042,Z3042⟩⟩,⟨⟨Z300,Z4686,Z300,Z300⟩,⟨Z1370,Z5453,Z1370,Z1370⟩,⟨(R u45 Z2330 45),(R Z5826 u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3460,Z7055,Z3460,Z3460⟩⟩,⟨⟨(R Z562 u76 76),(R Z5144 u56 56),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1509 29),(R Z5544 u100 100),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2528 49),Z6102,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3689,(R Z7339 u88 88),Z3689,Z3689⟩⟩,⟨⟨Z921,Z5246,Z921,Z921⟩,⟨Z1789,Z5637,Z1789,Z1789⟩,⟨Z2781,Z6406,Z2781,Z2781⟩,⟨(R Z4214 u100 100),Z7736,(R Z4214 u100 100),(R Z4214 u100 100)⟩⟩⟩,⟨⟨⟨Z87,(R Z4474 u100 100),Z87,Z87⟩,⟨Z1192,(R (R Z5373 u20 20) u100 100),Z1192,Z1192⟩,⟨(R Z2186 u108 108),(R Z5748 u56 56),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u64 Z3169 64),(R Z6820 u88 88),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u72 Z386 72),Z5071,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1408,Z5474,Z1408,Z1408⟩,⟨(R u109 Z2362 109),(R Z5853 u56 56),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3506,Z7129,Z3506,Z3506⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5168 u56 56) u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1556 29),(R Z5568 u56 56),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2586 49),Z6154,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3852,(R Z7508 u88 88),Z3852,Z3852⟩⟩,⟨⟨Z962,(R Z5271 u100 100),Z962,Z962⟩,⟨(R u109 Z1905 109),(R Z5663 u100 100),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2834 u103 103),(R Z6457 u88 88),(R Z2834 u103 103),(R Z2834 u103 103)⟩,(R Z4266 u20 20)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4546,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1287 93),(R Z5397 u20 20),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2240 u108 108),(R Z5773 u100 100),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u64 Z3267 64),Z6852,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u12 Z475 12),(R Z5092 u100 100),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1450,Z5498,Z1450,Z1450⟩,⟨(R u109 Z2411 109),Z5978,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3572,Z7210,Z3572,Z3572⟩⟩,⟨⟨(R Z747 u16 16),(R Z5194 u20 20),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1594 93),Z5592,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u124 (R u116 Z2659 116) 124),Z6214,(R u124 (R u116 Z2659 116) 124),(R u124 (R u116 Z2659 116) 124)⟩,⟨Z3883,(R Z7567 u88 88),Z3883,Z3883⟩⟩,⟨⟨(R u116 Z1024 116),(R Z5294 u56 56),(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1966,(R (R Z5683 u56 56) u103 103),Z1966,Z1966⟩,⟨Z2946,Z6518,Z2946,Z2946⟩,Z4314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4378,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1108,(R Z5327 u20 20),Z1108,Z1108⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z5712 u100 100),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R Z3023 u60 60),Z6614,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z267,Z4614,Z267,Z267⟩,⟨Z1349,Z5432,Z1349,Z1349⟩,⟨(R u109 Z2317 109),Z5805,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3375,(R Z6974 u88 88),Z3375,Z3375⟩⟩,⟨⟨Z528,Z5122,Z528,Z528⟩,⟨(R u93 Z1496 93),Z5527,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2509 113),Z6048,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3642,Z7284,Z3642,Z3642⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5227 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1737,Z5620,Z1737,Z1737⟩,⟨Z2764,Z6362,Z2764,Z2764⟩,⟨(R Z4174 u56 56),(R Z7662 u88 88),(R Z4174 u56 56),(R Z4174 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4426,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1153,(R Z5352 u20 20),Z1153,Z1153⟩,⟨(R u44 Z2150 44),Z5732,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u124 (R u116 Z3080 116) 124),Z6760,(R u124 (R u116 Z3080 116) 124),(R u124 (R u116 Z3080 116) 124)⟩⟩,⟨⟨(R Z322 u8 8),(R Z4694 u56 56),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1382,Z5459,Z1382,Z1382⟩,⟨(R u45 Z2334 45),(R (R Z5833 u56 56) u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3465,(R Z7083 u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R Z5152 u100 100),(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u93 Z1529 93),(R Z5549 u100 100),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2532 49),Z6114,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3735,Z7353,Z3735,Z3735⟩⟩,⟨⟨Z926,Z5251,Z926,Z926⟩,⟨(R Z1817 u103 103),(R Z5643 u56 56),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2785,Z6414,Z2785,Z2785⟩,⟨Z4230,Z7744,Z4230,Z4230⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4490,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1197 u88 88),(R (R Z5377 u20 20) u100 100),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u44 Z2197 44),(R (R Z5757 u56 56) u100 100),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z3206 u128 128),Z6831,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R (R Z5078 u20 20) u100 100),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1412,Z5480,Z1412,Z1412⟩,⟨Z2382,Z5862,Z2382,Z2382⟩,⟨Z3540,(R Z7176 u88 88),Z3540,Z3540⟩⟩,⟨⟨(R Z692 u16 16),(R Z5174 u56 56),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1566 29),(R Z5573 u56 56),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2590 49),Z6171,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3857,Z7517,Z3857,Z3857⟩⟩,⟨⟨Z970,(R Z5276 u100 100),Z970,Z970⟩,⟨Z1924,(R Z5667 u100 100),Z1924,Z1924⟩,⟨(R Z2838 u103 103),(R Z6474 u88 88),(R Z2838 u103 103),(R Z2838 u103 103)⟩,(R (R Z4276 u20 20) u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4556 u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1304,(R (R Z5404 u20 20) u56 56),Z1304,Z1304⟩,⟨(R u44 Z2247 44),(R Z5778 u100 100),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u64 (R (R Z3285 u56 56) u60 60) 64),Z6896,(R u64 (R (R Z3285 u56 56) u60 60) 64),(R u64 (R (R Z3285 u56 56) u60 60) 64)⟩⟩,⟨⟨Z503,Z5097,Z503,Z503⟩,⟨(R Z1460 u76 76),(R Z5504 u56 56),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 Z2424 109),Z5986,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3581,Z7219,Z3581,Z3581⟩⟩,⟨⟨(R u80 Z756 80),(R Z5199 u20 20),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u64 Z1624 64),Z5597,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u124 (R u116 Z2669 116) 124),Z6238,(R u124 (R u116 Z2669 116) 124),(R u124 (R u116 Z2669 116) 124)⟩,⟨Z4122,Z7580,Z4122,Z4122⟩⟩,⟨⟨(R u116 Z1031 116),Z5301,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1973,Z5688,Z1973,Z1973⟩,⟨(R u124 Z2976 124),Z6534,(R u124 Z2976 124),(R u124 Z2976 124)⟩,Z4326⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4340 u103 103),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u93 Z1070 93),(R Z5308 u56 56),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1984,Z5696,Z1984,Z1984⟩,⟨(R u124 Z2985 124),Z6554,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u72 Z173 72),(R Z4568 u100 100),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1321,(R Z5411 u20 20),Z1321,Z1321⟩,⟨(R u44 (R u12 Z2257 12) 44),(R (R Z5785 u56 56) u100 100),(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z3325,Z6912,Z3325,Z3325⟩⟩,⟨⟨(R Z509 u76 76),Z5104,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1485 93),Z5514,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u80 Z2476 80),Z5996,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3595,(R Z7234 u88 88),Z3595,Z3595⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R Z5204 u20 20) u56 56),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5604 u56 56),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2708 113),Z6250,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z4136,(R Z7633 u88 88),Z4136,Z4136⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4388,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1119,(R Z5333 u20 20),Z1119,Z1119⟩,⟨Z2083,Z5719,Z2083,Z2083⟩,⟨(R u124 Z3031 124),Z6694,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u72 Z285 72),Z4652,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1356,(R Z5439 u56 56),Z1356,Z1356⟩,⟨(R u109 Z2322 109),(R Z5813 u56 56),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3433,Z7001,Z3433,Z3433⟩⟩,⟨⟨Z555,Z5133,Z555,Z555⟩,⟨(R u29 Z1502 29),Z5535,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2514 113),Z6062,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3651,Z7312,Z3651,Z3651⟩⟩,⟨⟨Z883,Z5234,Z883,Z883⟩,⟨(R Z1761 u100 100),(R Z5626 u103 103),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2773,Z6382,Z2773,Z2773⟩,⟨Z4194,Z7692,Z4194,Z4194⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4442,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1161,(R (R Z5363 u20 20) u100 100),Z1161,Z1161⟩,⟨Z2171,Z5738,Z2171,Z2171⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6770,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u72 Z332 72),(R Z4718 u56 56),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1395,(R (R Z5465 u100 100) u103 103),Z1395,Z1395⟩,⟨(R u45 Z2339 45),Z5841,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3495,Z7092,Z3495,Z3495⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z5159,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u93 Z1534 93),Z5554,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2553 113),Z6126,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3811,Z7491,Z3811,Z3811⟩⟩,⟨⟨Z932,Z5261,Z932,Z932⟩,⟨Z1825,Z5652,Z1825,Z1825⟩,⟨Z2815,Z6434,Z2815,Z2815⟩,(R Z4254 u20 20)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4514 u100 100),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R Z5385 u20 20),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨Z2232,(R (R Z5763 u100 100) u103 103),Z2232,Z2232⟩,⟨(R u64 Z3216 64),Z6840,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5084 u20 20) u56 56),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u12 Z1425 12),Z5489,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2393 45),Z5935,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3548,Z7185,Z3548,Z3548⟩⟩,⟨⟨(R u80 Z709 80),Z5182,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1581 93),Z5580,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u116 (R u113 Z2605 113) 116),(R Z6186 u88 88),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,⟨Z3874,Z7534,Z3874,Z3874⟩⟩,⟨⟨Z984,Z5284,Z984,Z984⟩,⟨Z1945,Z5675,Z1945,Z1945⟩,⟨(R u116 Z2878 116),(R Z6486 u88 88),(R u116 Z2878 116),(R u116 Z2878 116)⟩,(R Z4296 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4354 u56 56),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1083 93),(R (R Z5317 u20 20) u100 100),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1999,Z5701,Z1999,Z1999⟩,⟨Z2989,Z6572,Z2989,Z2989⟩⟩,⟨⟨(R u1 Z206 1),(R Z4582 u100 100),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1329,Z5419,Z1329,Z1329⟩,⟨(R u45 Z2304 45),Z5796,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3351,Z6948,Z3351,Z3351⟩⟩,⟨⟨(R u12 Z513 12),Z5109,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1489 93),Z5519,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2494 49),Z6016,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3616,Z7244,Z3616,Z3616⟩⟩,⟨⟨(R u80 Z813 80),Z5215,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5611 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2731,Z6264,Z2731,Z2731⟩,⟨(R Z4150 u100 100),(R Z7639 u88 88),(R Z4150 u100 100),(R Z4150 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4398,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1143 u88 88),(R Z5339 u20 20),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2116 109),Z5724,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3035 124),Z6748,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z290,Z4670,Z290,Z290⟩,⟨Z1360,Z5448,Z1360,Z1360⟩,⟨(R u109 Z2326 109),(R Z5821 u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3455,Z7039,Z3455,Z3455⟩⟩,⟨⟨(R Z559 u76 76),Z5141,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1506 29),Z5540,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2518 113),Z6084,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3680,Z7324,Z3680,Z3680⟩⟩,⟨⟨(R Z907 u20 20),Z5242,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1770,Z5632,Z1770,Z1770⟩,⟨Z2777,Z6394,Z2777,Z2777⟩,⟨Z4206,Z7701,Z4206,Z4206⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4462,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1172,(R (R Z5369 u20 20) u56 56),Z1172,Z1172⟩,⟨(R Z2183 u108 108),(R Z5743 u56 56),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6808,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z5058,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1405,(R (R Z5469 u56 56) u100 100),Z1405,Z1405⟩,⟨(R u109 Z2359 109),(R Z5848 u56 56),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3501,(R Z7110 u88 88),Z3501,Z3501⟩⟩,⟨⟨Z618,Z5164,Z618,Z618⟩,⟨Z1553,(R (R Z5562 u56 56) u103 103),Z1553,Z1553⟩,⟨(R u113 Z2557 113),Z6138,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3818,(R Z7503 u88 88),Z3818,Z3818⟩⟩,⟨⟨(R Z957 u20 20),Z5266,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u44 Z1833 44),(R Z5659 u56 56),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2822,(R Z6452 u88 88),Z2822,Z2822⟩,(R Z4260 u20 20)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4534,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1255 29),(R (R Z5392 u20 20) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2237 u108 108),(R Z5769 u100 100),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3260 u128 128),Z6846,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z466,Z5089,Z466,Z466⟩,⟨Z1444,Z5494,Z1444,Z1444⟩,⟨(R u45 Z2397 45),Z5963,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3564,Z7205,Z3564,Z3564⟩⟩,⟨⟨Z724,(R Z5189 u56 56),Z724,Z724⟩,⟨(R u93 Z1591 93),Z5587,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2615 113),Z6194,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3879,Z7541,Z3879,Z3879⟩⟩,⟨⟨Z1017,(R Z5291 u103 103),Z1017,Z1017⟩,⟨Z1956,(R Z5680 u103 103),Z1956,Z1956⟩,⟨(R u113 Z2927 113),Z6500,(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R Z4308 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4370,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1099,(R Z5322 u20 20),Z1099,Z1099⟩,⟨Z2031,(R (R Z5709 u100 100) u103 103),Z2031,Z2031⟩,⟨Z2999,Z6590,Z2999,Z2999⟩⟩,⟨⟨Z255,Z4594,Z255,Z255⟩,⟨Z1335,Z5426,Z1335,Z1335⟩,⟨(R u109 Z2314 109),Z5801,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3359,Z6957,Z3359,Z3359⟩⟩,⟨⟨(R u12 Z522 12),Z5114,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1493 93),(R Z5524 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2506 113),Z6034,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3635,Z7249,Z3635,Z3635⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5221,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1734,(R Z5616 u100 100),Z1734,Z1734⟩,⟨(R Z2757 u56 56),(R Z6354 u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z4162,(R Z7647 u88 88),Z4162,Z4162⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4416,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1148,(R Z5347 u20 20),Z1148,Z1148⟩,⟨Z2133,(R (R Z5728 u56 56) u103 103),Z2133,Z2133⟩,⟨Z3043,Z6754,Z3043,Z3043⟩⟩,⟨⟨Z314,Z4688,Z314,Z314⟩,⟨Z1374,(R Z5454 u100 100),Z1374,Z1374⟩,⟨(R u45 Z2331 45),(R Z5827 u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3462,(R Z7056 u88 88),Z3462,Z3462⟩⟩,⟨⟨(R Z563 u76 76),Z5146,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1510 29),(R Z5545 u100 100),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2529 49),Z6103,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3690,(R Z7341 u88 88),Z3690,Z3690⟩⟩,⟨⟨Z922,(R Z5248 u100 100),Z922,Z922⟩,⟨(R (R Z1812 u100 100) u103 103),Z5638,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2782,Z6408,Z2782,Z2782⟩,⟨(R Z4216 u100 100),Z7737,(R Z4216 u100 100),(R Z4216 u100 100)⟩⟩⟩,⟨⟨⟨Z88,Z4478,Z88,Z88⟩,⟨Z1193,(R (R (R Z5374 u20 20) u100 100) u103 103),Z1193,Z1193⟩,⟨Z2187,(R Z5749 u56 56),Z2187,Z2187⟩,⟨Z3183,(R Z6821 u88 88),Z3183,Z3183⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z5072,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1409,Z5476,Z1409,Z1409⟩,⟨(R u109 Z2363 109),Z5856,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3528,Z7137,Z3528,Z3528⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5171 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1557 29),Z5570,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2587 49),Z6156,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3854,(R Z7509 u88 88),Z3854,Z3854⟩⟩,⟨⟨Z967,(R Z5272 u100 100),Z967,Z967⟩,⟨(R u109 Z1906 109),(R (R Z5664 u100 100) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2835,(R Z6458 u88 88),Z2835,Z2835⟩,(R Z4268 u20 20)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4548,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1292 93),(R Z5398 u20 20),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2241,(R Z5774 u100 100),Z2241,Z2241⟩,⟨(R u64 Z3268 64),Z6853,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z478,Z5093,Z478,Z478⟩,⟨(R u124 Z1452 124),(R Z5499 u56 56),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2412 109),Z5980,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3574,Z7212,Z3574,Z3574⟩⟩,⟨⟨(R Z748 u16 16),(R Z5196 u20 20),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1595 93),Z5593,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u116 Z2661 116),Z6215,(R u116 Z2661 116),(R u116 Z2661 116)⟩,⟨Z3885,(R Z7570 u88 88),Z3885,Z3885⟩⟩,⟨⟨(R u116 Z1025 116),Z5296,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1969,(R Z5685 u103 103),Z1969,Z1969⟩,⟨Z2965,Z6520,Z2965,Z2965⟩,Z4316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4381 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1111,(R Z5328 u20 20),Z1111,Z1111⟩,⟨Z2070,(R (R Z5713 u56 56) u100 100),Z2070,Z2070⟩,⟨(R u124 Z3026 124),Z6616,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z268 u8 8),Z4618,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1352,(R Z5433 u100 100),Z1352,Z1352⟩,⟨(R u109 Z2318 109),Z5806,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3378,(R Z6979 u88 88),Z3378,Z3378⟩⟩,⟨⟨Z531,(R Z5123 u56 56),Z531,Z531⟩,⟨(R u93 Z1497 93),(R Z5528 u56 56),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2510 113),Z6050,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3644,Z7307,Z3644,Z3644⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5228,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1755,(R Z5621 u56 56),Z1755,Z1755⟩,⟨Z2768,Z6366,Z2768,Z2768⟩,⟨Z4182,(R Z7663 u88 88),Z4182,Z4182⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4430 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1154,(R Z5354 u20 20),Z1154,Z1154⟩,⟨(R u44 Z2151 44),Z5733,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 Z3082 124),Z6761,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4696 u56 56),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1383,(R Z5460 u56 56),Z1383,Z1383⟩,⟨(R u45 Z2335 45),(R (R Z5834 u56 56) u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3467,Z7084,Z3467,Z3467⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z5153 u56 56) u100 100),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1530 93),(R Z5550 u100 100),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u116 (R u113 Z2549 113) 116),Z6118,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,⟨Z3741,Z7354,Z3741,Z3741⟩⟩,⟨⟨Z927,Z5253,Z927,Z927⟩,⟨Z1819,Z5645,Z1819,Z1819⟩,⟨Z2786,Z6416,Z2786,Z2786⟩,⟨Z4234,Z7745,Z4234,Z4234⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4494,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1198 u88 88),(R (R (R Z5378 u20 20) u56 56) u100 100),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u44 Z2198 44),(R Z5759 u100 100),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R Z3207 u128 128),Z6834,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z5079 u20 20),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1413,(R Z5482 u103 103),Z1413,Z1413⟩,⟨(R u45 Z2383 45),(R Z5864 u56 56),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3542,Z7177,Z3542,Z3542⟩⟩,⟨⟨(R Z694 u16 16),Z5177,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1567 29),Z5575,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2591 49),Z6172,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3861,Z7522,Z3861,Z3861⟩⟩,⟨⟨Z979,Z5279,Z979,Z979⟩,⟨Z1936,(R (R Z5668 u56 56) u100 100),Z1936,Z1936⟩,⟨(R Z2839 u103 103),(R Z6476 u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩,(R (R Z4282 u20 20) u103 103)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4558 u100 100) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1307,(R Z5406 u20 20),Z1307,Z1307⟩,⟨(R u44 (R u12 Z2249 12) 44),(R (R Z5779 u56 56) u100 100),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨(R u64 (R (R Z3290 u56 56) u60 60) 64),Z6901,(R u64 (R (R Z3290 u56 56) u60 60) 64),(R u64 (R (R Z3290 u56 56) u60 60) 64)⟩⟩,⟨⟨Z504,(R Z5098 u56 56),Z504,Z504⟩,⟨(R u29 Z1473 29),(R Z5505 u56 56),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2433 u103 103),Z5988,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3585,(R Z7227 u88 88),Z3585,Z3585⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z5200 u20 20) u103 103),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R Z1627 u16 16),(R Z5598 u100 100),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u124 (R u116 Z2672 116) 124),Z6242,(R u124 (R u116 Z2672 116) 124),(R u124 (R u116 Z2672 116) 124)⟩,⟨(R Z4126 u20 20),Z7588,(R Z4126 u20 20),(R Z4126 u20 20)⟩⟩,⟨⟨(R u116 Z1035 116),Z5302,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1974,(R Z5689 u56 56),Z1974,Z1974⟩,⟨Z2978,Z6536,Z2978,Z2978⟩,(R Z4330 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4342,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u93 Z1076 93),(R Z5309 u56 56),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1987,Z5697,Z1987,Z1987⟩,⟨(R u124 Z2986 124),Z6556,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u72 Z179 72),(R Z4572 u100 100),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1322,(R (R Z5413 u20 20) u56 56),Z1322,Z1322⟩,⟨(R u44 (R u12 Z2260 12) 44),(R Z5788 u100 100),(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z3328,Z6918,Z3328,Z3328⟩⟩,⟨⟨Z510,(R Z5105 u100 100),Z510,Z510⟩,⟨(R u93 Z1486 93),Z5515,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2482 u108 108) u128 128),Z5998,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3613,(R Z7235 u88 88),Z3613,Z3613⟩⟩,⟨⟨(R u80 Z807 80),(R Z5206 u20 20),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5606,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2713 113),Z6254,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z4138,(R Z7634 u88 88),Z4138,Z4138⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4390 u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1120,(R Z5334 u20 20),Z1120,Z1120⟩,⟨(R u45 Z2084 45),Z5720,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3032 124),Z6714,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u72 Z287 72),Z4654,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1357,Z5441,Z1357,Z1357⟩,⟨(R u109 Z2323 109),Z5816,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3451,Z7004,Z3451,Z3451⟩⟩,⟨⟨Z556,(R Z5134 u56 56),Z556,Z556⟩,⟨(R u29 Z1503 29),Z5536,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2515 113),Z6066,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3671,Z7315,Z3671,Z3671⟩⟩,⟨⟨Z900,Z5236,Z900,Z900⟩,⟨(R Z1762 u100 100),(R Z5627 u103 103),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2774,Z6384,Z2774,Z2774⟩,⟨Z4196,Z7694,Z4196,Z4196⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4446,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1167,(R Z5364 u20 20),Z1167,Z1167⟩,⟨Z2172,(R Z5739 u56 56),Z2172,Z2172⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6771,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u72 Z334 72),Z4730,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1396,(R Z5466 u100 100),Z1396,Z1396⟩,⟨(R u109 Z2356 109),Z5842,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3496,Z7093,Z3496,Z3496⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),Z5160,(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨(R u93 Z1535 93),(R Z5555 u56 56),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2554 113),Z6130,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3813,Z7492,Z3813,Z3813⟩⟩,⟨⟨Z933,Z5262,Z933,Z933⟩,⟨(R u44 Z1827 44),(R Z5653 u100 100),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2817,Z6436,Z2817,Z2817⟩,(R Z4256 u20 20)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4516 u100 100),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R Z5386 u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨Z2234,(R (R (R Z5764 u56 56) u100 100) u103 103),Z2234,Z2234⟩,⟨Z3237,Z6843,Z3237,Z3237⟩⟩,⟨⟨(R u65 Z446 65),(R Z5086 u20 20),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1435 u20 20) u60 60),(R Z5490 u56 56),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u45 Z2394 45),Z5954,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3550,Z7202,Z3550,Z3550⟩⟩,⟨⟨(R u80 Z711 80),(R Z5183 u56 56),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1582 93),(R Z5582 u56 56),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2612 113),Z6190,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3875,Z7535,Z3875,Z3875⟩⟩,⟨⟨Z985,(R Z5286 u103 103),Z985,Z985⟩,⟨Z1946,(R Z5676 u56 56),Z1946,Z1946⟩,⟨(R (R Z2890 u88 88) u128 128),Z6494,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩,(R (R Z4298 u20 20) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4356 u56 56),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1095,(R Z5318 u20 20),Z1095,Z1095⟩,⟨Z2001,(R Z5703 u56 56),Z2001,Z2001⟩,⟨Z2990,Z6582,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z233 65),(R Z4584 u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1330,Z5422,Z1330,Z1330⟩,⟨(R u45 Z2309 45),Z5797,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3352,Z6950,Z3352,Z3352⟩⟩,⟨⟨(R u12 Z515 12),Z5110,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u93 Z1490 93),Z5520,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2497 49),Z6018,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3620,Z7245,Z3620,Z3620⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5216,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5612 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2734,Z6274,Z2734,Z2734⟩,⟨(R Z4152 u100 100),(R Z7641 u88 88),(R Z4152 u100 100),(R Z4152 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4402,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1144 u88 88),(R Z5341 u20 20),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2121 109),(R Z5725 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3037,Z6751,Z3037,Z3037⟩⟩,⟨⟨Z292,(R Z4678 u56 56),Z292,Z292⟩,⟨Z1368,Z5449,Z1368,Z1368⟩,⟨(R u109 Z2328 109),(R Z5823 u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3456,Z7042,Z3456,Z3456⟩⟩,⟨⟨(R Z560 u76 76),Z5142,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1507 29),Z5541,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2519 113),Z6086,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3682,Z7328,Z3682,Z3682⟩⟩,⟨⟨Z908,(R Z5243 u56 56),Z908,Z908⟩,⟨Z1787,Z5633,Z1787,Z1787⟩,⟨Z2778,(R Z6402 u88 88),Z2778,Z2778⟩,⟨Z4210,Z7702,Z4210,Z4210⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4466,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1174,(R Z5371 u20 20),Z1174,Z1174⟩,⟨(R Z2184 u108 108),Z5745,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6810,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u72 Z383 72),Z5068,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1406,(R Z5472 u100 100),Z1406,Z1406⟩,⟨(R u109 Z2360 109),(R Z5849 u56 56),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3503,(R Z7113 u88 88),Z3503,Z3503⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5165 u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1554 29),Z5566,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2558 113),Z6140,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3823,(R Z7504 u88 88),Z3823,Z3823⟩⟩,⟨⟨(R Z959 u20 20),Z5267,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u44 Z1836 44),Z5661,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2828,(R Z6454 u88 88),Z2828,Z2828⟩,(R Z4262 u20 20)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4538 u56 56),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1281 93),(R (R (R Z5393 u20 20) u56 56) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2238 u108 108),(R (R Z5770 u56 56) u100 100),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3261 u128 128),Z6848,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u12 Z471 12),Z5090,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u124 Z1446 124),(R Z5495 u56 56),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2398 45),Z5966,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3566,Z7206,Z3566,Z3566⟩⟩,⟨⟨(R Z745 u16 16),Z5192,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1592 93),Z5589,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2616 113),Z6198,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3880,Z7543,Z3880,Z3880⟩⟩,⟨⟨Z1018,Z5292,Z1018,Z1018⟩,⟨Z1957,(R Z5681 u103 103),Z1957,Z1957⟩,⟨(R u113 Z2934 113),Z6502,(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4310 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4374,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1101,(R (R Z5323 u20 20) u56 56),Z1101,Z1101⟩,⟨Z2032,(R Z5710 u100 100),Z2032,Z2032⟩,⟨Z3018,Z6594,Z3018,Z3018⟩⟩,⟨⟨Z256,(R Z4606 u56 56),Z256,Z256⟩,⟨Z1347,(R Z5427 u56 56),Z1347,Z1347⟩,⟨(R u109 Z2315 109),Z5802,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3372,(R Z6971 u88 88),Z3372,Z3372⟩⟩,⟨⟨Z524,Z5116,Z524,Z524⟩,⟨(R u93 Z1494 93),Z5525,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2507 113),Z6035,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3639,Z7253,Z3639,Z3639⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z5223,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1735,Z5618,Z1735,Z1735⟩,⟨Z2762,(R Z6356 u88 88),Z2762,Z2762⟩,⟨Z4166,(R Z7652 u88 88),Z4166,Z4166⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4418,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1149,(R (R Z5348 u20 20) u56 56),Z1149,Z1149⟩,⟨Z2136,(R Z5730 u103 103),Z2136,Z2136⟩,⟨Z3044,Z6755,Z3044,Z3044⟩⟩,⟨⟨Z320,Z4690,Z320,Z320⟩,⟨Z1380,Z5457,Z1380,Z1380⟩,⟨(R u45 Z2332 45),(R (R Z5828 u56 56) u103 103),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3463,Z7064,Z3463,Z3463⟩⟩,⟨⟨Z564,Z5147,Z564,Z564⟩,⟨(R u93 Z1527 93),(R Z5546 u100 100),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2530 49),Z6106,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3691,Z7344,Z3691,Z3691⟩⟩,⟨⟨Z923,Z5249,Z923,Z923⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5639 u56 56),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2783,Z6410,Z2783,Z2783⟩,⟨Z4218,Z7738,Z4218,Z4218⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4482 u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1195 u88 88),(R (R Z5375 u20 20) u100 100),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2188 u108 108),Z5752,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3202,Z6829,Z3202,Z3202⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z5074 u20 20),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1410,(R Z5477 u56 56),Z1410,Z1410⟩,⟨(R u109 Z2364 109),(R Z5858 u56 56),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3531,Z7148,Z3531,Z3531⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5172,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1564 29),Z5571,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2588 49),Z6158,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3855,Z7513,Z3855,Z3855⟩⟩,⟨⟨Z968,(R (R Z5273 u56 56) u100 100),Z968,Z968⟩,⟨(R u109 Z1917 109),(R Z5665 u100 100),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2836 u103 103),(R Z6460 u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩,(R Z4270 u20 20)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4550,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1293 93),(R (R Z5399 u20 20) u56 56),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2243 44),(R (R Z5775 u56 56) u100 100),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u64 Z3274 64),Z6860,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z492,Z5095,Z492,Z492⟩,⟨(R u124 Z1454 124),Z5501,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u109 Z2420 109),(R Z5982 u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3575,Z7216,Z3575,Z3575⟩⟩,⟨⟨Z750,(R Z5197 u20 20),Z750,Z750⟩,⟨Z1606,(R Z5594 u56 56),Z1606,Z1606⟩,⟨(R u124 (R u116 Z2663 116) 124),Z6218,(R u124 (R u116 Z2663 116) 124),(R u124 (R u116 Z2663 116) 124)⟩,⟨Z3890,(R Z7576 u88 88),Z3890,Z3890⟩⟩,⟨⟨Z1029,Z5298,Z1029,Z1029⟩,⟨Z1971,(R Z5686 u103 103),Z1971,Z1971⟩,⟨(R u124 Z2973 124),Z6522,(R u124 Z2973 124),(R u124 Z2973 124)⟩,Z4318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4382 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1114,(R (R Z5330 u20 20) u100 100),Z1114,Z1114⟩,⟨(R u72 Z2071 72),(R Z5715 u100 100),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u124 Z3028 124),Z6622,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4626 u103 103),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1353,Z5434,Z1353,Z1353⟩,⟨(R u109 Z2319 109),(R Z5807 u56 56),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3382,Z6987,Z3382,Z3382⟩⟩,⟨⟨Z550,Z5126,Z550,Z550⟩,⟨(R u93 Z1499 93),Z5530,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2511 113),(R Z6054 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3645,(R Z7308 u88 88),Z3645,Z3645⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5230,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1756,Z5623,Z1756,Z1756⟩,⟨Z2769,Z6368,Z2769,Z2769⟩,⟨Z4186,(R Z7679 u88 88),Z4186,Z4186⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4432 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1155,(R Z5357 u20 20),Z1155,Z1155⟩,⟨(R u44 Z2152 44),(R Z5734 u56 56),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 (R u116 Z3087 116) 124),(R Z6767 u88 88),(R u124 (R u116 Z3087 116) 124),(R u124 (R u116 Z3087 116) 124)⟩⟩,⟨⟨(R Z324 u8 8),Z4702,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1384,Z5462,Z1384,Z1384⟩,⟨(R u45 Z2336 45),(R Z5837 u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3488,Z7085,Z3488,Z3488⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R Z5155 u100 100),(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u93 Z1531 93),(R Z5551 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u116 (R u113 Z2550 113) 116),Z6120,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,⟨Z3756,Z7362,Z3756,Z3756⟩⟩,⟨⟨Z928,(R Z5254 u56 56),Z928,Z928⟩,⟨(R u44 Z1820 44),Z5646,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2787,Z6418,Z2787,Z2787⟩,⟨(R Z4238 u56 56),Z7771,(R Z4238 u56 56),(R Z4238 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4498 u56 56),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1199 u88 88),(R (R Z5380 u20 20) u100 100),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u44 Z2199 44),(R Z5760 u100 100),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R Z3208 u128 128),Z6835,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z406,(R Z5081 u20 20),Z406,Z406⟩,⟨Z1414,(R Z5483 u103 103),Z1414,Z1414⟩,⟨(R u45 Z2384 45),(R Z5865 u56 56),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3545,Z7178,Z3545,Z3545⟩⟩,⟨⟨(R Z695 u16 16),Z5178,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1568 29),Z5576,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u116 (R u113 Z2602 113) 116),Z6178,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,⟨Z3866,Z7523,Z3866,Z3866⟩⟩,⟨⟨Z980,Z5280,Z980,Z980⟩,⟨Z1937,(R Z5670 u100 100),Z1937,Z1937⟩,⟨(R u116 Z2867 116),(R Z6478 u88 88),(R u116 Z2867 116),(R u116 Z2867 116)⟩,(R Z4288 u20 20)⟩⟩,⟨⟨⟨Z139,(R (R Z4560 u100 100) u103 103),Z139,Z139⟩,⟨Z1309,(R Z5407 u20 20),Z1309,Z1309⟩,⟨(R u44 (R u12 Z2251 12) 44),(R Z5781 u100 100),(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z3317,Z6903,Z3317,Z3317⟩⟩,⟨⟨(R Z506 u76 76),Z5100,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1477 29),Z5508,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2435,Z5990,Z2435,Z2435⟩,⟨Z3589,(R Z7228 u88 88),Z3589,Z3589⟩⟩,⟨⟨(R u80 Z758 80),(R Z5201 u20 20),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u80 Z1638 80),Z5601,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u116 (R Z2677 u100 100) 116),Z6244,(R u116 (R Z2677 u100 100) 116),(R u116 (R Z2677 u100 100) 116)⟩,⟨(R Z4128 u20 20),Z7589,(R Z4128 u20 20),(R Z4128 u20 20)⟩⟩,⟨⟨(R Z1036 u88 88),(R Z5303 u56 56),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1975,Z5692,Z1975,Z1975⟩,⟨Z2979,Z6538,Z2979,Z2979⟩,Z4334⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29272 ok29272)
