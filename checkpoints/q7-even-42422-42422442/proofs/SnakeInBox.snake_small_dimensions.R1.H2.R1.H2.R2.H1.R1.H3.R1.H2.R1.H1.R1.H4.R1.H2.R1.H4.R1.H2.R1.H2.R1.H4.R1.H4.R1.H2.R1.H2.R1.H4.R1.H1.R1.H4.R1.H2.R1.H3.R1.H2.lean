import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s31248 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178833) (lf 57349) (lf 57349)) (node (lf 3154436111) (lf 1144026466477916236) (lf 3154436111) (lf 3154436111)) (node (lf 8707854109071898083468) (lf 9298077847537477845046) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298240007368016167084) (lf 7969822176946659196936) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5033271307) (lf 10469531676) (lf 5033271307) (lf 5033271307)) (node (lf 93694038668630720082395158) (lf 105564793733166) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108004270019068054) (lf 698140415009931276) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 68727329300533) (lf 9076770943156391444500) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 819742003734659206) (lf 1134992876326379548) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4094074925) (lf 7379481341585722294300) (lf 4094074925) (lf 4094074925)) (node (lf 17114603743) (lf 1062939682415673380) (lf 17114603743) (lf 17114603743)) (node (lf 1153055660596461752) (lf 1153052357631524902) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 810742502000967812) (lf 1144009973803499566) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15369543813) (lf 8855247897879028072492) (lf 15369543813) (lf 15369543813)) (node (lf 16443547845) (lf 138004547862598) (lf 16443547845) (lf 16443547845)) (node (lf 3449251) (lf 1153055659521900632) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597575) (lf 3490145) (lf 1597575) (lf 1597575)) (node (lf 7583686701) (lf 1144037461594194016) (lf 7583686701) (lf 7583686701)) (node (lf 62128917192777) (lf 9298239982621621616704) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192058031) (lf 8560226073697495678984) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 918828891447050372) (lf 12214362166) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9076626847213796245654) (lf 139650057355316) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777865) (lf 1130511268139532302) (lf 1777865) (lf 1777865)) (node (lf 16980549813) (lf 936831191234428950) (lf 16980549813) (lf 16980549813))) (node (node (lf 1261056277933637652) (lf 900827138461597726) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1564735) (lf 7896125283639350624284) (lf 1564735) (lf 1564735)) (node (lf 15101321425) (lf 1130522264866586662) (lf 15101321425) (lf 15101321425)) (node (lf 141304224719085) (lf 9076861034940148318264) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8486322024707295297670) (lf 1144013269854871604) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259986953) (lf 9371864818334892130348) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577847527) (lf 1130531064315183192) (lf 16577847527) (lf 16577847527)) (lf 3522845))) (node (node (node (lf 10000343173) (lf 3309933) (lf 10000343173) (lf 10000343173)) (node (lf 16308953267) (lf 109961632350236) (lf 16308953267) (lf 16308953267)) (node (lf 1990867) (lf 698136016694919176) (lf 1990867) (lf 1990867)) (node (lf 7584211049) (lf 6789140486433576091660) (lf 7584211049) (lf 7584211049))) (node (node (lf 3422724115) (lf 15033172035) (lf 3422724115) (lf 3422724115)) (node (lf 12953526453) (lf 112163608428616) (lf 12953526453) (lf 12953526453)) (node (lf 1728715) (lf 1062934734143586324) (lf 1728715) (lf 1728715)) (node (lf 16577781975) (lf 7674593222366639472676) (lf 16577781975) (lf 16577781975))) (node (node (lf 10551816850382935736334) (lf 810742494416699427) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12819292319) (lf 9297942726354516951070) (lf 12819292319) (lf 12819292319)) (node (lf 942147) (lf 1130522266074546232) (lf 942147) (lf 942147)) (node (lf 9445881521099734106302) (lf 1153040265016705092) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 7046733833) (lf 918839882200670272) (lf 7046733833) (lf 7046733833)) (node (lf 128106595131529) (lf 7896107279136445759534) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943819) (lf 140754334580840) (lf 16040943819) (lf 16040943819)) (lf 3408183))) (node (node (node (lf 10134560903) (lf 3219847) (lf 10134560903) (lf 10134560903)) (node (lf 101716973625493) (lf 131951999451166) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098999269451923604) (lf 972862740790706184) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 1153054011731837160) (lf 1153022669206519822) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10537312389) (lf 878296495806578716) (lf 10537312389) (lf 10537312389)) (node (lf 1564851) (lf 138553498501216) (lf 1564851) (lf 1564851)) (node (lf 15101304989) (lf 1062934734277804054) (lf 15101304989) (lf 15101304989)) (node (lf 16577667257) (lf 1153035864822644772) (lf 16577667257) (lf 16577667257))) (node (node (lf 15033958556) (lf 1080971124496269356) (lf 15033958556) (lf 15033958556)) (node (lf 680003) (lf 7527172388865490616350) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 1130531062973005892) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050817) (lf 140753326932038) (lf 17249050817) (lf 17249050817))) (node (node (lf 3020251173) (lf 963880284506996808) (lf 3020251173) (lf 3020251173)) (node (lf 1679437) (lf 8855337974269622157364) (lf 1679437) (lf 1679437)) (node (lf 132507057873101) (lf 1153002877594271752) (lf 132507057873101) (lf 132507057873101)) (lf 3195205)))) (node (node (node (node (lf 286727) (lf 3424599) (lf 286727) (lf 286727)) (node (lf 61026049777679) (lf 1080981569252753494) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040681615) (lf 9372080996614564446262) (lf 16040681615) (lf 16040681615)) (node (lf 9298240007367613317292) (lf 882780298453483528) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1155085) (lf 13087522846) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407757334) (lf 123156980039726) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332287348809) (lf 882790748511567884) (lf 53332287348809) (lf 53332287348809)) (node (lf 2007283) (lf 9076536757075279380502) (lf 2007283) (lf 2007283))) (node (node (lf 963870386419851398) (lf 1144021518205829148) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8389107757) (lf 9371729701549977747484) (lf 8389107757) (lf 8389107757)) (node (lf 14967038111) (lf 140748494503963) (lf 14967038111) (lf 14967038111)) (node (lf 2072827) (lf 972878680487936056) (lf 2072827) (lf 2072827))) (node (node (lf 1368103) (lf 878307492533633076) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 7896026213243641315372) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 972891879123910736) (lf 1892455) (lf 1892455)) (node (lf 3244301) (lf 9076897092324469669996) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335443) (lf 3195235) (lf 1335443) (lf 1335443)) (node (lf 532525) (lf 1144046255204073507) (lf 532525) (lf 532525)) (node (lf 14027432137) (lf 8855401035659521736776) (lf 14027432137) (lf 14027432137)) (node (lf 17114718443) (lf 8560262102494514708488) (lf 17114718443) (lf 17114718443))) (node (node (lf 1171471) (lf 13087801408) (lf 1171471) (lf 1171471)) (node (lf 35737953558581) (lf 117659958689846) (lf 35737953558581) (lf 35737953558581)) (node (lf 1007709) (lf 1062934733740933134) (lf 1007709) (lf 1007709)) (node (lf 69826975260727) (lf 9076734915458884042774) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1286299) (lf 963857187447791646) (lf 1286299) (lf 1286299)) (node (lf 8523358271) (lf 9372080982320913285148) (lf 8523358271) (lf 8523358271)) (node (lf 17248821469) (lf 1130533259983028262) (lf 17248821469) (lf 17248821469)) (node (lf 9445872513899808129212) (lf 936856480001867844) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 7046750245) (lf 900819985864613942) (lf 7046750245) (lf 7046750245)) (node (lf 57730333745221) (lf 7084360467899201519662) (lf 57730333745221) (lf 57730333745221)) (node (lf 1908841) (lf 1130537661385048152) (lf 1908841) (lf 1908841)) (lf 3490079))) (node (node (node (lf 11074117765) (lf 3482023) (lf 11074117765) (lf 11074117765)) (node (lf 31339638464533) (lf 131951865233436) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564352197) (lf 738675560167014408) (lf 14564352197) (lf 14564352197)) (node (lf 7584161873) (lf 1153022669072302092) (lf 7584161873) (lf 7584161873))) (node (node (lf 12013723795) (lf 16107724912) (lf 12013723795) (lf 12013723795)) (node (lf 499739) (lf 138551887888456) (lf 499739) (lf 499739)) (node (lf 1663131) (lf 140754333892628) (lf 1663131) (lf 1663131)) (node (lf 140204310323383) (lf 8560118002699601379364) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 12819095703) (lf 819749701120606252) (lf 12819095703) (lf 12819095703)) (node (lf 17114325151) (lf 8855247890182446678046) (lf 17114325151) (lf 17114325151)) (node (lf 1925349) (lf 1130533261190987832) (lf 1925349) (lf 1925349)) (node (lf 17249067261) (lf 972891874627551302) (lf 17249067261) (lf 17249067261))) (node (node (lf 7046897673) (lf 963877535526600768) (lf 7046897673) (lf 7046897673)) (node (lf 128107668906121) (lf 8855401021365870575662) (lf 128107668906121) (lf 128107668906121)) (node (lf 68727060930667) (lf 1099009161364930670) (lf 68727060930667) (lf 68727060930667)) (lf 3391803))) (node (node (node (lf 11208417415) (lf 3473789) (lf 11208417415) (lf 11208417415)) (node (lf 134702322458773) (lf 98967589650476) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106488855) (lf 1062934733338279944) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153054011597586640) (lf 1153052356020912142) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1237015) (lf 864780749122306076) (lf 1237015) (lf 1237015)) (node (lf 1466539) (lf 139654889193596) (lf 1466539) (lf 1466539)) (node (lf 16980353229) (lf 140747554906134) (lf 16980353229) (lf 16980353229)) (node (lf 16443580633) (lf 1153051257985663012) (lf 16443580633) (lf 16443580633))) (node (node (lf 352291) (lf 1144008874291871788) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 7896125284738862252062) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 1130537660042870852) (lf 7047258181) (lf 7047258181)) (node (lf 17248952545) (lf 9076770976141740277840) (lf 17248952545) (lf 17248952545))) (node (node (lf 59926403915789) (lf 1135017070347386952) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 9298077846437966217268) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307900154029) (lf 1153003977105915912) (lf 130307900154029) (lf 130307900154029)) (lf 3162439)))) (node (node (node (node (lf 1106053) (lf 3391835) (lf 1106053) (lf 1106053)) (node (lf 855780147877691534) (lf 1135024762163740739) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130855844003982) (lf 9298059838636526469184) (lf 130855844003982) (lf 130855844003982)) (node (lf 69826438291503) (lf 9076680864566774104072) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 95118293049483) (lf 11678277678) (lf 95118293049483) (lf 95118293049483)) (node (lf 101717107859607) (lf 100067638165556) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272279) (lf 1130522263121756172) (lf 15101272279) (lf 15101272279)) (node (lf 16980549861) (lf 1153012774138593302) (lf 16980549861) (lf 16980549861))) (node (node (lf 3825393673) (lf 783713201077731358) (lf 3825393673) (lf 3825393673)) (node (lf 12953559197) (lf 7527091322972686172188) (lf 12953559197) (lf 12953559197)) (node (lf 1843297) (lf 1130504672680280102) (lf 1843297) (lf 1843297)) (node (lf 2072701) (lf 7969930289725995352120) (lf 2072701) (lf 2072701))) (node (node (lf 56628540203047) (lf 963877534721294388) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166964805) (lf 8855301941074556616748) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986864231) (lf 1062963871671484496) (lf 7986864231) (lf 7986864231)) (lf 3178773))) (node (node (node (lf 1409359877) (lf 3178857) (lf 1409359877) (lf 1409359877)) (node (lf 1466419) (lf 1144052852273938499) (lf 1466419) (lf 1466419)) (node (lf 16174948553) (lf 9298122895628379537484) (lf 16174948553) (lf 16174948553)) (node (lf 140203773452463) (lf 1153049057083326472) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 96217938911371) (lf 13423370312) (lf 96217938911371) (lf 96217938911371)) (node (lf 4362543159) (lf 139650191573046) (lf 4362543159) (lf 4362543159)) (node (lf 1810643) (lf 738675560972320788) (lf 1810643) (lf 1810643)) (node (lf 13798732086116386390070) (lf 9076843001849941131286) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1286173) (lf 1080971123556745246) (lf 1286173) (lf 1286173)) (node (lf 4228243487) (lf 7527046288075924013086) (lf 4228243487) (lf 4228243487)) (node (lf 17248821457) (lf 140748628738075) (lf 17248821457) (lf 17248821457)) (node (lf 69826975227967) (lf 7969930296323065118788) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 3825524745) (lf 1008906383028650038) (lf 3825524745) (lf 3825524745)) (node (lf 48933703852041) (lf 7527091332868290822190) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175145189) (lf 140754334449752) (lf 16175145189) (lf 16175145189)) (lf 3309861))) (node (node (node (lf 13221798021) (lf 3277173) (lf 13221798021) (lf 13221798021)) (node (lf 93089501971846011145191444) (lf 95668115193886) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14564237461) (lf 828747552714588168) (lf 14564237461) (lf 14564237461)) (node (lf 141303419363561) (lf 1153035863212032012) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 29139004465171) (lf 17046986878) (lf 29139004465171) (lf 29139004465171)) (node (lf 1007679) (lf 131955086458956) (lf 1007679) (lf 1007679)) (node (lf 8389402717) (lf 828747553654112278) (lf 8389402717) (lf 8389402717)) (node (lf 16577896681) (lf 7674728330355460833316) (lf 16577896681) (lf 16577896681))) (node (node (lf 12953313437) (lf 900827139401121836) (lf 12953313437) (lf 12953313437)) (node (lf 17248559295) (lf 7896026205547059920926) (lf 17248559295) (lf 17248559295)) (node (lf 1925351) (lf 140754334187576) (lf 1925351) (lf 1925351)) (node (lf 17249067249) (lf 140751447654470) (lf 17249067249) (lf 17249067249))) (node (node (lf 7181033515) (lf 1135012670153392192) (lf 7181033515) (lf 7181033515)) (node (lf 1044953874296242312) (lf 7084369478396991160372) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 68727060930637) (lf 140754334679156) (lf 68727060930637) (lf 68727060930637)) (lf 3350935))) (node (node (node (lf 9195012228) (lf 3383707) (lf 9195012228) (lf 9195012228)) (node (lf 9002839869819446395028) (lf 112161729380396) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151126) (lf 1098963530357309448) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443662547) (lf 1153003977911222292) (lf 16443662547) (lf 16443662547))) (node (node (lf 5838921751) (lf 900827138327379996) (lf 5838921751) (lf 5838921751)) (node (lf 2056363) (lf 7526983236581629083676) (lf 2056363) (lf 2056363)) (node (lf 6510338135) (lf 1130494776941264932) (lf 6510338135) (lf 6510338135)) (node (lf 17248886969) (lf 1153022670817132582) (lf 17248886969) (lf 17248886969))) (node (node (lf 1400995) (lf 819750800632234030) (lf 1400995) (lf 1400995)) (node (lf 11953940559313576148996) (lf 9371909846634584522782) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852564549) (lf 140754334285892) (lf 7852564549) (lf 7852564549)) (node (lf 9482770506746634698944) (lf 1153049061915164752) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 130304812884133) (lf 963882483530252364) (lf 130304812884133) (lf 130304812884133)) (node (lf 112713566560397) (lf 7527136373262611120182) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104396091597) (lf 1153011673687425032) (lf 139104396091597) (lf 139104396091597)) (lf 3293511)))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (node (lf 1071961176664227982) (lf 1080987063388209187) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1712209) (lf 9298077853035035983936) (lf 1712209) (lf 1712209)) (node (lf 16175194347) (lf 1044909887320539144) (lf 16175194347) (lf 16175194347))) (node (node (lf 112711552835717) (lf 12080930868) (lf 112711552835717) (lf 112711552835717)) (node (lf 135801968320663) (lf 117659824472116) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101272279) (lf 140747891376140) (lf 15101272279) (lf 15101272279)) (node (lf 16443547829) (lf 8560117995003019984918) (lf 16443547829) (lf 16443547829))) (node (node (lf 5972860937) (lf 878301993499017246) (lf 5972860937) (lf 5972860937)) (node (lf 16980091061) (lf 9298023790048298139676) (lf 16980091061) (lf 16980091061)) (node (lf 1585320401457348688) (lf 137999849930790) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14020088513050675347516) (lf 9076770962947600744504) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 127005338427527) (lf 1135006073083625524) (lf 127005338427527) (lf 127005338427527)) (node (lf 57729796874311) (lf 9298059827641410191404) (lf 57729796874311) (lf 57729796874311)) (node (lf 6912794663) (lf 1130538760359821392) (lf 6912794663) (lf 6912794663)) (lf 3391773))) (node (node (node (lf 4630618117) (lf 3178861) (lf 4630618117) (lf 4630618117)) (node (lf 12282405043) (lf 95667980976156) (lf 12282405043) (lf 12282405043)) (node (lf 132506252353737) (lf 9298239994716249522262) (lf 132506252353737) (lf 132506252353737)) (node (lf 1974385) (lf 1153055654153191432) (lf 1974385) (lf 1974385))) (node (node (lf 10671480967) (lf 14362632278) (lf 10671480967) (lf 10671480967)) (node (lf 532537) (lf 123158187999296) (lf 532537) (lf 532537)) (node (lf 1827027) (lf 1130517865612050452) (lf 1827027) (lf 1827027)) (node (lf 16577880247) (lf 1153052356557783062) (lf 16577880247) (lf 16577880247))) (node (node (lf 14832345229) (lf 1144003926154002462) (lf 14832345229) (lf 14832345229)) (node (lf 12953575599) (lf 9371720695450234617886) (lf 12953575599) (lf 12953575599)) (node (lf 876647) (lf 1130511270958104632) (lf 876647) (lf 876647)) (node (lf 14093884496544365527102) (lf 1153035866970128452) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 303113) (lf 1144014371850010678) (lf 303113) (lf 303113)) (node (lf 128107132035269) (lf 9371765740242601426990) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976939) (lf 1130534363923857512) (lf 7449976939) (lf 7449976939)) (lf 3277107))) (node (node (node (lf 4764852231) (lf 3252619) (lf 4764852231) (lf 4764852231)) (node (lf 101716973740197) (lf 109961766567966) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098999269854691524) (lf 85221278531592) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 132507057856721) (lf 1153051256375050252) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 99516339626131) (lf 711654507528044572) (lf 99516339626131) (lf 99516339626131)) (node (lf 1548467) (lf 131955757547606) (lf 1548467) (lf 1548467)) (node (lf 8389369885) (lf 1130517865746268182) (lf 8389369885) (lf 8389369885)) (node (lf 17249001689) (lf 7969930278730879074340) (lf 17249001689) (lf 17249001689))) (node (node (lf 12886196380) (lf 963864889196724268) (lf 12886196380) (lf 12886196380)) (node (lf 1153027620231151800) (lf 7379562407478526738462) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925315) (lf 1130517868833275972) (lf 1925315) (lf 1925315)) (node (lf 141304358904001) (lf 140751984590918) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 11745452171) (lf 1144021520621748288) (lf 11745452171) (lf 11745452171)) (node (lf 1679563) (lf 7527136372163099492404) (lf 1679563) (lf 1679563)) (node (lf 68726792429613) (lf 5534689829625983565832) (lf 68726792429613) (lf 68726792429613)) (lf 3506497))) (node (node (node (lf 13422895238) (lf 3539327) (lf 13422895238) (lf 13422895238)) (node (lf 65424767508519) (lf 138550008840236) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804653068439) (lf 140747891343368) (lf 135804653068439) (lf 135804653068439)) (node (lf 16309182643) (lf 1153022669609173012) (lf 16309182643) (lf 16309182643))) (node (node (lf 118209782145171) (lf 963856087936163868) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362575925) (lf 7527046286976412385308) (lf 4362575925) (lf 4362575925)) (node (lf 6376054815) (lf 1130511269615927332) (lf 6376054815) (lf 6376054815)) (node (lf 1153056760913526968) (lf 1153040263003439142) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 88255274414894044026257412) (lf 1008901984982138926) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15369576645) (lf 6715398563727063498796) (lf 15369576645) (lf 15369576645)) (node (lf 15638241445) (lf 138003205521478) (lf 15638241445) (lf 15638241445)) (node (lf 3293443) (lf 9076843038133824847960) (lf 3293443) (lf 3293443))) (node (node (lf 1062944631225090188) (lf 1080976068271767619) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854109071898132676) (lf 7896107283534492270646) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127590573) (lf 1153012773199069192) (lf 139104127590573) (lf 139104127590573)) (lf 3391821))))) (node (node (node (node (node (lf 90117) (lf 3211601) (lf 90117) (lf 90117)) (node (lf 7449468967) (lf 1144026463994478659) (lf 7449468967) (lf 7449468967)) (node (lf 16040730827) (lf 9371864823832450269238) (lf 16040730827) (lf 16040730827)) (node (lf 8855504637150434525356) (lf 8560117987306438590472) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9597722763) (lf 13087506460) (lf 9597722763) (lf 9597722763)) (node (lf 93696104730989123407855654) (lf 109962840309806) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108007568621101206) (lf 738675560435449868) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 1675407238955417700) (lf 1153040261795479572) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 963857191810515078) (lf 1135014318951071772) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4094074909) (lf 7527055294175667142684) (lf 4094074909) (lf 4094074909)) (node (lf 15101321375) (lf 1130533259848810532) (lf 15101321375) (lf 15101321375)) (node (lf 2056315) (lf 8707746009480191049784) (lf 2056315) (lf 2056315))) (node (node (lf 1026919682631049378) (lf 1144021519413788718) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8412634141899923931268) (lf 9297969755648862617644) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547813) (lf 138004682096710) (lf 16443547813) (lf 16443547813)) (node (lf 3514795) (lf 1153056759033544792) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204363) (lf 3514795) (lf 1204363) (lf 1204363)) (node (lf 532527) (lf 1135039055815114787) (lf 532527) (lf 532527)) (node (lf 1513262256791060552) (lf 7896125307828606435400) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 17114734831) (lf 8707800026287440527368) (lf 17114734831) (lf 17114734831))) (node (node (lf 918828892453707914) (lf 13087719478) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 9076653869361651826838) (lf 105565330604086) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272265) (lf 972862741193359374) (lf 15101272265) (lf 15101272265)) (node (lf 16443547829) (lf 1044917583901933590) (lf 16443547829) (lf 16443547829))) (node (node (lf 1261056277933637640) (lf 918823944785068062) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 4362592311) (lf 8855355975473992138780) (lf 4362592311) (lf 4362592311)) (node (lf 17248821471) (lf 1044926383417786406) (lf 17248821471) (lf 17248821471)) (node (lf 9445872513900345131228) (lf 1153051259327840312) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 319525) (lf 1144021519816441908) (lf 319525) (lf 319525)) (node (lf 48933703852101) (lf 8855401020266358947884) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911015) (lf 1062968269717995608) (lf 16040911015) (lf 16040911015)) (lf 3359007))) (node (node (node (lf 11074084997) (lf 3162479) (lf 11074084997) (lf 11074084997)) (node (lf 8929043885775664726162) (lf 112160655638556) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728659) (lf 698139315229851656) (lf 1728659) (lf 1728659)) (node (lf 7584211025) (lf 7674584201973245181964) (lf 7584211025) (lf 7584211025))) (node (node (lf 10134659219) (lf 15033983072) (lf 10134659219) (lf 10134659219)) (node (lf 105565532897460) (lf 117661166649416) (lf 105565532897460) (lf 105565532897460)) (node (lf 2056403) (lf 1130533258775068692) (lf 2056403) (lf 2056403)) (node (lf 16577781943) (lf 8560036937906308562980) (lf 16577781943) (lf 16577781943))) (node (node (lf 10551960982613777399830) (lf 810742501865848876) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114325175) (lf 9371729702649489375262) (lf 17114325175) (lf 17114325175)) (node (lf 548899) (lf 1044936279022436408) (lf 548899) (lf 548899)) (node (lf 9445881521099733975230) (lf 1153049061109858372) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 466953) (lf 918841539252813888) (lf 466953) (lf 466953)) (node (lf 128107668971721) (lf 9298059828740921819182) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040943787) (lf 1071986461069115419) (lf 16040943787) (lf 16040943787)) (lf 3424567))) (node (node (node (lf 11208302727) (lf 3375485) (lf 11208302727) (lf 11208302727)) (node (lf 134702591025317) (lf 138549069316126) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098999269854576788) (lf 1130522262853320712) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 1085498367919587536) (lf 1153035863346249742) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12147990677) (lf 878297595318222876) (lf 12147990677) (lf 12147990677)) (node (lf 1564843) (lf 139653010145376) (lf 1564843) (lf 1564843)) (node (lf 1810637) (lf 1130533258909286422) (lf 1810637) (lf 1810637)) (node (lf 17248985321) (lf 1153040262869221412) (lf 17248985321) (lf 17248985321))) (node (node (lf 1335331) (lf 1135001675037114412) (lf 1335331) (lf 1335331)) (node (lf 1614019) (lf 7896107270340352737310) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 1062957274601717828) (lf 1876069) (lf 1876069)) (node (lf 141304224686305) (lf 140753863868486) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 3020201997) (lf 1080973869248479299) (lf 3020201997) (lf 3020201997)) (node (lf 59928820162629) (lf 9371846808334429126708) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057873069) (lf 6789077433839769534472) (lf 132507057873069) (lf 132507057873069)) (lf 3227973)))) (node (node (node (node (lf 548875) (lf 3490135) (lf 548875) (lf 548875)) (node (lf 131403384971431) (lf 1080981565829988419) (lf 131403384971431) (lf 131403384971431)) (node (lf 16040845455) (lf 7527172407557188288576) (lf 16040845455) (lf 16040845455)) (node (lf 1957999) (lf 7674728314962298044424) (lf 1957999) (lf 1957999))) (node (node (lf 42334217805837) (lf 11544059948) (lf 42334217805837) (lf 42334217805837)) (node (lf 101717107957927) (lf 131953073193006) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288983) (lf 936833944040112140) (lf 6510288983) (lf 6510288983)) (node (lf 16443662517) (lf 1153011674626949142) (lf 16443662517) (lf 16443662517))) (node (node (lf 1543675913) (lf 774708756708950046) (lf 1543675913) (lf 1543675913)) (node (lf 8389107741) (lf 7084360458003596869660) (lf 8389107741) (lf 8389107741)) (node (lf 2089183) (lf 140748495478820) (lf 2089183) (lf 2089183)) (node (lf 2089211) (lf 1098979471933358136) (lf 2089211) (lf 2089211))) (node (node (lf 3691372583) (lf 900818886352986164) (lf 3691372583) (lf 3691372583)) (node (lf 12027736550504384708614) (lf 9371765739143089799212) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449944167) (lf 1130522267685158992) (lf 7449944167) (lf 7449944167)) (node (lf 3162383) (lf 1153056760375722092) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597587) (lf 3228003) (lf 1597587) (lf 1597587)) (node (lf 925741) (lf 1144046255204073539) (lf 925741) (lf 925741)) (node (lf 15101206733) (lf 9298239987019668127816) (lf 15101206733) (lf 15101206733)) (node (lf 140203773485231) (lf 8707836055084459556872) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9961448981879698046982) (lf 13422362659) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 3825655861) (lf 123157516910646) (lf 3825655861) (lf 3825655861)) (node (lf 778315) (lf 1130533258372415502) (lf 778315) (lf 778315)) (node (lf 69826975162455) (lf 1153035863883120662) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1302683) (lf 963877533244899358) (lf 1302683) (lf 1302683)) (node (lf 4228309039) (lf 6420241643651337650206) (lf 4228309039) (lf 4228309039)) (node (lf 141302345441489) (lf 1130534359494672422) (lf 141302345441489) (lf 141302345441489)) (node (lf 9335178535360133824700) (lf 972885277557702724) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 466983) (lf 900827140072210486) (lf 466983) (lf 466983)) (node (lf 48933166948361) (lf 7527082325669036064814) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282160193960349040712) (lf 1108004265991782488) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3522847))) (node (node (node (lf 13221601413) (lf 3178869) (lf 13221601413) (lf 13221601413)) (node (lf 64325255864357) (lf 138548935098396) (lf 64325255864357) (lf 64325255864357)) (node (lf 16443400389) (lf 1130493675550572552) (lf 16443400389) (lf 16443400389)) (node (lf 132507192107241) (lf 7969876222341210996748) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7748434236364146507923) (lf 16912769148) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1007677) (lf 139651399532616) (lf 1007677) (lf 1007677)) (node (lf 9224371956932425629850) (lf 738675561106538518) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204310192311) (lf 8707691955289546227748) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14966579351) (lf 819749694678155308) (lf 14966579351) (lf 14966579351)) (node (lf 1581121) (lf 7084369466302363254814) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 1071957876786708536) (lf 1990885) (lf 1990885)) (node (lf 141304359002353) (lf 1044949469739221062) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1400875) (lf 1008911880586788928) (lf 1400875) (lf 1400875)) (node (lf 1044953874766045380) (lf 9298122879135705120814) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 62129722712141) (lf 1108016360619688046) (lf 62129722712141) (lf 62129722712141)) (lf 3440955))) (node (node (node (lf 747680011046158471) (lf 3506557) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 6936804533563976614036) (lf 100067101294636) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426915254295) (lf 1130533257969762312) (lf 65426915254295) (lf 65426915254295)) (node (lf 1990771) (lf 6124994653782087483412) (lf 1990771) (lf 1990771))) (node (node (lf 2080563219) (lf 864776894858919964) (lf 2080563219) (lf 2080563219)) (node (lf 1466523) (lf 6420178592157042720796) (lf 1466523) (lf 1466523)) (node (lf 14832738461) (lf 140747891458070) (lf 14832738461) (lf 14832738461)) (node (lf 16443580601) (lf 7674674288259443916838) (lf 16443580601) (lf 16443580601))) (node (node (lf 417827) (lf 1144021519279570988) (lf 417827) (lf 417827)) (node (lf 11953940561512800755778) (lf 8855355976573503766558) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7852630117) (lf 1107993270875504708) (lf 7852630117) (lf 7852630117)) (node (lf 17248952513) (lf 1153040265822011472) (lf 17248952513) (lf 17248952513))) (node (node (lf 90673421238057828838834188) (lf 1144024269602144328) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827939109294114947140) (lf 9371864822732938641460) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104396091621) (lf 6125057697579801018376) (lf 139104396091621) (lf 139104396091621)) (lf 3211591)))) (node (node (node (node (lf 1138821) (lf 3473755) (lf 1138821) (lf 1138821)) (node (lf 1071961176664260774) (lf 1135024766928781398) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1071978771065159822) (lf 9371846814931498893376) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 110621361578709332567834670) (lf 1153029265873731592) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 112711552835723) (lf 11677491246) (lf 112711552835723) (lf 112711552835723)) (node (lf 135802102669479) (lf 105565196386356) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564384969) (lf 1044920335097200652) (lf 14564384969) (lf 14564384969)) (node (lf 2072821) (lf 828744799506333718) (lf 2072821) (lf 2072821))) (node (node (lf 5972877321) (lf 878297595452440606) (lf 5972877321) (lf 5972877321)) (node (lf 16980123837) (lf 9297978754052024352796) (lf 16980123837) (lf 16980123837)) (node (lf 12986944728738600517712) (lf 882796796832153638) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 68727329366109) (lf 8560226100085774745656) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 88859811120685952352403462) (lf 1008905283517022260) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259987013) (lf 9371810775139363586092) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927751) (lf 1130533262801600592) (lf 7449927751) (lf 7449927751)) (lf 3408153))) (node (node (node (lf 4630585349) (lf 3211625) (lf 4630585349) (lf 4630585349)) (node (lf 3691421747) (lf 1144052856904466556) (lf 3691421747) (lf 3691421747)) (node (lf 16175079633) (lf 9371909871923351961676) (lf 16175079633) (lf 16175079633)) (node (lf 16040911023) (lf 9076861008551869251592) (lf 16040911023) (lf 16040911023))) (node (node (lf 10671480971) (lf 13690830883) (lf 10671480971) (lf 10671480971)) (node (lf 466999) (lf 109964048269376) (lf 466999) (lf 466999)) (node (lf 1810635) (lf 747682760227078164) (lf 1810635) (lf 1810635)) (node (lf 13798700558169410289718) (lf 1153049058022850582) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10478164998020038606868) (lf 1134996726899245086) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8523341871) (lf 7895981169550786134046) (lf 8523341871) (lf 8523341871)) (node (lf 9445746397716005191888) (lf 140748629696550) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 14093884496544902529118) (lf 8560226106682844512324) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 7046897703) (lf 1135007172595253302) (lf 7046897703) (lf 7046897703)) (node (lf 57729796874249) (lf 7896026214343152943150) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241481) (lf 1062977065811017832) (lf 15638241481) (lf 15638241481)) (lf 3309863))) (node (node (node (lf 1105927) (lf 3309941) (lf 1105927) (lf 1105927)) (node (lf 93091568025198314593337380) (lf 98966650126366) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16443449493) (lf 1130504670667014152) (lf 16443449493) (lf 16443449493)) (node (lf 132507192074449) (lf 8707836057283482812428) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3557007381) (lf 17046683715) (lf 3557007381) (lf 3557007381)) (node (lf 417835) (lf 138552156323916) (lf 417835) (lf 417835)) (node (lf 6510321693) (lf 882790749182656534) (lf 6510321693) (lf 6510321693)) (node (lf 16577896665) (lf 1153029267752779812) (lf 16577896665) (lf 16577896665))) (node (node (lf 15100797085) (lf 918828887084204067) (lf 15100797085) (lf 15100797085)) (node (lf 12953559225) (lf 8855256897381701435422) (lf 12953559225) (lf 12953559225)) (node (lf 1990887) (lf 107762541969476) (lf 1990887) (lf 1990887)) (node (lf 17249067233) (lf 1044953867785797702) (lf 17249067233) (lf 17249067233))) (node (node (lf 11745468587) (lf 1135012667535679552) (lf 11745468587) (lf 11745468587)) (node (lf 1044953874766045320) (lf 7527091336166825705524) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 68727060930605) (lf 140754334695542) (lf 68727060930605) (lf 68727060930605)) (lf 3375425))) (node (node (node (lf 109960357789828) (lf 3408255) (lf 109960357789828) (lf 109960357789828)) (node (lf 9002857884217955877012) (lf 117659287601196) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038389123694614) (lf 1130537656016338952) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16443662515) (lf 6789140490831622602772) (lf 16443662515) (lf 16443662515))) (node (node (lf 47832447049751) (lf 918823944650850332) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056347) (lf 9297870667660967264284) (lf 2056347) (lf 2056347)) (node (lf 8523620447) (lf 828752501791981604) (lf 8523620447) (lf 8523620447)) (node (lf 17248755897) (lf 1153029267886997542) (lf 17248755897) (lf 17248755897))) (node (node (lf 1466531) (lf 864786790463569966) (lf 1466531) (lf 1466531)) (node (lf 11953940561512599404548) (lf 9298239963929923944478) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6778560549) (lf 114359611818054) (lf 6778560549) (lf 6778560549)) (node (lf 3162371) (lf 9076861048134287851600) (lf 3162371) (lf 3162371))) (node (node (lf 130303739076749) (lf 1008918477656555596) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323589) (lf 8855301946572114755638) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104396091565) (lf 6789149491433807593480) (lf 139104396091565) (lf 139104396091565)) (lf 3342663)))) (node (node (node (node (lf 1138823) (lf 3375457) (lf 1138823) (lf 1138823)) (node (lf 8781505959233624260750) (lf 1080987066810892384) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750395977) (lf 9371864829330008408128) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192090799) (lf 1062924286098456584) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 112711552966797) (lf 12080144436) (lf 112711552966797) (lf 112711552966797)) (node (lf 7010591510958326464662) (lf 123157382692916) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564384969) (lf 140754333827084) (lf 14564384969) (lf 14564384969)) (node (lf 2007221) (lf 9076626829067826954262) (lf 2007221) (lf 2007221))) (node (node (lf 5973155861) (lf 864777994370547742) (lf 5973155861) (lf 5973155861)) (node (lf 12684992669) (lf 7527172387765978988572) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401457315920) (lf 936839992360697894) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 14020088513050675216444) (lf 1153040264211398712) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1035927981531652258) (lf 1135006070465912884) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535120453641) (lf 7896125292435443646508) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040927463) (lf 140751448268880) (lf 16040927463) (lf 16040927463)) (lf 3440925))) (node (node (node (lf 4630683653) (lf 3195245) (lf 4630683653) (lf 4630683653)) (node (lf 12148170899) (lf 98966515908636) (lf 12148170899) (lf 12148170899)) (node (lf 1080987069898653896) (lf 9298240000213807661152) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856946281) (lf 6789068428839538032652) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745222791) (lf 14362001475) (lf 11745222791) (lf 11745222791)) (node (lf 106115288719541) (lf 131954281152576) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827019) (lf 1130522263658627092) (lf 1827019) (lf 1827019)) (node (lf 17114783975) (lf 1153055655092715542) (lf 17114783975) (lf 17114783975))) (node (node (lf 14832607389) (lf 1144021518340046878) (lf 14832607389) (lf 14832607389)) (node (lf 12953575583) (lf 6715398556030482104350) (lf 12953575583) (lf 12953575583)) (node (lf 843843) (lf 138001057890360) (lf 843843) (lf 843843)) (node (lf 115457101795695841518534718) (lf 8560262135479863541828) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 860197) (lf 1144014369366499382) (lf 860197) (lf 860197)) (node (lf 114912455598217) (lf 7527136368864564609070) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040960235) (lf 1130537662458789992) (lf 16040960235) (lf 16040960235)) (lf 3391797))) (node (node (node (lf 4764917767) (lf 3277175) (lf 4764917767) (lf 4764917767)) (node (lf 99517816152213) (lf 112160789856286) (lf 99517816152213) (lf 99517816152213)) (node (lf 990910679371776148) (lf 137997836664840) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 141303419347153) (lf 6789077437138304417806) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10537312403) (lf 878288799225069596) (lf 10537312403) (lf 10537312403)) (node (lf 1548459) (lf 138552827412566) (lf 1548459) (lf 1548459)) (node (lf 1843421) (lf 1130522263792844822) (lf 1843421) (lf 1843421)) (node (lf 17249001657) (lf 8560226089090658467876) (lf 17249001657) (lf 17249001657))) (node (node (lf 15033680028) (lf 963877534184423468) (lf 15033680028) (lf 15033680028)) (node (lf 565315) (lf 7527136360068471586846) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 972885282054144068) (lf 1925283) (lf 1925283)) (node (lf 141304358772929) (lf 1108013059601662022) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 15772016811) (lf 918844280247222339) (lf 15772016811) (lf 15772016811)) (node (lf 15772262603) (lf 8855301945472603127860) (lf 15772262603) (lf 15772262603)) (node (lf 68726792233005) (lf 6124985639985762959368) (lf 68726792233005) (lf 68726792233005)) (lf 3522881))) (node (node (node (lf 13422895236) (lf 100066497421366) (lf 13422895236) (lf 13422895236)) (node (lf 65424767508503) (lf 139649520484396) (lf 65424767508503) (lf 65424767508503)) (node (lf 1108007568621101266) (lf 140754333794312) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 9224480056519836713138) (lf 7674728321559367811092) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 100615985488007) (lf 1080949679992627228) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362575917) (lf 9371720694350722990108) (lf 4362575917) (lf 4362575917)) (node (lf 8523603999) (lf 972867689868099620) (lf 8523603999) (lf 8523603999)) (node (lf 1153056760913395896) (lf 1153049059096592422) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 99517413499013) (lf 1135002774548742190) (lf 99517413499013) (lf 99517413499013)) (node (lf 13490495621) (lf 7895990184446622285868) (lf 13490495621) (lf 13490495621)) (node (lf 16443613413) (lf 127553751547974) (lf 16443613413) (lf 16443613413)) (node (lf 3318163) (lf 1153049062452035672) (lf 3318163) (lf 3318163))) (node (node (lf 1062952877763674252) (lf 1080976073842098252) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8117504253868195217548) (lf 8855337975369133785142) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130307497500845) (lf 7231952413996934955016) (lf 130307497500845) (lf 130307497500845)) (lf 3457357))))) (node (node (node (node (node (lf 286725) (lf 3244369) (lf 286725) (lf 286725)) (node (lf 7449468943) (lf 1144026468625399884) (lf 7449468943) (lf 7449468943)) (node (lf 16040845521) (lf 9371954895824997842998) (lf 16040845521) (lf 16040845521)) (node (lf 9298240007368015970476) (lf 8707691939896383438856) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 11476787339) (lf 10940039198) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730989123407855638) (lf 112161863598126) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553951382) (lf 747682759690207244) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1675403390463279156) (lf 9076861015148939018260) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 963870386419851410) (lf 1144003926019784732) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8389107765) (lf 8855220867485170778140) (lf 8389107765) (lf 8389107765)) (node (lf 1827031) (lf 1071946881670430756) (lf 1827031) (lf 1827031)) (node (lf 1024123) (lf 9002893914660080746552) (lf 1024123) (lf 1024123))) (node (node (lf 1026915284114751620) (lf 864790095440904244) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12027664485213765386246) (lf 9371756731943835041836) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15369543845) (lf 17181139014) (lf 15369543845) (lf 15369543845)) (node (lf 3547567) (lf 9076861061328427384936) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335435) (lf 3539297) (lf 1335435) (lf 1335435)) (node (lf 925743) (lf 1135039055815114819) (lf 925743) (lf 925743)) (node (lf 1513271052884082760) (lf 8855355999663247949896) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 140203907735727) (lf 8781587002582412951560) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7527046286980775231620) (lf 12886237248) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9076653868811560468630) (lf 109963377180726) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778333) (lf 1044920335231418382) (lf 778333) (lf 778333)) (node (lf 2023543) (lf 140747555258390) (lf 2023543) (lf 2023543))) (node (node (lf 237595) (lf 918841536971112478) (lf 237595) (lf 237595)) (node (lf 4362592303) (lf 9298077833243826683932) (lf 4362592303) (lf 4362592303)) (node (lf 15101305049) (lf 1130531060959739942) (lf 15101305049) (lf 15101305049)) (node (lf 9445872513900345131196) (lf 1153052358839484472) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 3825524773) (lf 864791194952532022) (lf 3825524773) (lf 3825524773)) (node (lf 57729796874309) (lf 9298122878036193493036) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781927) (lf 1130533263338471512) (lf 16577781927) (lf 16577781927)) (lf 3408159))) (node (node (node (lf 13221568645) (lf 3285391) (lf 13221568645) (lf 13221568645)) (node (lf 1482805) (lf 117658213859356) (lf 1482805) (lf 1482805)) (node (lf 16309215443) (lf 698140414741495816) (lf 16309215443) (lf 16309215443)) (node (lf 7584194665) (lf 1153011673955860492) (lf 7584194665) (lf 7584194665))) (node (node (lf 12013707411) (lf 16107462768) (lf 12013707411) (lf 12013707411)) (node (lf 516157) (lf 123158724870216) (lf 516157) (lf 516157)) (node (lf 1728667) (lf 1071941933398343700) (lf 1728667) (lf 1728667)) (node (lf 16577650871) (lf 1153012775078117412) (lf 16577650871) (lf 16577650871))) (node (node (lf 10551960982613777399822) (lf 810742495423397932) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819226783) (lf 7084360459103108497438) (lf 12819226783) (lf 12819226783)) (node (lf 106994141370981130044981282) (lf 1130531062167699512) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445881521099197104318) (lf 9076861041537218084932) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 860217) (lf 963875884313002048) (lf 860217) (lf 860217)) (node (lf 119311039013001) (lf 9371846805035894243374) (lf 119311039013001) (lf 119311039013001)) (node (lf 9224444023324234301610) (lf 1130537662727225452) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3506487))) (node (node (node (lf 10134610055) (lf 3391869) (lf 10134610055) (lf 10134610055)) (node (lf 134702591025301) (lf 139648580960286) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761367) (lf 1044920334828765192) (lf 1761367) (lf 1761367)) (node (lf 1153054011731837136) (lf 1153040261392826382) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 12147925125) (lf 878300893853155356) (lf 12147925125) (lf 12147925125)) (node (lf 1564827) (lf 138554572243056) (lf 1564827) (lf 1564827)) (node (lf 2072797) (lf 1071941933532561430) (lf 2072797) (lf 2072797)) (node (lf 17248985305) (lf 1153049058962374692) (lf 17248985305) (lf 17248985305))) (node (node (lf 303139) (lf 1135001672419401772) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 8855337962174994251806) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 1130533261996294212) (lf 7315726437) (lf 7315726437)) (node (lf 141304224686273) (lf 8560262142076933308496) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 7315234853) (lf 1080973874818842696) (lf 7315234853) (lf 7315234853)) (node (lf 44535388872717) (lf 7896125296833490157620) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127639757) (lf 7674521149379438624776) (lf 139104127639757) (lf 139104127639757)) (lf 3260741)))) (node (node (node (node (lf 548883) (lf 3539287) (lf 548883) (lf 548883)) (node (lf 131403384971407) (lf 1080981571400237142) (lf 131403384971407) (lf 131403384971407)) (node (lf 130856783577290) (lf 7896107289032050409536) (lf 130856783577290) (lf 130856783577290)) (node (lf 69826572574767) (lf 7969876220142187741192) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9887652997285959254020) (lf 11543273516) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 101717107957911) (lf 138550143057966) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973401673) (lf 1130517865075179532) (lf 5973401673) (lf 5973401673)) (node (lf 16980549875) (lf 6789149499130388987926) (lf 16980549875) (lf 16980549875))) (node (node (lf 3825393685) (lf 878296495940796446) (lf 3825393685) (lf 3825393685)) (node (lf 12953559221) (lf 7527082315773431414812) (lf 12953559221) (lf 12953559221)) (node (lf 1826975) (lf 140754334023716) (lf 1826975) (lf 1826975)) (node (lf 2056435) (lf 1107986671322316856) (lf 2056435) (lf 2056435))) (node (node (lf 6912663591) (lf 900827139937992756) (lf 6912663591) (lf 6912663591)) (node (lf 1646665) (lf 7379562415175108132908) (lf 1646665) (lf 1646665)) (node (lf 7986815079) (lf 1044949473161969744) (lf 7986815079) (lf 7986815079)) (lf 3211535))) (node (node (node (lf 7158066364012550996100) (lf 3260771) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7583834157) (lf 1144046259834699888) (lf 7583834157) (lf 7583834157)) (node (lf 16174948557) (lf 9372026963314640552008) (lf 16174948557) (lf 16174948557)) (node (lf 16040943791) (lf 9076770936559321677832) (lf 16040943791) (lf 16040943791))) (node (node (lf 1215997189164187654) (lf 13423108168) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 3825655861) (lf 131953610063926) (lf 3825655861) (lf 3825655861)) (node (lf 104576584825608356753915930) (lf 1130537656418992142) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 69826975162423) (lf 8560262110191096102934) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1269907) (lf 1008895937332641822) (lf 1269907) (lf 1269907)) (node (lf 4228309023) (lf 6641602572536254922782) (lf 4228309023) (lf 4228309023)) (node (lf 15101272273) (lf 1130537658029604902) (lf 15101272273) (lf 15101272273)) (node (lf 2089087) (lf 1044942872669372484) (lf 2089087) (lf 2089087))) (node (node (lf 319497) (lf 918834384642424867) (lf 319497) (lf 319497)) (node (lf 57729259970569) (lf 7896017207143898185774) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175145191) (lf 1130538760896692312) (lf 16175145191) (lf 16175145191)) (lf 3178789))) (node (node (node (lf 11074183301) (lf 3195253) (lf 11074183301) (lf 11074183301)) (node (lf 64325255864341) (lf 139648446742556) (lf 64325255864341) (lf 64325255864341)) (node (lf 14161584277) (lf 747682759421771784) (lf 14161584277) (lf 14161584277)) (node (lf 141303419363565) (lf 1153029266142167052) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1220629) (lf 16912449603) (lf 1220629) (lf 1220629)) (node (lf 516147) (lf 117661435084876) (lf 516147) (lf 516147)) (node (lf 1810525) (lf 747682760361295894) (lf 1810525) (lf 1810525)) (node (lf 9372058511608756486326) (lf 9076626836764408348708) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 12819095695) (lf 864785690951942188) (lf 12819095695) (lf 12819095695)) (node (lf 1441187619047702584) (lf 7379517371482252951582) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876163) (lf 1130538758749208632) (lf 1876163) (lf 1876163)) (node (lf 141304359002337) (lf 1062963868517138502) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 3154485291) (lf 1080969471201927232) (lf 3154485291) (lf 3154485291)) (node (lf 972891882211803272) (lf 9298239972726016966702) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 68726792478797) (lf 140754334629998) (lf 68726792478797) (lf 68726792478797)) (lf 3506491))) (node (node (node (lf 1122313) (lf 3539325) (lf 1122313) (lf 1122313)) (node (lf 9002857885867424759972) (lf 105564659515436) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426780905495) (lf 1071941932593037320) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986913395) (lf 6789077440436839301140) (lf 7986913395) (lf 7986913395))) (node (node (lf 3691241495) (lf 878307490923020316) (lf 3691241495) (lf 3691241495)) (node (lf 2056371) (lf 6715326497336932417564) (lf 2056371) (lf 2056371)) (node (lf 16980353181) (lf 140754333909014) (lf 16980353181) (lf 16980353181)) (node (lf 16443449529) (lf 7969822193439333613606) (lf 16443449529) (lf 16443449529))) (node (node (lf 1351843) (lf 810743601377476654) (lf 1351843) (lf 1351843)) (node (lf 11953832472922519257092) (lf 9298077834343338311710) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7315693637) (lf 1130538759554515012) (lf 7315693637) (lf 7315693637)) (node (lf 17248821441) (lf 8707908152260916215888) (lf 17248821441) (lf 17248821441))) (node (node (lf 95119232770189) (lf 963882476215304227) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344237589254090412032012) (lf 9298239976024551850036) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057823949) (lf 6789140484234552836104) (lf 132507057823949) (lf 132507057823949)) (lf 3227975)))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 1204357) (lf 1204357)) (node (lf 1071952929991475342) (lf 1144031961552699459) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130856783577230) (lf 7896125303430559924288) (lf 130856783577230) (lf 130856783577230)) (node (lf 13503521126143666995246) (lf 936823494653034504) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 95118293049477) (lf 13087653934) (lf 95118293049477) (lf 95118293049477)) (node (lf 100617327796375) (lf 109963242962996) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777879) (lf 1130531059214909452) (lf 1777879) (lf 1777879)) (node (lf 16980549813) (lf 7674674279463350894614) (lf 16980549813) (lf 16980549813))) (node (node (lf 5973155863) (lf 810737553727979550) (lf 5973155863) (lf 5973155863)) (node (lf 12685058221) (lf 7527136358968959959068) (lf 12685058221) (lf 12685058221)) (node (lf 12986944728738600517712) (lf 1130511269750145062) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 68727329366077) (lf 8707800052675719594040) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 100617059360903) (lf 1080962874132160564) (lf 100617059360903) (lf 100617059360903)) (node (lf 40136939708425) (lf 7527172396562072010796) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798663) (lf 1130534362313244752) (lf 7986798663) (lf 7986798663)) (lf 3424537))) (node (node (node (lf 1409392645) (lf 3228009) (lf 1409392645) (lf 1409392645)) (node (lf 7717969971) (lf 86871887822876) (lf 7717969971) (lf 7717969971)) (node (lf 123709085556937) (lf 9298239989218691383372) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114718383) (lf 1153051256106614792) (lf 17114718383) (lf 17114718383))) (node (node (lf 11745222795) (lf 13690830915) (lf 11745222795) (lf 11745222795)) (node (lf 4362543157) (lf 112163071557696) (lf 4362543157) (lf 4362543157)) (node (lf 2056413) (lf 1130494775867523092) (lf 2056413) (lf 2056413)) (node (lf 17114783987) (lf 9076861016248450646038) (lf 17114783987) (lf 17114783987))) (node (node (lf 10478164998020038606860) (lf 1134993975838007326) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8523341855) (lf 8855211861385427648542) (lf 8523341855) (lf 8523341855)) (node (lf 843877) (lf 140754334040102) (lf 843877) (lf 843877)) (node (lf 14093884496544902529086) (lf 8707800059272789360708) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 7046750217) (lf 1135007169977540662) (lf 7046750217) (lf 7046750217)) (node (lf 57730333745161) (lf 8855256906177794457646) (lf 57730333745161) (lf 57730333745161)) (node (lf 16175145161) (lf 1130533264412213352) (lf 16175145161) (lf 16175145161)) (lf 3326247))) (node (node (node (lf 4764803079) (lf 3162487) (lf 4764803079) (lf 4764803079)) (node (lf 93091568025198314593337364) (lf 100066161770526) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14832672917) (lf 882790748243132424) (lf 14832672917) (lf 14832672917)) (node (lf 141303419363537) (lf 1153040261258608652) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 29139004465157) (lf 17047249022) (lf 29139004465157) (lf 29139004465157)) (node (lf 94905178124558540946620442) (lf 139651667968076) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369933) (lf 1130511268676403222) (lf 8389369933) (lf 8389369933)) (node (lf 16577896633) (lf 936838887815823396) (lf 16577896633) (lf 16577896633))) (node (node (lf 15101075615) (lf 918828892922937388) (lf 15101075615) (lf 15101075615)) (node (lf 17248559293) (lf 9297978755151535980574) (lf 17248559293) (lf 17248559293)) (node (lf 1892547) (lf 138001863196740) (lf 1892547) (lf 1892547)) (node (lf 17249067201) (lf 1062968266563715142) (lf 17249067201) (lf 17249067201))) (node (node (lf 11611234443) (lf 1135014321366990912) (lf 11611234443) (lf 11611234443)) (node (lf 8560262142083443753096) (lf 9371765743541136310324) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129722466349) (lf 7674476113383164837896) (lf 62129722466349) (lf 62129722466349)) (lf 3408193))) (node (node (node (lf 109960357789828) (lf 3441023) (lf 109960357789828) (lf 109960357789828)) (node (lf 9002857885867424645268) (lf 123156845821996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415255) (lf 1107970729612066824) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577880275) (lf 7674584206371291693076) (lf 16577880275) (lf 16577880275))) (node (node (lf 100615985488019) (lf 918820090991370268) (lf 100615985488019) (lf 100615985488019)) (node (lf 9224227824150015983770) (lf 9371657643955939688476) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510338079) (lf 1130504672546062372) (lf 6510338079) (lf 6510338079)) (node (lf 15638143161) (lf 8560226090190170095654) (lf 15638143161) (lf 15638143161))) (node (node (lf 1351717) (lf 878307492130979886) (lf 1351717) (lf 1351717)) (node (lf 13758963909) (lf 9372026940224896368670) (lf 13758963909) (lf 13758963909)) (node (lf 15906709733) (lf 138002668585030) (lf 15906709733) (lf 15906709733)) (node (lf 3187075) (lf 1153051260938453072) (lf 3187075) (lf 3187075))) (node (node (lf 846771849111306380) (lf 1008918479804039244) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912724033677) (lf 9298023804341949300790) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057627309) (lf 7674593206973476683784) (lf 132507057627309) (lf 132507057627309)) (lf 3162443)))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 1204359) (lf 1204359)) (node (lf 385069) (lf 1080987068958376032) (lf 385069) (lf 385069)) (node (lf 62127843418185) (lf 8855401031261475225664) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735783) (lf 140746615734280) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 774704907278172292) (lf 13087703092) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9076653869361651925158) (lf 131953475846196) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272265) (lf 747682759824424974) (lf 15101272265) (lf 15101272265)) (node (lf 16980549861) (lf 1153022669743390742) (lf 16980549861) (lf 16980549861))) (node (node (lf 5973155849) (lf 878307491057238046) (lf 5973155849) (lf 5973155849)) (node (lf 16980091053) (lf 8855337961075482624028) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401323098192) (lf 1130517866820010022) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 14020088513050138345532) (lf 8707908139066776682552) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1035923583015338118) (lf 1135014320561684532) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333745223) (lf 8855355984270085161004) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577798375) (lf 140754334384208) (lf 16577798375) (lf 16577798375)) (lf 3473693))) (node (node (node (lf 4630814725) (lf 3244397) (lf 4630814725) (lf 4630814725)) (node (lf 16308936883) (lf 100066027552796) (lf 16308936883) (lf 16308936883)) (node (lf 1728595) (lf 138004279394331) (lf 1728595) (lf 1728595)) (node (lf 62129856946257) (lf 7674512144379207122956) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11745353871) (lf 14362894422) (lf 11745353871) (lf 11745353871)) (node (lf 12416639157) (lf 138551351017536) (lf 12416639157) (lf 12416639157)) (node (lf 2056415) (lf 1044920335634071572) (lf 2056415) (lf 2056415)) (node (lf 17114783959) (lf 1153056754604359702) (lf 17114783959) (lf 17114783959))) (node (node (lf 8117414155484147122316) (lf 783720904101576748) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17114341567) (lf 7379481342685233922078) (lf 17114341567) (lf 17114341567)) (node (lf 942187) (lf 1130517868027969592) (lf 942187) (lf 942187)) (node (lf 141304358953199) (lf 8707836088069808390212) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 3825508361) (lf 1144021519950659638) (lf 3825508361) (lf 3825508361)) (node (lf 128107668906181) (lf 8855301942174068244526) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726091) (lf 1108013062084804712) (lf 15906726091) (lf 15906726091)) (lf 3424565))) (node (node (node (lf 4765048839) (lf 3449251) (lf 4765048839) (lf 4765048839)) (node (lf 134702322573461) (lf 117658348077086) (lf 134702322573461) (lf 134702322573461)) (node (lf 1098999269854691476) (lf 936833943771676680) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 141303419314385) (lf 7674584203072756809742) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12147925139) (lf 774708756574732316) (lf 12147925139) (lf 12147925139)) (node (lf 1548443) (lf 139652339056726) (lf 1548443) (lf 1548443)) (node (lf 15101305037) (lf 1044920335768289302) (lf 15101305037) (lf 15101305037)) (node (lf 16577798361) (lf 9002947946860493013028) (lf 16577798361) (lf 16577798361))) (node (node (lf 123158188507292) (lf 1008900885470511148) (lf 123158188507292) (lf 123158188507292)) (node (lf 581699) (lf 8855301933377975222302) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 1130522266879852612) (lf 1990851) (lf 1990851)) (node (lf 17249050865) (lf 140753058463814) (lf 17249050865) (lf 17249050865))) (node (node (lf 8633859947400709554314) (lf 918844288233209928) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1925323) (lf 9298023803242437673012) (lf 1925323) (lf 1925323)) (node (lf 110016382146554406048989228) (lf 6789068426640514777096) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3547567))) (node (node (node (lf 1138699) (lf 131954482479139) (lf 1138699) (lf 1138699)) (node (lf 65424633258007) (lf 98967723868206) (lf 65424633258007) (lf 65424633258007)) (node (lf 999917878962176150) (lf 1130481581190922252) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2007157) (lf 972858889278636052) (lf 2007157) (lf 2007157))) (node (node (lf 118208171532423) (lf 1080971123422527516) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362575901) (lf 6715398554930970476572) (lf 4362575901) (lf 4362575901)) (node (lf 15101321431) (lf 1044925283906158628) (lf 15101321431) (lf 15101321431)) (node (lf 1108019664322756792) (lf 9076861025044543668262) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 125906229502117) (lf 1135002771931029550) (lf 125906229502117) (lf 125906229502117)) (node (lf 15369609413) (lf 8855220876281263800364) (lf 15369609413) (lf 15369609413)) (node (lf 15906676933) (lf 138004279394374) (lf 15906676933) (lf 15906676933)) (node (lf 3326211) (lf 9076861052532334362712) (lf 3326211) (lf 3326211))) (node (node (lf 1062952877763625100) (lf 1135019264605519939) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707854109071898132620) (lf 7896125297933001785398) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127393965) (lf 828737102924939272) (lf 139104127393965) (lf 139104127393965)) (lf 3490125))))) (node (node (node (node (node (lf 548869) (lf 3408215) (lf 548869) (lf 548869)) (node (lf 25841409253391) (lf 1008923977362178134) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040730767) (lf 9298239977124063477814) (lf 16040730767) (lf 16040730767)) (node (lf 9298226494919463764140) (lf 1153022668803866632) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7453250302387237781643) (lf 10603749406) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93696104703966975552176150) (lf 117659421818926) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1777753) (lf 828747552983023628) (lf 1777753) (lf 1777753)) (node (lf 16980549875) (lf 7674584207470803320854) (lf 16980549875) (lf 16980549875))) (node (node (lf 963870385950048390) (lf 1144000075715338268) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094009373) (lf 9297942725255005323292) (lf 4094009373) (lf 4094009373)) (node (lf 17114587351) (lf 1107975678689460260) (lf 17114587351) (lf 17114587351)) (node (lf 1040507) (lf 1153029269094957112) (lf 1040507) (lf 1040507))) (node (node (lf 1026919682161262724) (lf 864790088998453300) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12027736542807803314182) (lf 7527091331768779194412) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9003074085041038983332) (lf 17181925446) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3178765) (lf 9076870070726705397868) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597579) (lf 3162467) (lf 1597579) (lf 1597579)) (node (lf 7583834159) (lf 1135039060579942512) (lf 7583834159) (lf 7583834159)) (node (lf 1513271053890756680) (lf 9298077857433082495048) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 16175194287) (lf 1153035862943596552) (lf 16175194287) (lf 16175194287))) (node (node (lf 918828892453707908) (lf 12885450816) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1515577) (lf 112162400469046) (lf 1515577) (lf 1515577)) (node (lf 761939) (lf 1130531059349127182) (lf 761939) (lf 761939)) (node (lf 69826975260759) (lf 7969930271034297679894) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 253979) (lf 963859941058854942) (lf 253979) (lf 253979)) (node (lf 4362592287) (lf 9371864809538799108124) (lf 4362592287) (lf 4362592287)) (node (lf 15101305041) (lf 1062940781927301158) (lf 15101305041) (lf 15101305041)) (node (lf 9445872513900345000124) (lf 1153055657374416952) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 2617548809) (lf 864791188510081078) (lf 2617548809) (lf 2617548809)) (node (lf 44535120437257) (lf 9298239971626505338924) (lf 44535120437257) (lf 44535120437257)) (node (lf 1108016365787996326) (lf 1071975468972752984) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3440927))) (node (node (node (lf 10000375941) (lf 3309935) (lf 10000375941) (lf 10000375941)) (node (lf 64324987412517) (lf 123155772080156) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430134419) (lf 1130485978969063432) (lf 14430134419) (lf 14430134419)) (node (lf 7584194641) (lf 8707691942095406694412) (lf 7584194641) (lf 7584194641))) (node (node (lf 14161191059) (lf 16107044931) (lf 14161191059) (lf 14161191059)) (node (lf 499763) (lf 131954818023496) (lf 499763) (lf 499763)) (node (lf 2056395) (lf 140747891441684) (lf 2056395) (lf 2056395)) (node (lf 140204310421687) (lf 7674674287159932289060) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10671546511) (lf 878300894926897196) (lf 10671546511) (lf 10671546511)) (node (lf 17114325167) (lf 7527082316872943042590) (lf 17114325167) (lf 17114325167)) (node (lf 1892581) (lf 1062950677531951160) (lf 1892581) (lf 1892581)) (node (lf 9408965512754617893054) (lf 1153051260133146692) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 860169) (lf 963875879145463872) (lf 860169) (lf 860169)) (node (lf 128107132035209) (lf 9371864819434403758126) (lf 128107132035209) (lf 128107132035209)) (node (lf 1941613) (lf 140754334613612) (lf 1941613) (lf 1941613)) (lf 3359035))) (node (node (node (lf 11208351879) (lf 3416479) (lf 11208351879) (lf 11208351879)) (node (lf 103915996881045) (lf 95669054717996) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426915254343) (lf 1130531058946473992) (lf 65426915254343) (lf 65426915254343)) (node (lf 1153054011731804368) (lf 9076861011850404134926) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 810733704834072708) (lf 878301993364799516) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 2056383) (lf 139654083887216) (lf 2056383) (lf 2056383)) (node (lf 1810589) (lf 1130537656955863062) (lf 1810589) (lf 1810589)) (node (lf 17248985273) (lf 9076861023945032040484) (lf 17248985273) (lf 17248985273))) (node (node (lf 319523) (lf 1135014320024813612) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 9298059819944828796958) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 1130534361507938372) (lf 7852597349) (lf 7852597349)) (node (lf 141304224555201) (lf 8707836094666878156880) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 7315234829) (lf 1135017065582231619) (lf 7315234829) (lf 7315234829)) (node (lf 59928820162573) (lf 8855355988668131672116) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127639725) (lf 7969669054559328321544) (lf 139104127639725) (lf 139104127639725)) (lf 3293509)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131403384938639) (lf 1135024764781297750) (lf 131403384938639) (lf 131403384938639)) (node (lf 122059750981774) (lf 8855337980866691924032) (lf 122059750981774) (lf 122059750981774)) (node (lf 69826438324271) (lf 8560172030501967134728) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 9887797121270128132100) (lf 13087637548) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 105015777091751) (lf 139649654702126) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288969) (lf 972862741059141644) (lf 6510288969) (lf 6510288969)) (node (lf 16443662517) (lf 9076545764274534137878) (lf 16443662517) (lf 16443662517))) (node (node (lf 5972877333) (lf 783715955963707422) (lf 5972877333) (lf 5972877333)) (node (lf 12953559213) (lf 8855247889082935050268) (lf 12953559213) (lf 12953559213)) (node (lf 17114587295) (lf 828753601303609382) (lf 17114587295) (lf 17114587295)) (node (lf 2056427) (lf 140749836959800) (lf 2056427) (lf 2056427))) (node (node (lf 30239724199943) (lf 918833285130903604) (lf 30239724199943) (lf 30239724199943)) (node (lf 44535120453701) (lf 7527136367765052981292) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274567) (lf 1130531063778312272) (lf 7047274567) (lf 7047274567)) (lf 3244303))) (node (node (node (lf 1089541) (lf 3309923) (lf 1089541) (lf 1089541)) (node (lf 925761) (lf 1144052854756982908) (lf 925761) (lf 925761)) (node (lf 15101206729) (lf 9372081006510169096264) (lf 15101206729) (lf 15101206729)) (node (lf 17114718439) (lf 1153040260990173192) (lf 17114718439) (lf 17114718439))) (node (node (lf 1215997190170861574) (lf 13422362691) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 4362543159) (lf 138550679928886) (lf 4362543159) (lf 4362543159)) (node (lf 1827037) (lf 140754333843470) (lf 1827037) (lf 1827037)) (node (lf 69826975031351) (lf 1153040261929697302) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1269899) (lf 1080953531370700830) (lf 1269899) (lf 1269899)) (node (lf 8523341879) (lf 6715389548831227346974) (lf 8523341879) (lf 8523341879)) (node (lf 17248821465) (lf 1130538757541249062) (lf 17248821465) (lf 17248821465)) (node (lf 69826975227999) (lf 140750642266180) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 860199) (lf 918834384642531382) (lf 860199) (lf 860199)) (node (lf 57730333810761) (lf 7379517380278345973806) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638257865) (lf 140751985139800) (lf 15638257865) (lf 15638257865)) (lf 3227941))) (node (node (node (lf 13221666949) (lf 3228021) (lf 13221666949) (lf 13221666949)) (node (lf 64324987297813) (lf 94568603549726) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443449541) (lf 1130494775062216712) (lf 16443449541) (lf 16443449541)) (node (lf 132507192107217) (lf 7969930265536739541004) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1946329107) (lf 16913031292) (lf 1946329107) (lf 1946329107)) (node (lf 516123) (lf 123158993305676) (lf 516123) (lf 516123)) (node (lf 6510321741) (lf 1130494776001740822) (lf 6510321741) (lf 6510321741)) (node (lf 17249001717) (lf 1153022670682914852) (lf 17249001717) (lf 17249001717))) (node (node (lf 8191210140077751713934) (lf 878307491996762156) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575609) (lf 7527091324072197799966) (lf 12953575609) (lf 12953575609)) (node (lf 1876131) (lf 140749837656120) (lf 1876131) (lf 1876131)) (node (lf 141304359002305) (lf 1107999865461932102) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 3154468875) (lf 1080971125838446656) (lf 3154468875) (lf 3154468875)) (node (lf 1044949476249731208) (lf 9372080992216517935150) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 62129722662989) (lf 140753864188020) (lf 62129722662989) (lf 62129722662989)) (lf 3522875))) (node (node (node (lf 598025) (lf 3359103) (lf 598025) (lf 598025)) (node (lf 9002857885867424759956) (lf 109962706092076) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103366625961301253300994070) (lf 1130534357481406472) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577896691) (lf 7969669061156398088212) (lf 16577896691) (lf 16577896691))) (node (node (lf 5838725143) (lf 900805692213452828) (lf 5838725143) (lf 5838725143)) (node (lf 1400987) (lf 7084261378811794538524) (lf 1400987) (lf 1400987)) (node (lf 1826911) (lf 747687708499165220) (lf 1826911) (lf 1826911)) (node (lf 17248887001) (lf 8560118003799113007142) (lf 17248887001) (lf 17248887001))) (node (node (lf 1368227) (lf 878300895061114926) (lf 1368227) (lf 1368227)) (node (lf 97926681079912863791333380) (lf 9371864810638310735902) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 140750642962500) (lf 7315693605) (lf 7315693605)) (node (lf 141303419248833) (lf 9076843033735778336848) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 130303739125925) (lf 963882476215304259) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114947084) (lf 7379562420672666271798) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057823917) (lf 7674584199774221926408) (lf 132507057823917) (lf 132507057823917)) (lf 3260743)))) (node (node (node (node (lf 1335429) (lf 3539291) (lf 1335429) (lf 1335429)) (node (lf 1071961176664260750) (lf 1144031966183538774) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130856783528078) (lf 8855355995265201438784) (lf 130856783528078) (lf 130856783528078)) (node (lf 140203907735787) (lf 972852292208869384) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 112710479093893) (lf 12080021539) (lf 112710479093893) (lf 112710479093893)) (node (lf 135801968418967) (lf 112162266251316) (lf 135801968418967) (lf 135801968418967)) (node (lf 123709622509769) (lf 1062934733606715404) (lf 123709622509769) (lf 123709622509769)) (node (lf 2007269) (lf 7969822184643240591382) (lf 2007269) (lf 2007269))) (node (node (lf 3825377289) (lf 819744752982736926) (lf 3825377289) (lf 3825377289)) (node (lf 12685058205) (lf 8855301932278463594524) (lf 12685058205) (lf 12685058205)) (node (lf 1585320401457348696) (lf 91269867552806) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14020088513050675347548) (lf 1153035866164822072) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 127005875364007) (lf 1080971125033140276) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852103) (lf 8855337969871575646252) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986798631) (lf 1130537660848177232) (lf 7986798631) (lf 7986798631)) (lf 3375389))) (node (node (node (lf 2483134469) (lf 3309929) (lf 2483134469) (lf 2483134469)) (node (lf 92487031301390908245950482) (lf 94568469331996) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 132505178579145) (lf 9372081008709192351820) (lf 132505178579145) (lf 132505178579145)) (node (lf 9372026984762366017710) (lf 1153052355618258952) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 96217938911367) (lf 13691805772) (lf 96217938911367) (lf 96217938911367)) (node (lf 466997) (lf 117660629778496) (lf 466997) (lf 466997)) (node (lf 1810587) (lf 828747553519894548) (lf 1810587) (lf 1810587)) (node (lf 16577880279) (lf 1153051257046138902) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537312397) (lf 1135014319085289502) (lf 10537312397) (lf 10537312397)) (node (lf 12953575607) (lf 9297933719155262193694) (lf 12953575607) (lf 12953575607)) (node (lf 827459) (lf 882806692436803640) (lf 827459) (lf 827459)) (node (lf 14093884496544902398014) (lf 9076734940747651481668) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 466981) (lf 1135014320695902262) (lf 466981) (lf 466981)) (node (lf 119311039013061) (lf 9297978763947629002798) (lf 119311039013061) (lf 119311039013061)) (node (lf 1080992019110461640) (lf 1071984265065775208) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3457325))) (node (node (node (lf 1543626759) (lf 3211639) (lf 1543626759) (lf 1543626759)) (node (lf 93091568025198314593222676) (lf 105563719991326) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16443285653) (lf 1130511267736879112) (lf 16443285653) (lf 16443285653)) (node (lf 141303419347177) (lf 9076861010750892507148) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10182836931262867980292) (lf 734173611149213724) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1564861) (lf 123159664394326) (lf 1564861) (lf 1564861)) (node (lf 6241755165) (lf 137998776188950) (lf 6241755165) (lf 6241755165)) (node (lf 17249001705) (lf 140748494782500) (lf 17249001705) (lf 17249001705))) (node (node (lf 15101075613) (lf 918841537910636588) (lf 15101075613) (lf 15101075613)) (node (lf 17248559289) (lf 9371765731446508404766) (lf 17248559289) (lf 17248559289)) (node (lf 1892515) (lf 936856485035114564) (lf 1892515) (lf 1892515)) (node (lf 141304358904033) (lf 1108004263508508742) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 15772000427) (lf 1144019866924638272) (lf 15772000427) (lf 15772000427)) (node (lf 12175328511995280900106) (lf 7379562419573154644020) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 68726792429645) (lf 1152998479547695112) (lf 68726792429645) (lf 68726792429645)) (lf 3440961))) (node (node (node (lf 109960357789828) (lf 3506559) (lf 109960357789828) (lf 109960357789828)) (node (lf 31339772698647) (lf 131952938975276) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116164759) (lf 1130538755527983112) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577880243) (lf 7969822183543728963604) (lf 16577880243) (lf 16577880243))) (node (node (lf 118208171532435) (lf 918841536836894748) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548349) (lf 6715389547731715719196) (lf 1548349) (lf 1548349)) (node (lf 8523604055) (lf 882795697320525860) (lf 8523604055) (lf 8523604055)) (node (lf 1153056760913527000) (lf 1153035864956862502) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 3557138469) (lf 900815587817930787) (lf 3557138469) (lf 3557138469)) (node (lf 112713432342661) (lf 9372080983420424912926) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241477) (lf 118757658394694) (lf 15638241477) (lf 15638241477)) (node (lf 3195139) (lf 1153056758496673872) (lf 3195139) (lf 3195139))) (node (node (lf 1062952877763674276) (lf 1080976071694614604) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130305886822541) (lf 7527172402059630149686) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590605) (lf 8560036922513145774088) (lf 139104127590605) (lf 139104127590605)) (lf 3375437)))) (node (node (node (node (lf 1335431) (lf 3440993) (lf 1335431) (lf 1335431)) (node (lf 4362461229) (lf 1135030264486920288) (lf 4362461229) (lf 4362461229)) (node (lf 62128917192781) (lf 9371909865326282195008) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194343) (lf 7969930263337716285448) (lf 16175194343) (lf 16175194343))) (node (node (lf 918820095354028164) (lf 12215148598) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 9076653869361651925142) (lf 138550545711156) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843417) (lf 828747553117241358) (lf 1843417) (lf 1843417)) (node (lf 139104664461493) (lf 1153029266813255702) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1261038683465875464) (lf 900806791725080606) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 16980091037) (lf 9371846795140289593372) (lf 16980091037) (lf 16980091037)) (node (lf 15101321433) (lf 972868789379727398) (lf 15101321433) (lf 15101321433)) (node (lf 114852565098911132447113276) (lf 1153049060304551992) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1035927981061849222) (lf 1144013272338382900) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933166964745) (lf 9298077842039919706156) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257831) (lf 1044953871208480856) (lf 15638257831) (lf 15638257831)) (lf 3490077))) (node (node (node (lf 9463472261) (lf 3260781) (lf 9463472261) (lf 9463472261)) (node (lf 12282388627) (lf 105563585773596) (lf 12282388627) (lf 12282388627)) (node (lf 1761491) (lf 698134917183275016) (lf 1761491) (lf 1761491)) (node (lf 7584211053) (lf 6125057699778824273932) (lf 7584211053) (lf 7584211053))) (node (node (lf 783713206178758790) (lf 15033720928) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12953526455) (lf 139650862661696) (lf 12953526455) (lf 12953526455)) (node (lf 1826971) (lf 1130531059751780372) (lf 1826971) (lf 1826971)) (node (lf 17114783927) (lf 6789149506826970382372) (lf 17114783927) (lf 17114783927))) (node (node (lf 1302559) (lf 878297596391964716) (lf 1302559) (lf 1302559)) (node (lf 12819292335) (lf 7895990176750040891422) (lf 12819292335) (lf 12819292335)) (node (lf 876611) (lf 972878684984377400) (lf 876611) (lf 876611)) (node (lf 9445881521099734106334) (lf 9076770969544670511172) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 7046897701) (lf 900825483422752832) (lf 7046897701) (lf 7046897701)) (node (lf 119310502109321) (lf 9298023799943902789678) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906726059) (lf 1130538761970434152) (lf 15906726059) (lf 15906726059)) (lf 3359031))) (node (node (node (lf 9597689991) (lf 3187075) (lf 9597689991) (lf 9597689991)) (node (lf 103916265447589) (lf 123155906297886) (lf 103916265447589) (lf 103916265447589)) (node (lf 1098997070428668052) (lf 1130517864806744072) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 9445818464107210014928) (lf 1153012773601722382) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 99516339626117) (lf 774704902311346204) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056381) (lf 131956428636256) (lf 2056381) (lf 2056381)) (node (lf 16980386013) (lf 1130531059885998102) (lf 16980386013) (lf 16980386013)) (node (lf 16577798329) (lf 9076734923155465437220) (lf 16577798329) (lf 16577798329))) (node (node (lf 15033958558) (lf 1080958479508570156) (lf 15033958558) (lf 15033958558)) (node (lf 614467) (lf 9298023791147809767454) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 1044942876092203076) (lf 1990819) (lf 1990819)) (node (lf 17249050849) (lf 1108015258624950342) (lf 17249050849) (lf 17249050849))) (node (node (lf 1417261) (lf 963880277192015939) (lf 1417261) (lf 1417261)) (node (lf 1663115) (lf 7527172400960118521908) (lf 1663115) (lf 1663115)) (node (lf 139104396091627) (lf 7969660047360073564168) (lf 139104396091627) (lf 139104396091627)) (lf 3178821))) (node (node (node (lf 1006739467) (lf 10940022812) (lf 1006739467) (lf 1006739467)) (node (lf 65424633159703) (lf 100067235512366) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571222) (lf 698139315498287116) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727329415221) (lf 8707800032884510294036) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 118209782210711) (lf 1134996726765027356) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389140541) (lf 7084333436405832597532) (lf 8389140541) (lf 8389140541)) (node (lf 1843423) (lf 1130531060825522212) (lf 1843423) (lf 1843423)) (node (lf 1153056760108089528) (lf 1153051258119880742) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 125905692565637) (lf 1135014320159031342) (lf 125905692565637) (lf 125905692565637)) (node (lf 13758931077) (lf 7896017206044386557996) (lf 13758931077) (lf 13758931077)) (node (lf 15906676901) (lf 129752774836294) (lf 15906676901) (lf 15906676901)) (node (lf 3416479) (lf 1153051261475323992) (lf 3416479) (lf 3416479))) (node (node (lf 1433647) (lf 1135019269370642508) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 8855355989767643299894) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007368016167116) (lf 7674674271766769500168) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3539277))))))
set_option maxRecDepth 524288 in
private def p31248 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20ee1a581588f1b218441d40319daa3b840188ed907223b441c6839f0f1a37ba20ac3d90995104620884bb08293b867708edaa10b15c43424e758f1a3b423f7c8450fde0e2a3c5c85f0f151fa60f3856d07d242d203ec07d01591f1e0a381028f1b011403944838a163ec2231c8710f8e0b52200c4e3080100c676d8463213a00c2229c4ff0a6500c6763803100c23a1c83e878c80633b1c76a8def09063b1c029909300d23b04018835d022e39d43f4885f0fbe114a3d9c5750b76192c301445388a6425a29ac535070d1e3e020807288c720a46f78edb213a3b1c862878e88bf117c25884628f1f3b54763878f1db201dc020811b1ce91e3e1ae86dd0dd23b7c76e866d00ee00bc02280411da239d42b8824d06e21dec342478d822a3b623bec6c5090102ae3f688590f1e02aa3bbc59900ba059c1ae807f040242143be87790eee1f4440c88610fe61ecc3c68389032603cc05550c587923b6408d90c39cea43060208070a17f0e1c85ec0ad21061fb285dc4c1097611ea852c7e110c2017485250b9807e01c2854c03f00e50fde1b1804b07ed114e228845321523b4285bc3d9082542d62dc85dca16704dc0ac43f787ee0e0a858c505099542be1ad8370a127424c76350ad8b260e1a855c137008e027a854c5711db9428635a85609053428476d47e790c220a42a2419f82de067a3bdc77b0fcd429e359884b10ab217c42a50a19dc23b6408e90a09dc31bbc77050a58fd64162851c5bb0c050a4e149819ea1434274763509f86b600cc1b8509d8de23b8284dc7990f4942662cf901aa12f11441b88ed0806300cc0188e7508a23b42848d0910b5542567ec87eaa12704447435091870e423e8248830a11b0d6c2b883708907047476c438586ba0e12240c4810972120a845c43f08fd422633785810ac1421e023813720c50a8e2ca846d07110a8615082e10545421602b807f001d420e42c878ea10300540088100a0ff0044081507d879201e213ac6bd0d7e0412138c27505b209c283dc1270e0e13cc19a87371f2a050a83cc50508f53f8628586230e7d04261a38fe0820b042400e8104a0331afc80c507782da01240c0460987b2103a302c0c301cd152630485490c0941d621a84dd08011ede42487b68fd31fa482c444d889a132a839c33f053541c60618102a0df038c137506d810602820d0c5a503413f9e19c8fe6a0d721e43e7c2d50fba1f3a834c50908f5419e142906590ea1f0e42e87c2a0c7020c04f5061825e04a404f505f888219ea426c861109941760b881d500591cf639e8636a0b7007c2b050598b320e1e1ae8386a0af0d7402e838890a32114428505582de168c2b050538b46018c0ce504180be4102828d0491001413e1d9839918b541360e982109fa718d405f840e90cb05947e981788eff21943bf904b903a145a1b7c35b06dd412642f87e8a08f12dc26483fa8e331c1438c504580c201ca38bc7050e2d410e1ad8569074a0dba225c44b099541060e98085017d029e35087268147143c1a487448027028c00980a6a07f138c1ba83faa07b1c2c28386cb0e8540ee093832d01da050a346c68d0ac140e618485db0e3940de41088230fb11ca6385833d0a021d6c3a185a10626137c39485bb205140ce2809032a06b1c2427286930e5540ce385875b20630cf43a2502f88e240b63c087a6a05713a439450298e121c9c394866f0af6158203dc16d0086160c131818680f301ec0088078a04f018403c50258e161ad43a184b90cf5408e28c8739204321bc40d479590ba1e5280fc3470e8d40762bc85b6a03705bc148819ea0330d0c3a0501782be13840ac501584820bd2809c4e307f9404634d86fca01f08e414e500d8ed6057a805c0c3020d1d1e3858746a0130d8c0b680510059401e21f84caa00b138c265485383a607d2421c85f10851dee3bd8852a00716140288382a00320643f34fff828e040401180be9fdb031417a4087825e021a3d1cfed0f453ff630582169ff715fc3014ff98e1606842d185a50e8d3fde2d2819e9feb05bc0d04ff3819204027f8c0c302013fbe05e82169fdb21c440d4feb81c2036c0164fe9817a3f9e0e982169fcb138c22d4fe3901614627f0c70b0a1618d43a24fdf89ba10d41fd4fdd8fc61e2642c8788907b216441e4fdb8e121ca27ecc8610fc13f5e41e88590fc53f563cc881c90173e6c40e48099046202a3c0c78110113f4e3f388190f613f461878fbc9f9f1ef442e879a8e831c2c3a04fcd8fc221844194fcb8b7618027e4c1d304253f1e3c1886a9f8b02242e38fbc9f8703941bf84629f570c1c7d54fc190de218a7dfc17102e60bd27dec1d303f53e8e7d18ac69f7708bc5634fb98e120c742fe872a8fb71c143ed48278646209a7dbcfa106993ed63ea879990ce1e627d9c31503e91eee43387ba9f630d941b384ca915b22c4456802c9f5f09647d34fad819a19f422e4fab89b2174c38e4fa984723e9e0e9831505e93e9609284d902653e8e1168a6e9f433e6c3ea482784660a123edc4d90e351e163c287da8eeb1dd441385449f3f030c0164f9d887e11727cdc86710c93e663e98f9790e21e8a7cac8770f53208c3d4486f90e221ba7c9c31503ed1e7e43788710fa51e0e3c1879e9f23049426982fd0265147609384f5064e050a28dc51d094a146a7c7c5c505de132a7c6c3dd0819) (ReplayFast.packedGroup 6 0x3e2601b8e571f0f00fc02f8070815711a41cb8388806f3ad47be80371cce02ac02f910281573d7c7be8eb5006e399c1c6805b08d212047c38f850b1e02ac84783889f0f02241e083c71e8a3dcc20083e5159902ae02f81c5035e06ec7908efd1dce216403d8f871f12190486740379d6a3df403f8079071a00dc09f91012182015c0318f5f1dfa11a42cc820101560e22880d1011d691dde2cf857901d7067c0ce818710c2061201bc079071a3ad47be8f5f090211a408a8a5d1e42043c0758e85006e1ddc77e8063218100de020803700723b9c7a28261220f16140c35105843e2a1a881c073008244060878e84a1ff0f1403c50fd8b0a0612760cec10fd543ee0218070a127017c84950f9a0660f64257840ca1ef083c2d18ff490b3083c42c50f586820a7a438c5691f9a21c222ac05b08a943ce1f288710fc620143248424a08701fc2ca90be80fb01641c288bd0fda217c841807d208543c619b8358a1df145c3e4881c8a6b109440188011fb2412429a436d80fe0f941b650bd80b240f410290bca1db16940ce50eb83b61582874c4b90982104a721c34b1c85439e25f84c9081d43962a885fea1c714340a74fff90e20f947ff4fcd9f9a16aa870c69b08b1437e1ab90dd8a22057a7eec56d00fe00e40f3808f1fba0dba7ffcfff0849436e27190d987b20fe286bc34305e902be05780ed03254356288815aa1a7018403850d18f323e42867c5670b55430e0988160851b0a34083426584ca1162768c7cd0f2d2fe6824901c96c70f6481f436d815a3b441b64871807221c25a6cb4d16c603b45fc4b4d81e203bc5a650ad8a1a0d040a75099808a15dc1c150898076423282fc23b019541660318074a0a72ab40798ad8a08705bc2d1819f005a3b2611f80ca90b7216c76481af1d7d40e622d84c107f540ce1ec83fa9fff20143f14ff98706160422e4fc3906216aa7d5c50f029d14d629a836e9f1f14343044ec38dd21182760cfd9215d109e2c78649070e4144213487187ca410a337c7010cde1bfa433c57d0705217e25c84c1081d21767cd87dc90b707140d58ec290b3168c0ce4845895e2112424c4ff0c112116259840e882b0d8c20a482f808e3b02416c0651ffd20ae0b78ff8904f1c3c7c747e186c61f823f4c63f0fd1208e1b1908885470d7415148218e0a40e2053c709014d1ca639490329033138c7e14133824a04ca0a0c1270281051609381448e3f1c1438f417982ca05e209ac12502690dae1ad836a86db0d6c1b6437386b60dca40bc2a9104d050e09381428327059c0c9438986ba0e2239ac7070e691cee383873a8e6f1c1c39b47338e0e1cca3eec7051f551c6e382871a87170d741c5471d8e0a1c7239cc7070e710dc61d483708f571f743d547a18fba1e823e5c8230f95205641188208ffb208c3fe477990321de23f8c8190fe11fee42487fa8f7b21743de47c990ce1f223b9c8670ee51fe643387f88f9b21c43e647bf90e21efa11bc845046d204e422885a900b216440243d790be0f5a007c85f001d15164178544902320b42a2480f90561512256c81709591fd640984ac8f9b203c25647cb902a12b23e4c81109590f5e3fa83d685ab1f3416a47b98f960b523b9c7c905a908de3dc8236801f1dcc00747798ef2003a81ec059215940c603090b8a05705bc82950278e1a417a7f0c70b1fc1407602e9058a0071c248154fb98e1640c276fc59f2039032e09680ca8cf71c3433d41dd82e2077239fc70b0e7d1d0e38587428e8b1c2c3a2419d82de06720cdc16f033504f6094813c830f05b40c3418382da060a0c2c16d0309171638785c48e4f1c2439347258e121c92391c7090e45090e0b98242830305b40c0414f8256053a395c7090e551f6e18587da87070d8c1c1429980d20a62414c50b10513b5603490989d0f0d0c81e40a38e16028a72ec363200537be2748fb88fc30fd41c140318fc237bc7438061006216a48138071008a124c1e547e19daa1f8402c8e5d1bde3a1c03081471dbe01c27d4c43f08f53b7e00a81029da31e2c3ef41fd8d261dc20fcc1f905b607f2743c7e11d0e016c76a4ec78c7616aa1b8c03b06e13b0609b80e70046027273ac5bb0bfd390e09f815e8fc300c40d787e087ef15f41fb4861867e3ea23f0c0311daa37bc76080630fc20e341c98e748fc337bc7608063218637bc760806300623b1c76f87eb10c21f8485c8e43006a0dc47689093808a01c276fcdef0fa23b7c03180311daa163c1ae838905461194743829121253b1e76381c500611f4603182928f6b1f443da50cd868a057a865c28b05e943261ab815ea18f0f641fe50c580be01ca84ec045077e411284bc5bb1f19424e6f78ff7820e0054038429982de0a647fb50238a1a3b6e1ec840c852705bc149437186b615a41b8445586ba3b6a226c45508990686034816f0532068280fc58f070d3b8605a802c9dbb136c2994edb88d20e226f7cdef038e00c2149c5a505253b662de84ca905318d480f47ef89c6117220ac04f0706115420a427789e6408a018cedb1daa0d740188053105237bc03080631d0e3b042cc82771d8e1bd436f86eb1db23b7c76e846904fe1fba13bc8291bde09dc7708ed884ef00c44148def00c63b040308e8704ee3b542cc805306ba3b6c36e86e91dbe3b7423687ef8cda1acc3f7885a9dc300c403081151d0d)) (q (ReplayFast.packedGroup 6 0x29c28d8c59f033946b625b84c9025e04b480483ff127e010c16e82ef03f646b461f81ad190a06742cf81c7192546b60f391ad235f0fa453851ad98aa06b4689819d0b3e071c6af51a39082322e8008372927f0b7417781fb235624fc16e82ef03f604b4172812f1916084c0b7802d1932223a645cc8b233f132425f8416993332648cf8c969933078c0f38d00991704bc09580be927f0b7417781fb05ca32648d191af04223264264812d096e04bc8d681e7127e08948d591a5236200b44af865307fa322a8d8c4c9097e2584329840ea35704b409791aaa35f468c16e82ef03f6326426484b7080e0ff464591ad990a068c0d78c831f12324a645c12d025e079c6458c8907ce402468d81a3006146ae0c2816d0a9a00b28d4c3270699322e096812f12aa255c0164c8999160f9c1f18c889917322c1f48d56a34f469c0d181b91899469e67781ad189146968d281bb035e33ba8d2ccfd0346348a8d1c2dd05de07ec096812f234600b464b816d1a02078c44551a385ba0bbc0fd8c991a4e468c0d18d00a34715340c24c99825a04bc0b7802d0a9a326464b91a1030a34028d0c1e3111d326625b84c906c60ffc8d081e512ae468c64c81bb1925326625b84c906c60ffc0f28957234632241f18c8b05ba194c4b085d1234a32628d1c1e506c60b7425b83e907ce355c8d18d5f0ca625842e88d6f234b259c371872aa34707941b1864512c219546b751a18a9a46840f3888ea3430614641493f825a04bc49f893d0059467e0f28c82a33b1394053c319014d466e13181828bdb022c09a45e18bc217b42b0519986ce11f28cbc57d0af611628cac4d11f6e1c728a3c75d228d464e28486c501fe11fa8c8c7c30fad170638785c10995463e0b8816f04214636269911281cb039434d845ea31703dc07e802ca31313cc383812509a61f228c3c43f0926116a8c2c1d9042d460e1b1836507f146062f585df0ac1307e27884f3183d45fe2f883fe88970c7c27687090be210b41ec872b08960fe28bec097027912ee26084bb08fd45ee0a287a38f46145a8bcc86f1f2e0cd48ab81450c1602a420b5177887e1414249907908fa41ee35280e920f542de21690b6a2eb3ccc71083951e95428e32790a2a2e7139c3af869322e144de3829136a2e30c7c393516f89da451a8b6c635042945ae1a382198d7a141c3a1421584320b8c10a51698ea21af47f051678d7a20a2410c4cf222e20828b2c5f107f145863ab862522c144de89b871ca2c714043a99161868e1d128a9c4df22a5457e2d2819aa2bb111c065515b86263f6a8acc60d22af0cd427d8738a2ab0f7c0435121819a44828a9c7671fb5454626a871ca13b19dc84e514f81523ff28a6c57f0305452e35f8742a2931c1c3828c2ea28f0c7c7ed514589aa20820f0c2d303c2094a8a1c75f014d41ce30587388ef3065483945458ef215128a0c5ef0bc6158289fc3290e6d21a64348470a25b137c18e85010e9a0d0c7ed87430e8a179c8964763863a1d8a89ec60d0e7144ee11c826ea2731a4c89951378f9621aa89ac45d09820ff2899c31d0ebe137c39347fd8ffa0faa832c28520ca1cda898c7c30f4d1d8e26f8762a25f168c0cd512d8b4240a2895c86f0e7144a611f91198886032a3b1c7632231449e0fa91258afe061a891c43f08f9448633e826e8507062c141511f819a09c288ec0670059446e2e88716a23317cc7ed511790d620542895115866a1cdc7ca8144a227034c099511185d207da887c43f08b1443617181f6a2171f2c43b51098d5e1cda123c24703d51fd63fa83ea8f271e4c08f4869901221da3fec7fd10d51fee2c1818287df21a43fd83ee8f271e643c95103809e219a880c04d030143de07486a5053d43ce2bc8182a19f15e402181849f3f01947cf509d818a090a80dc06721ed3e2e28087429f0b194c2db4f7d8b0a0edc3f0485980ce21627b9c04903093b9e0268ee68ce719cc1214f5f80d2406a2e1c04d0b0609a40c341dd8b860772790c57707721f8602587e09dfb0fbc3fac7fb0fe93b9e2bc8eb584c2061a742c57306dd395e1ca838687b70f6c2e24e3384720a7a01bce851ebe3e1401b8e33035a070c0dc8efd1e423b9c76a804d1cae3ad27afc037038e38ca742c0371c663a1477381c1034e06f47c28efd1e423b5475a80371c66044c37a8f7c9d0b00dc7198f5f1e423a140d68efc9ebf00dc0e18e329d0b00dc71981c71f0a15e476a81871d6a098472bc10b1d0900de01b80791cae0f247c281af1dfa3d1603190b89caf00dc72b90ff1ee5395e01b8f8b1e42395c02283bf00ee018c77e81af0dea3e1272bce57213a3ad47a2803907ca01e401b838d07923d7c7c2805b0c9214d284ece57006e42747a28079071a0f141e48f7321e63e127c5cf8b038a3e127c5c0370dde3e2a858c239067e0a7a815c3151f793e262bc81849ccf10fc858407d89c6431a01bc03700fa3b9c057c04321a501f60dd81a3036e3e1477e8ed51e4100de7af8f89006e395c01f8f7d090201e403e8f85015e06bc77e40af871a3ad42348e6700ae01f47c2858f07121fac7ec8063015e3dcc1dd8f4506e2430474240af80fa3e1475a84690832192456c86630c4e40aa03ec38d1d6a11a47338057078e0e143f687f30822420c3da859b015e3bf40318411033a43040ff807c815f015c1008599015d) (ReplayFast.packedGroup 6 0x15a32dc057025a04bc32d8cf7201234141d683b31aad341662e83a518a933de32d805719962e061d983a11ae5196e0e382dd05de33dc0fa8057001e0bac61f8c6d189219040f18c59073a0e4c6308c55127e013c621844f18e209cc1278c790cb62e0267bc057025a04bc8048cf719f731541c98c5899ef04bc096900919a70eb41d08d5280af071c02b4c998afa32621b8c02d009a116a02bc37118c22e0c02b8c6d0c82334c62a8c3f1ffe3172672c4c9097e10322c6c07f2179015e61f81af038a313462885a3033a21641498f5f03fe310463a8c4500fe163402b90bf18b1334e096812f19a50dc6096812f06e2071c62a8cd3a012332e0dd8c48993f013c3024c9987e6428a1c4c05507110dc60e381c50ad230fc6288039037606bc6248c4d19320dc48468c430b8631c264cc29318ea16343ef8fd9209220cc2d5864118da168c7af8c4508aa3162645c5bb20a932261b183d084cb04b409484b7098a099407349538afa219249fc57d076e21961f9838284931ba41244827885e056a3d8c4290b6d1ebe37184588adf132425f859b08190dce16e84b70cb20fcc374854904931bbc39341798d2611720b2c17919161ec2017c86506dd003e49f82dd05de07ec26484b7001e325c01783ff1ac6059463480431932340412483731b220f1c0dd8db286e70f9453842499afe29bc1c883931b4641f46d94183970636420b2c00f05ba0bbc0fd8165038e36ca0b2c1b91a0215e40d681c30306349c6a3859f057a067a017c051008a34040dc8c68801f24fc007802f098a12dc067c0450082116a017c00f05ba0bbc0fd893f104e033c4a981e702ca00bc1f491b118aa013c12481bb18c9092625b84c504921172017c0cf104e24fc16e82ef03f6254c007816506e6316463081e7005e32248d88c55009e310c2b787af0f12327c658c07f011d322626484b706d20e441ff8b9486e70e3449f8827019e254c0b28407188232c41b9416583ce0b7417781fb099212dc0b2437386f63152007c2dd05de07ec49f80cf12a6079c26484b71912003c0b2c3fd23663172007c0cf05ba0bbc0fd893f104e32244a981e7005e003c2b683e9080e310403f808f0f121f8c1b9400f85ba0bbc0fd893f104e033c644895303ce00bc8d88c5502ca013c621856f18b20d746658407188201fc0074ccb80b2327e2038c408adf15bc0f38179036e06ec1278c5118ca1bac638400f801e310a644c953099212dc02283ff19122e0e094812b1705322602281e7191229c25c1c52d02b5254e61f80450086010464181bb1926327c37487ad896e131422d40cf819e209c0e38c930b36324c16e82ef03f606b40dc81c3190a320c643819f0af20af40c140cf904e24fc4a98b831996033c0e384071949033e0e38cd31abe0144046c1b919f9003e3d687af001e1e24067808c99a70e546584ccb838e35ea5c1ccd319962e0a669c4c9096e0ff44a981e700da24fc16e82ef03f63394669839b172a0dec1e74ce587ce334e0e38d8c92a706e44a94ccb87ce35ca663c6f11a7d33163778d849707079c16e82ef03f6132425b83fd14e1092616e86530dc61bac34d90351706353c1248cc6993f12dc262846097072e042e88b8299031bc4685495392a601b48d3893f05ba0bbc0fd812d096e13140979009009a15e40e18c8123361182640c1ad1a1d254e0e188270b3624fc16e82ef03f604b40978859033a067c640900921e6254c30d8edf057a0e3464f8d3719630fa47ee4c8199e63b5466586f5022633ea4a9c01905ba0bac026857921e6415441c868b04dd20e617584c505263392413c93f002e006416e82ef03f6132425f82e5096e0bac26288271902084c66281b9038e070c65888391a0a36dc4a98d4a99630bac2628c831926321c4a9c5790b3e0a4c67b4839896e132449f84bf098a209c17782e51902084c66281b9038e070c65883ff005e005c00c82dd03f620e44a983e91aa5254e0f38a70907320e46af856d0fd20fa41ca8841908240041b748398b260d740f385b90b3e334c6798d370af215b43f483e90ac220e44a9866b0ee9334e2cf82eb098a3b541498cd30af233de2b08ce5a33619ea669c4bf098a121467b8ccb1a0e0fa42368b9a996301446584cc585de0b946408213096e12fc26484c5104e24fc00b801905d633146698369236206ec0db8c6518a2167c2bb82930ac21bac33d4cd3998a30fc0f382dd05de07ec26484b707fe46bc62a4cc5927e010c64c804505ba0bbc0fd82e51902084c66284bf098a33948d881bb036e357c69b87d11daa41f46b58cd31ab611fc2358a7299cb0bbc49f8043193212dc264804507fe010401782dd03f633948d78c8299cb18fc25b84c5037606dc67283e91926321c375907d08b933962b685b923461772662cc6d236a01040dd81b7198a36dc6a58ed519ca41f40878da6a36b31b40218d04a36346c40288045189146c662a804319ed211e3f88846a35b0a448404cb1809e32c4096812b022e042c6798ccb05220402640d1ad236232048da517b89ea45ea8dacc49234e071c0ce859f19f932068d891ad234e06e40dd819d0b3e319263fcc7f021632028d8d1ad236a320c0dd81a3192646c464251b5896e132449f804507fe0b7417781fb235a326402291b5235e33da8dac0450376068c53883e91abe46c468951b387ce))) (q (q (ReplayFast.packedGroup 6 0x106426484bf081e017c6348c71190f06b46934c858152103a638c419099212fc6388067081d320e773810b198131c662e8c97025e012420c84b7099204b4636d00907f2418262ec08918ba32a46388c6d18eb06b46344c719a4e019c02b4c6d98ba32a4044805f001d3176054841921cd313627d8144988b1364185871c988706b46994c419f320d32213c399084d30fe094812b02b12cce0d681c71a450e2e160835884ff070c687405380ae00440298c4100ce0e2c16e82ef04fe07ec7c491a684ff0e2c02b80531882019c626806505de0b945998c6d0426080c682827e96670e2c02b80531882019c62681ab18a20dc600f80210b360dc21c5c05700a631040338c4d035e319213fcc45189a316425f82e505d6131463a82a5090a11b413f8bb280a7014c62c438599f631920ccc1290256056a03fc4631035014e0298c610152132409484bf0256056c296840e80a702a426484bf081e015c62e8c4d00d231142348487097e131423e8c3f05de0b7402981ff040a31b403f81fb18d2079c539407f80ae193c2d185bb0c6e01a4622802105d61314897810f188601fc63281bb189215fc2e190550d8e19ea03fc5bb0b460b9417585751932415435c829e80a7015c62e8c4d00d231142348487097e131423e8c3f00fe02a402982ef05ca31c40ca8199042e2ccc32780ad21061fb41c583850b1e0e346328c7f8aea16da599c469187e0bbc16e812b03f631a40f38b8901da2cca638c05700d231142348487097e131423e8a8698bb121c02b8011096e13140c491a7035e06ac6328c510af23b9c0c3826308b92c6e35e847a82f3043c659405782f2015c0078b1b10cb15f402283bb10c92c6e02b8179096e13145c190c108b51ece42c840e82f305e4672885921cd15be3a4872682f305e467291a5001e0b74177817903ea015c2ba856f0f66192c82383c10b6d209e313821282f343ec02bc17900ae317426484bf081a103c0d688591a35015e007805702f2209c26482ef025a0b7425f812f18e20f8458d840d081e1ecc0fa900910b231fc1f281ad1a2531fe0d681b9038632146418c871dce3b5463f4b1b98e20f8402b8179104e003c26482ef025a0b7425f812f187e0f9462a900903ea2c6a638c00f00ae05e44138575099204b425f84b7025e324c61f8c59194a312480483fb18aa00e41c78ce50b76192c2ff840f18f21c84638857106de1f7c824901d10b23132652c179099212fc20682dd05de05d40fa800f00ae05e441385750992192c2cd87b3207e16da649c17900ae209c0d681c3099212fc206840f10b2343c3788d3297bf192c6e486d11b952e56321842496371ecc2064827899204b425b812f0256324c6328d8d1af60e6c4138b1b03c633f40b6900907f60f3c4ee802d009a32f40d681c30216348c6528d429637324c6328d8d1af6209c1cd84c9025a04a425b812f037233f40b6900907f60f3c58d8b9513ba00b4026817b197a034c5ef4827825a04bc1f288271abd32660b78370915b13ec88a43718aea0bac26285bb0ac21bac36f867a82f3015c0bc8c6506e20bbc09682e5025e35ec64c8213104e35ec6328d5f072a22b45c183d0915b04b4097812b115a06e40e18cfd1a86013465e810b194b46b466e4c9980ae05e463283711b6e324c097812b1932357c1ca858d017e329264cc12d025e209e804808c82f305e41b8919e82f304bc16e82ef02f207d4007865906e204a4172812b017e084c4138ede82f332640bc4ca38eda056a64cc129025610ac0ad437386e6326453682211575326610f822714ed0dce5338a8b045a2a020bcc373001e05e432c8549096e131412484588f6306e40e18cf286e7003c32c86930a9105e632c84b7098a0fcc1dc91030a920dcc0bc465b857a09ba1b8c00f0c9e0dc432d85750f62428a41cc839073e0e546ad48399aa60eac6bb424985ba12dc12447b18b361ec23d7c8b10ac1196e007837100ae31942dd81ad0372070c6918cfd1a8605bc2d1857f235620e400c856086e3015c17782dd03ea196c1b887af192632646cf81ad0386348c6a185a31ebe044c66e4c999932168c0d68d22993335ec02a8c991b7a16540d68d2310b2067465281ff00fe42fa64cc6e11703070c6a147af86e2015c16e82ef03ea196c3d78c990dba2e0264cc00f0c9e16ec25f82e519321d0c37781c3198d32662cd86371932101c0ff8edf0786323c6bb8dab1946015482147af8b36003c2dd864f05ba0bbc0fa857f02da12fc17284b7090e2e043d7874319323b7c21485ff0e4e1a1c34a85610032061a3d7c4c5090e04bc09682dd05de07d480484b70f5d326617782e50c6e101c1084b8185ba0bbc0fa812f025a402464c437180ae003c16e82ef03ea04bc096900902da12dc2628c6517020dc45c0859b025e04b4804857f00323314626819f030e0af467b8d058dae31e267bc12d097e0b9417584c5025611ec081829e998b00645c08c6118b215fc32784bf098a061c64c8c7508f6119c506822f035627241608c50993312dc26286d108b12e062cd857f0c9e0f0c2db465b825e04b4804865b18b23154632839118c21bbc63c465b8cb60e541d58d7b198a35da32dcd531abe0e7c6ad86ef1add015e00782ef025a0b7409780570cb62e04669900903ea3262669ccd319f52e0602b8b8118ba0e6462c4b819702) (ReplayFast.packedGroup 6 0x351e30c861f0ac1350e11c90f4882714142094d3f862a05f4310c1d303ed186e30d86210ac109de3838276889704a42254d3785fe46520f0c30103c1196e34d865a99a30ccc89e458b89ce33422b2c58b0ac934ce02a8e569a4f13a48bf4d238606444a055c05b01551f1e03287c6851b0324146423782d608da1ebc35f07ad17b618385ec99fb13ec67e4cf7865e33da672c4ff19c9331627f8cc499330c6464c4c818616320239fc50b0e7d31e626e8c789a3f00f47424ce189da451a151c05b0545185631f8593040a16e430a425d8a1a3382062c25d0189346e02890fc9a2f0c4c8a94d1389da45c2687c3c12131342e19a8f9710de13ec67e81430d4a03a423f4d07899e107c28c45ed89ae17b2682c4d7069a3ed42f64d0181c204f232dc23901c6196a67ec3350e6d33ee18584d90f323e6c09991210fb533de27b910899e71ae436185e099df14041a1874299cb0f64215841284f713ec7cb886f028609ec39b4ce1868a02f40a74cdd89e6145a668c0e30d361172666c23b190d332e27884d30a2d324631287510145323e6488c8f0995331e07f90ac998b13742158532998340bc0a14cbd89f203bc0a14cb78916146a659c4f50e0e146413b881b0c163e5c7f380a9028932a628b8ca5a0421cda64ec50f06921d0a64cc6950e49324e31180a2990f084c10b80832239320e18a911104d9320626c81348e7f18bc35d873e98f30f6421583fc98eb04d43d0886d0e3931b6219853298d3127c2994c5d8ea614ca624c5fd2005310e314856097bf10b48634b838d7642825c0c3490a1e028c3a1861d214119ce1138ac685130d247d5428785120b3414346138b72184a062c0c50ce515962b28ec69667138c1ec8e6692a7018480543f3825a04bc1f94865885218223d8c7b11aee35cc1d18d528f631ec46ad83971aad1ec61c8838f1b111eb6010905a8d1715d4325859b0b6d19ee1dc89528ae717fc04c860087e705b4024802c84ff3f8c38e408d87e63972036c00f00a709fc029808d04ca015c599806700d902360e3808c80db014c26484bf0ae6105a029c27f00da014c6328265199515ce13f8b330b460dc47af81c70372337467e857f04ca015c008818704c2042c65e4371838e2e0213fc57304ca01b4029867b06e209fc36e81c30f5919ee36f83718cf609fe036857304ca014c02b806904fe0dc402b84c9097e019420b467b8ae6099403680530cf6167c13f86f50cf6167c2b9857504ca015c008818700da014c13f82631dce131425b845c8cf715cc1328057002215d40c3806d00a619ec3788371057a310c17782e500ce085c0cd467b8aea15cc13280570022061c010806d00a605b417782e505d6131414f827f00ce066c10b85bb0ac21a2c33d427f835a09fa132c04904c915ce03687b1189206dc2b98c508f6306e464087b08f5b33440898d3e8ef71bac22e45738de231e222ac77b210909a66bd83951abd09962bf81f3030901b603680612062015a036c26900da41f403c8129025a010407384b7098a0f04870406d84d241f403683c10f5901b6036826508aa12fc17282eb098a416403a829b00be11f42b981ab1a3e345c2348c9d0aea0bbc16e82e505d604ac10881b719de061c137867d15522974543827b040a08945ef90528ae706ac666445599a232dc0878d3e84d311540368d4304d206ac691445580da09a40e281af1a1d09a6031826880db132425f806d04d2017c0318061199a06bc66e8371082d09a685c805680db01b4132c03f0022015a0c1c12d025e15642ad802c80db01b403884c9097e05e602f840e80db219403c8071078a0f1c031826500da06bc65e810f1b3d01b60bc8d1e801f04ac62e8d9117060e346368d63001e340401e857300da31a41e283c71b4636cc6bf858f035206fc6938d47030633847608454830746b4869406d825204ac0368da302b631742968d9080db320c5c1806d18da121c1e8800f1a02069c0de8d271daa351a007c183002201240074183970631746c881831b660f1c1e18c691b4609a47738c9284d32e0c0c18db318ba36441e18da3078e31d4634418398da2e0c62e8d91096e13140c18c69078a11645c18c5d1b22060c63483c51b4601ec6a3826902363302134c12d025209a40734c83822633820c1cb8300da16a4636818307a131b662e8d9117060eec63483b71b4631b463ac119198131b66368d0100a231746c88b83077631a41db8da3025a04a408e80e704c2351a636cc5d1b222e0c1dd8c69077207046d94bc18dea09ba5c1cb8300f231a25c1c1c71b662e0c6b18c6d002231746c88f2105de0b740fd81b91f1234025c1cc6d1706018c0348c6919c2071c0dc81c31b6634046418d4697072e0c63a8d269707349c6438c6d18ba364417784bf05ca131402f8061170632a41088d7f19c2368c23e820108d22f02649c11d1a8d321e6bf83911b46060e62e818298db003c6bf8c6d1b6631746c88c9707ea358c1c98c5d1b22325c1fa8d6307c231b46d98c870ad2163c0198c9306dd325e17782dd025204bc04f8013009207da649c0550fbe412472b4c6d801e31b4643d0a918d131b6643859f033e003c0dc81c31a02351c0248579057a061a62ecc6d18ba325c20c82ef05ba07dc638c4c9025212dc0978013013a012c1fc4c6d98ba325c20c84c9025a12dc097804918da)) (q (ReplayFast.packedGroup 6 0x189c10a525f86ea3f923bcc0fb0ef116962d685a4a4bb469439c525b83b2455292cc17102de084a8c2cee12309495e1ee8e66a4ab0c5c6e48f7381c63dca929d1310501494613592310309493e2bf86008e771abc39d5219a4321ce2926c62d0c661582925c43f0926138c1ba845884fb21bc9028707065a049c7cb886f189a09f405484630396085a924c54718e1491e07d80f50059491605e825d200e01a41085185842a46140ca802ca487138c910427d865e13ec67e827d028540063869000a483011c0248270a00f085c10885a3033d15be18c86950add07762719006810b02140ee40a389da04a48b7901b0b76028a91fc6950e92344a884c4eb062e4422860d0c1217204f291ec43f08c2117424983f6a477111c26552398f4e48de3ca8120a3970d048e549f393e627d401652358d3641ba7b9d2311ee609aa919c8630e3943de27d83351f2e21bc87b514b8686452a918c26b0b0609ba917c34105394466415823b223135ee11c8d7a8e3f13542e8871ea45b1ea416a52298d360c5c914522b84da15fc50e522986b20b84837411f8f4e1e5408f522790ee1ea465e4fcb8eca46722a2c57f1f95064607f91fa80fb171c216807c831f06440c78544a44b019408052238eaa4752910c4951f39487e0ad833b06b13e867d087daa43b143485b521b867a451a90cc78310ed485e19e875906b147e63d091f8a4270cf490951b1886246c290ac4c3096a116a909c759228d48462878fb0a3db166c8f645a58b4a1be27d5cfb50699330627c8cc08297052c07d80f51f5520d641e8834a41f017c0318210a41b14347d8501b8e123274051850f0b42406a886d10d06b1473618a817b2399482e3a7919ca413142c3a287430c521b1a34fc3150d3e17e439240878122021a903c1c3038e06b477752058c16455a901c30b1f49468e2fa8c65885a19922e2d1410b8a1582628c33509f6468c8ab437186e231940e28c50a40318d441485a518e147fe1c98e149f2b0cd47ca51fd9bf206bc71851fb84720a6a8dec30b2379477e04491de98eb0c2c26c8c74a3f321b438f51f79056438a8fac0dd1055314e62981c518cd47ce34d826ca3e30f6420b51ef898e105a8f6c59d0e8d47ae282840c835306a46fc51e99aa237040e48c7aa3cf0bd426380869887142c39f8c430e89479627c833519ee03cc8d1479386161e4c7d251e384b60bd28f0c7bf0f2d3b167788df9037a3b128efc7831901037e18a817b01be09aa8eec18b056637ca8edcf1b1d5e04447175195861646528afc8770f52471a7cac1d304223f24054860b1f2a3132897d12f22be1d027fbc0611fed476600a8106a3af02f47f34f959f2a455a8eac6bf1939474e27b8cd09ac713ac6b151d1a102434a7f7c1d31fdd473e1a28fa69a7f17bc69f4fef868a3fba8e6c09503e9472e36280ff053d472607682849b93139c6e451c789f640ea8e2c4d507ce1c727e1c7751f85470e24a843f0b15470642f847c835337c40d48e30a36708e434c88610e1a46ca8dfc32305620d328decfa50fb61b2606686c8a26b138c89a42898a1e0d2414451bb85fe1c6a8dcc6cb0e8d46de34a875d1a253fbe3138feea36b17cc3ae8c98a36708e4430833f0e1e353a8d8c5b507a52e0605186171701406e7d8902885130a2480d8dcaa35f1c8413851478c46451a8d6c74b021146ae2f89002a34f17d40fb51a59b4e21e2666c2e105d233328d1cf95028543de67e90f70285467e2868627017a42da8cdc1732105189631280a2a2ff0ca48bf514fa2ae453c62650858c6a42128cacf9b0f320c5426c8cfb19021c748a9c2e90112454a8c3c70f03ae0bd234cc31502fa1a64136517f90c621b413d8da6a2e31afc84c505b8136416a8a9c5c703f545460be869904e1451e2858744a27b1d4480c482b817220aa890c5c70e3144760e581f6a22b136438e51139f361c72770c0bb1dc14446096823b1f4d440e26c830b220604ca058c0b70161442606f917ca2073f1c3ed50fd82f6418a87ac375230d43ae3368454a1c3139c7d850bf80d206727ebcfd70bb942f606c80df00593a162718e84a15b346c22f506f862e41ba851c31505d2096c0fa50a181c60582415c0b300590a260d0882b00ce0a2280dd01b105601a40a750998a161d0a16dc2e905b609b2058c0b10059115622a9088943b09b4137804d0309286e50d8a1d0ac142161a38fe88b8b0f742e25083847600b283ec3151f4e3efc11e85609ae7138c1ba8d7308b1416e275813ca0a7099413946c98cfa09ca363c6c90d8d411e27183f898e3084c8188216899312dc2648c7107f9410e7df90eb05e940c6033819ea05f1d446495001847a0bd27ffc2f51f7e3f8e0eb85609fbb0d942064e57862a395a7d7cc4120753eae7d8905c9d8f008c08346758cea1582760c1d3062a01b47d781f49d0b0dd41fc4d6b89c635aa72bc1f704b3096417a4dcb8a1e0d243a34dc981c604f2318c6310ac11b1e36385609b7b1d440844db7885210026d9c6bf105136ae1918fb69b4f1e141a64da38fb6033433e845e9b3f0de42c34d91885240fa6c6c31b013607ea6bfc09b00f935ee1a082f49aef03cc27c81429ae713041fc4d6b82c2358e18a80e3013604f26afc5d122a1356e25080e306ea117a6a9c4a10e01196e18b865a9a9f15846a581970539352e35c86c30ac1) (q (ReplayFast.packedGroup 6 0x7da9b2d3611c1a4d8e1c98e16a6c30e841d68f2aa6bf45145a0481390261aca996d32d149d4d760888ea6a6b74cf455a535985f62cda999ccfb14c5481e53d8a8f043e2afa701c4af266532a62798ca89be7481c70181af038a37ca701d2071bee06ac701535789d20fe285ec317233609bc136816d21794d5627583f8a6a7397413853518706005c2b0534f94fe35dc543533784c24cda9a6c4d109a6133c592534b89a2133c56953498aee11627ffc3151ffd4d1e3cc85eca68b3d247b283a11c3d1e8e27a87a30285097e02190c484b3097c12c50d78e1608e486b5343828e032a9a0c06500ce47ea99fc51102c14cf6542821f14e14cee26884cf16d94ce626891baa4ff35dc5515253a4fe494a99bce5d04c6117a841cfbf21060bd299ac8150a31494e9298a809aff17d42168d7ea66712cc206532b864a4caa998c2b11a6d4cbe7cd9144921b24944869145126d4cb68a28a62a6570c8c59d428386560a0a961c4c1082d44660a39118a4ff088c1148a66a4ef0bec17f8a789d8f006c7635253843a29b2103c331024e081a922c68924ed472627292c285ef0bdc0849252895304ac995814e85ef2a6c57182f7248a472455582ab046649fc19c81510952297c0c48f94a4ff2aac11982ab1512062c254c32f02a212a452f51c994ea05dc18082f702a2297c9228aab04660aac19791c70f4a1e9c3dd87c304a609448e4867d019a1abc56b84e72441491617b831125a13e961558fa485ef0bdc0ad4fa58466034c9228fa5034e047a922c2330606034c8e3927f04a13e9619a84a981da3e9217bca9b056e0cec5238adf15362b8c17b9253057e2aac922832f0466072c0e984a902ee29d2929cadf044a2a2288ac30b0f323e6c640911501121ee27e0ccd11f82357a7d2d253238d081e7cb87bf08c60504103828085ef0cec0a88359148e0bdc189830f01a62b8453a8fa51f8e1f72993c32d26094bb697693270ac141b609c83f920d94cae14b82f4a653139c22d40a3869204a4385831f1f7e028a33bc34923aa08640834297852e19da831c03f20c519d67d8867509954c9e3d68027017d17e62fc86910e4919de0648677048544c6119832d22614c962728458a0cf03cc833505b8636416a680c4e7063602546805323863a4ae239dc32f0e754c86284908aa53b0cfc94e531f9f2e32f298ec7fb229a1c9208fc32f09f603b408f8142a6371b1408152d1866e4b4298cc313066e4b4a98bc44d07fd4ace1a292b2a62b04a459953138696057a988c0ff04b901ae07e806aa61f0bfc38e530d8d6e111423d530b8cfa1bda984c6b70d824502983c4e71ccd4c163d387c323914c0e0e683010ee54c062fa8d8ca39308cc15691c8a5ff0ab412a52fd812a04f297dc31f25714be624a86fa98930c7462452f7863a1a1c39352f5863a0bd294bc697252d4bce2bf85fea5db009400f80be8e8f0d0c28592ed0c521d1a80dc3490e1604ac7df901b1fb54b2e35e92caa5e30ab4142501b8bce406a3dcc5c703f112a60698303024a4bbc12884a90f714bbe18180d325074a0c69152ed8a161584363862f0e8d4bae02380e68cf319e42238242a5d30aa494652e783fa37ba94dc339061e4a6a972d0810c09499e19a9266a4bb0ca492e518f868a02f48c752e38046005404f514f9f2e21bc8a752e1861e17cc3b292df89ca3f6a39dc4f70e754b7633484070cc14ad67d287db019a4ad296dc3051abd4b6628492ca9b4f0c2c6d352d7856a3eac6914da790e621e41068da6a5ab101c87152d38ec24b4615f8358a59f491c8fb52cd81e2419a965c49521154b2631f8738980b0c8c1948c04a58f03bc09052c5a3722e0a693c36306ca49bc69351b989d217dc3488722a0070d0c8dc468d89d2400c39385e50bee1a32961c6930e454b063a58c92a57f1d248ea52bd8b8e40d23dcc7bd0f714aee18992b98d26139439352b78eaa1d0a95ac67d244145c61a19170a1330d0c35f8755213148de91b879aa5031d448ea420d86164a0203ec08900f902161068084a5671efc23181cb04ba02f4074821103120a02958c7550211419e19786af20ce33da957c60b0d4a1cca3acc75919254ab60ca8210a5570a5410852a983a63ef4953c1f700924a962bc8186a5470904950c689204d4a7e3ac8108a53b3e5c43790f705d2453a94dc1d31f8a21cc3d2914ea533497c260903ea52f0df42c3529589b2348a949cfa51d9e093c3ed52918d2e1c02947c7d525194a2e21f928aa51b0c8c1a64fc5861613643cc8f9b1f89480619c9200a29f0cd48a7528b8d4a11fa944c04101cd48060e992009aef0cb46bb5201a40218d47e44fc599023f1438e528783a60d1492252858f3204ca883c051220d4a0e3cd87bd04a14a063cc8f9b1f4a09343ed513181e613e41429131028549fe3de87a6a4fb0ce41ac527b846613640698d231f9f3f3c12a527990d61e0c691401d802a007403852778d2e15828fcc4d9061647e4640527386ce0d8c22c46318092011c135462b8c5618c28ecd27323b2028293ac26f009a09b2939c01b00220282938c74f021149be0138019013909ee197827b0f2d49b627d8335028549ae18c86a109ca1caa626c335189949a627183ff09821182933c34d1f32471a932c50f017a18d48f8511f8cfa447a8e0c5052381498605e9260a4c7182c0548214a4c3) (ReplayFast.packedGroup 6 0x472460840c7845e0392017c6d70dba1b4436f85b30af215d42bb872501ca00bc11786a517ae152c36286bf181a304c0638b59066a489c67e40c78a9e153415b83411e4e3c8c76785d10ba6093c6058b8d1cf212cc271845907fe031c0498047259d152e5eb8bef05563c9c7918ecf0ba2174c1278c0b171a39e425984e308b20ffc063809b25d500be2b1822f0a962fbc12282b3005d152e3628239181a1a645c685d31efe3d84774846905323ada017cf071e463b3c2e885d3007a00ba072c7250b6216cc2a580e50572303a347c0630f1d039636b86dd0da21b7c2d985790b6215dc3928be10a960ae434780e500de0acc5f986c5183a1234717807700c2018c8fd454b972e16cc2d887250a96303a5cbc6df0dae15dc58ec6dd1bf5152e36e857717c21b4436f857904e2038c36b85750b6616c48e48b991e36167478382ff04e2033461d8b1d0a964a347da92028a97152c5fd86c51851152e2a58b970d7e12345fd4b97891a30b22a5c4650a961cb436682390d323c3c1148391172d2f862d8872518422f6c15c86dd0aee16c42d98c2117c21b5c36f8dfa984316cc2d8872518423eec6074dfda34a44fa610c6d70dba1b4436f85771bfa0adc6108f1a9bfb1b5c36e86df0aee30ac1258dfb9e363c1c61dc3911e1d30ae2bb85791dae3b8a610cf0507223c2a5ccc7250aee16c42d986df0da21b746108c2b00de0ae45cc80791c012e66247848d1876443c61c47258aea16c436886d70e4a4e6c57286d70dba1b7c6fe8f1b1bfa1b5c36886df0b6615e42ba857727362e6403c806f1bf5443626d84589bfb1b5c36886df0b6615e42ba939b17321c946fe848d05662b6c3628aae9bfb1b5c36e85b30af23b8c0de80791c5d37ee6fd83911bf92e66392910d04562e62810c4f50a32408467e539ba73e15dc2d885790b661b7c36886dd0dae4e8c9ce93ad2736117c0668c2909162b7c0ab8155163a2d9427c80ef21360cd41968c2d0d7e2fea9d6c43f08b2136c2718adf08764ea4563848f1ed512ce26084b308b14eae25c8532a7532b1c20d8ad0a74716cc03c53a1861a1a3c1ac539f8dae1b7c2bc857527421b5c36f85b30af215d42bb93a3273d32962798ca4a74f138c22c53a380f244349cd93a2a74b00f41258164a747174c5374eff88422b02774cf231dd2069477f53a19e4606dc774539f8af216cc36f86dd0dae01e49cecf1b1dc606f4717539ba73604741d58f06a737384c1c88e1ca21b0c3c886539987223d82887c4db221d3b5e76b83911da51c961898724a72f03b419687a2a72b1d9c393539389c204f27cec4db09223e7276cd1970bfe1c3c76c509ba406426c0a152cd9a46426c65e4ccd84664b3211ec23d249a3332962c76122b5446634a91188bcb1d248e48c9d0bca4b128d5c3130eca46aa99bd33727234cfc95dc76125754e3e1a387408e5717c434ec75d23910f6e2f283da8bef17dc34e872aa0d71c1c0e6906b19a14e361998ca89ab71a6c6ad442780b2109a2fcc31d0bf14636181918ca4b702d492d538b85de01b42e382dd03f532ce19a8cb2990f4964643513785fe44da8bcc4fb22f114d61c7853484ff134413f4fab85fa3eaa998c32326614e26362847aa70f0ccc48950c989e6432428b538586520c941918bb8a7074d849a28e0d074a38a29c0c3090e3545fe8bf9144a2270bfc8894fab9f5604d25b8c4f309ea13c45b8537f897a103a227c44f04dd4df627984f514c9412e27a904aa6f73f1c8a25379864e32f29bbc06920e14dd68a28a6ca69f4d3c52853738a0a11f2855d0ab04d54b0e25c92c2a01b006c008809c810b02148065367866a09da9b1c48f09162b0a2e2c29908f5075e2b081d70b894d4e9b090df9c1a4d8c71440858a1a021428890df26ce4dcc32a876b0d361bcc304884510be42849a95373a6ce437c28680850a2242dc3b5869b0de6105c85084c109664d4e9a98460a6cf0214288876b26e6195442f9366a6e71dac28680850a22105c26093678b16058286fc5b50942437a99ac4c10966117288cc3190e5543f699a8876994b329428c50df88620f4a864d12b10353f76279913e99070f7c207468f85c20b5c13640238046005405040858a223f7432686270c3e186404290c90d1e437c641817d25da08f4837815aa1931dac28880851fba193418a906d02c2038c2738d0122320d9c1b190838d3611826fac1a3037237d2836c16d26cd1a8e18a81f721fa07ea042c0851fba102432a864d0a221dac34d815f016602e40b080e31b9248d4138924120da08ec804468f8d461a3c97640859fba02142888357219204ac05980b9029a1a6c37981610b160c5c0718dc906ce130c22f804b21054dc61948276a01b1444806536f897a131c2064fdd8ed63f7486e533789a2134c52551f585d208e46384fdd817202cc286812b1fba14440a6876b0d36058418b923509ce372417482ed24823ec48414dc9862e372288cd1f522313f762888fdd219135ee0958d7a9a0b0c1c6824fdd817202cc2888fdd06ae10b4218869b0de6058499b858b062e038c13983671b92117c025919a9fbb0d5c28881610a1a3f740a680b9016604ac37983171b92038c2c5869b0de2130c221845f0cc63efc016837b07ed4db645b841b1161314e629936b8386071c6a2536985fa04d29b0d3611e760e547a9536782e2))))) (q (q (q (ReplayFast.packedGroup 6 0x2ac0048db51aca37142d5883310623f648248e37054640f46618ce31956030c03287c721f611941c48c6a80130f0c24a85b90b0615342b183c30b2a1a9412f841906ba02ac381870902da002461e8dbb0cda184c39787311b8214ac3798d45163a01340ce87eb0fce05a40b58a2314321c4c38a807f0a25067635282e705da0a8c81e8cdf194e01940619071020e02c40ce829c8c2719b43858a290fce215c6e086b10de60acc6a240098b7216541ae870b0b5620c48248843054640f400487750cda339c6568065158e1a9c6168613078a07fc639819d181f06d46964ac798520e241e28c72801316542d588312092002480f43c38b2a1a9412f835d015612f42618da11aba11ec2b483c30afe160c6d28da90c7616e433685ab106620c43f3904902ce0a8c69086fd1ebe336a1e1c56901561c3c263870d097a12d4384870b098605b42b083c31b4a21f613285ff191e0f8401c86411f9a0dba1e1c63b0b7221f45168a0d0d4e3f0a12fc25f07860fd43d7c4c3096a11621fac5c32429097e12f83f50af2114405582f105ce1ebc76f821315061c2c565860d158d1ebe32e87af0b3e2f060d68d348f5f15e4055870f0e1a05b43d743f58af2114412f83f50cba37321facedf035a34aa12fc3f5078e097c25e857908a247ba1fac3f5096a130c63d86ef08b10fd62e186e9242902ae1c680ab181e0fd472e8c0b17821bbc6064c2b98560e6c1ca8d589857317c1c78c56978302ac1c683f51cba30ac60744518b363e121fcc4c7096a0fec13283f887eb02ac1fa8c0b181e1bbc61d43f59782303c0268579030a02ac1c682f105be11446bc808d07ea07ea6bccec318b635d41d88d789d873b0c62f839718c53b0e1cd839f1b152f0660780ab096a130c5e091071d86302a5e0c2df096a0bb4261869b17821172607ced301562fe46338d7d073e0e6c6078ec59d8a363a608cc1118b60e4c62b4ed381563b4c76b8c5b073a0e4c6318ec518ad3b5e0558ed3075a0e841da8d551d8a35e2769d04f18be0e846ba4ec59bf6346a75bceb71d8a35e41c78d8a9d8b0e8c1c88d749d6f35546ac83971ab9398617882df0302061c2bf81fa8017212c42787750f12002c04747e18b7218ec2ee47b58fc207ea0c9c7b5032536fe21488b0963b36ec6b08dbf197e19b458e40058b9a00143f3444f88a2113a6ebcdd71b7d39263798c7a9c6f0e4c8444dfb80a20bc416f8f7d127e07ea6f8c6f31b81375e36c8dc09ad314c46c54c3b981a361a615cc0b0dde361a610c569075a427a609c3e906dd30461d083ad1aa9303e6d083a118c530366b8839518f5302e6058c631af20e546ae4c0b9816315c1cf8d5498170e441d58c5a97f71c3c386816d06c616142b04bf99afa35841ca8c6697e715a42b38d6897df0c4c9ca4be180c6010c03a4bd78b023e725ccc76b058249f25cbc41f0ba209fa5c6cb8d15ca176c5684b8d8baa174c5694001871e0f8c2b6838700020dba5acc59b0ca216da58ec24d08a9211e53b82291575210617492aa907f337481b928c8fd3183413b47e58612174c13f47258632137c8a146dd867a4ada368c3d9200918561e290a881cb039430a8e1c8cf70104822454b88422a721b6c6d70dba00f41b6854b009e0114335c66b1c5e046c6f0466b823a045c74141b19d8a06c40d28df0818f031c7a88f2f07463d622a5c0ab0dba1b5c072854b0c2b3cbc1d58f5886db1b5c36e859d0da200bc01e80ab06da3d6401786d70dba1674368803d01560db408e854b8dae387229ec1151bd10db61c685b70c7203941b1838307c20db41cb839f1c72389c790867b0ca6375c71a8e3703ce15ac2dc85dd107e21440db8df102da4a940c28245062a1a140fd866b1fc50db6717839b085a3daa072c0e51c5e0e547a040e587220e7c70940c7818e3d041c78f6a818f0e5c06340ab871a01e201ec6d70dbe00f40558e07078201e2055c6dd0dae1b7c78d80e501550596362810081cb1b5c36f8299035a3bc201fc1191cf100f636b86df0dba3c6c01e8e07035a00fc77840ab82263a7202dc04d08bd00fe08982991d3900f607286df0da21b5c7938f070ae21b7478d859d02ca3c5c01e8e4907ca0dac3ef87e32092201401f8f0f00720f945ca8f2501563bc414c8063033a216474e81ff1cc2016c1b640ab8b32415a01fcf0f08d23a7414c901d1de100f636b86df01ca1b44783803f01563c8c79382651d9e00f484687df1e8a3bc45fc8f0e81571b5c36f81651e2e03943688f271e0e15c432383e306d61f8c3f2883d10a2152c2ee853d0d0a091405592a51d9d02ae36b86d10dbe1b7478d8f271e0e15c407281651e2e0f8c1b587e3107a191c2a585dd0a721f7c82481a31de20a6474e80ab1e1d152e0ef81e5219e3b3a0b2c0e50dbe1b4436b8f271e0e15c4017859d078e16dc32c86531e463c9412781651c91093e1f4803910821fa20b2c03f218a3c3c730903d108e1852072c6df0dae2c72063cf3907223d42017c6d70dba1b442ba8577018e00bc7a0824f01ca15e42b18ee31f023dfc01e824b0ba2174c0b2402f849e15dc2bc86d7005e06dc769402f818e03942a585d30ba2093c01786d10dba1b5c1c8856318564e947b1454b805e15dc2ba86d727323d1a127cb97005d031e1278725018e2af2127c5750dae4722017c7250aea16cc36b802f018e) (ReplayFast.packedGroup 6 0x1f82001c001000a000c0d98d7d0af2316c1e38451033a360a0d9c003000235f4056c0ad0de2361a056c001038634ea001c0050006000405681c51a7502b600080ad18b5000e00081b300061ebc3798d86836700040e48d3a8007170c001419d8086182c26384bd218a105a056c4b5098601ec87f84588013071c6be4005800235d2001c6ed242900060558005033a00040018d8f0b1e15a40568d970712364c12f8009191a41dc01c8261197238dc7ec88330c8a16aa01cc1c51a790026002819d0002000c6c780ad1b2e0e2412f8d930ad202ac26384bd00723f6441980092202098469e81b31a3a15943d98d94871302ac132857f038e07140d78c5f1a7a347402187d1078639846cc83f51971097e0ef819d000a00040018d8f0ad202ac6c9825f1b2a16e431d8389191a0fa47eb80388713000400280031b1e01240e381af18be3474151c06300e1097e00080051b2606740018d8f0ad2163c05581c7038a06bc3228c5f1a7a34743e885a31b323d7c66c85ab211e0a8a056c1c7038a317c03d8d3c800700149b78001000a15e4387870d02da166c2b080190e1e1c342cd87ad098e12f420788591a3a06b40388c5e8003067400283f901561c3c263870d097a1c2c0b68389000615e42cd87ad0ac200647c480ad000218dc2078859017a097c69481ad00e231aa12fc2e70e160f8c5028f951249000617882df0c7219440fd825f07c600046578859178242e463d425f86d6216469481ad217231aa056c70f0e12192c2ff4003833a000c1f183e50b1a36d41328c94800700141fc80ab000611542c68db506d6191c612825f079d000e1c480050a56000c1328c950ac6160c63e40038c720e240ce80ab0b1a36d40008ca710b234940d6825f18cd00062b68059084a14d4401880100061e347ec90490f1600040568539043a17722c6c389000a131c25e840f0b0721640d781c704be313a2b1c4c7097a3212295c6390712067400280ab098e12f42b187b30a5636d4692856d214a00e2295c19d015614aa2b1c19d0c720e24055864d1b8214ae2c7887088ab1c3c38492f287eb0914875419d833a0e26002936e833b0e240ce8d610af21c34387859b10b234543d681ad21f6315a1c4c00506d7131c9bf419d800a3564055858f06d632840ce87f1106e02ac0e281c70c9234e462b807b17e616aa1b5c58f000a356405581c5038e06bc3248d3918ae3454021805f00f60a4c5f98d6d0b5620c482482a321a6335212fc05f21f5067602c901e815f12841e5407f8b364dba01dd05526dd00e601c8c12800b001401d848707e900ee00284870f5d001601d807f08aa01fc01d8005015e1b646a681c9036631dc0ce8d2e815f01fc01d825f1aa206cc8f4819d1a6901fe002825f1bae368201dc03b000a01fc3798dd280ff1b8401dc0051b5a1b6c6d8400584be01fc002803b07120f4201dc4a10009002625a84c308c1001603f8009015e00143798d70800b158c12f86390a5600ec376859506ba12d4261800507861182002c0ab0a8e15fc7af8005181e31ca002c5690cda16ac4198fd9109a3084857836b0d060014635456384be18e4295803b0dda16541ae84b5098636ec63385710cda160c3ef84610786151c2bf8f5f1b6a34940b387750b72158c6dc45838ae202ac84f452b9be202ac2ca85690b5620cc4188fd920920a8c6108079188d02be12f8da100fe0e240e38c6280ff002431c859504be02ac03f852b1b4235042b481b30b56348441890490546336c05781c917c2318a057c0af07a1158e32a8dc08a5714ac12f8d4518a606ac0ce8d248a5701fc004825f0ad218e42ca80ab0ac606cc2d5883120920a8c2958c528ac7314c0d783c517c23442295c03b0a5501fe69c825f038a3582004c00900fe1c2438583570a621dc203fc07f04be01e4629452b833a333a03fc00904be01fc25083d1071211560e28d40871312d4261807b08b101fe6d083c50de6314a01dc043078a4112004c0090b2a097c0558dc11b9a35c42b4803b1b8e19142d588312092101c80f8059195d00ee2b480ab0e1e1c24132857f0bfe493c64d83e103be00e41b787e30f1232c42038cae801301fc320825f0012151c03f83890b2a1a94055803b17e61be42d588331fb20f0c6e88d711c6e33221e1c04d1d6900ee12f80090a8e01fc1c48db10d4a182c2d3859501561c3c38485c30dda35c46648569007616ac41988311fb241241b782a307c233b42ff80691b8e0fa464d861523d10e2603f86a50c16097c00485a70a8e165405584bd09860e246ae847b0ad20f0c22a8da50c7616ac41988311fb241241518cdb00d20a448058cbb21121b9c6d444558ad202ac38784c7097a12d438484c310f90f0e1c486a504be1bf41fa83898d4a182c12f80090b4e1bcc629819d80860f1482c407f8d4a182c12f80090b4e151c0558da11b821b943798d45163a01340c2807f1b421bcc17882df03f6314c031861480ff099464a858d194e019c0ce40098e1e1c340b683c3001215843d683890dda097c629801900fd0e260b6870d0e1e158400c81870f5a097c1c48455033a02ac32089e5078a392222ac455036a1bcc15e819f1a69115612f936a871300640c38245015635846dd866d08aa32fc130819d98a601fe1e28076801315fc004863f04be19046da400984be160c2bf85630b2a)) (q (ReplayFast.packedGroup 6 0x15961d48e188a73148403d8363181614e462c83b68a73148403d8363181620e41db45299192233c2e9888e8a430d8c60585210a4e0ede1b28367076d149e1b185271c1a385c1c78e1e8a4f0d8c293839b074e3caa293c3631e620e547a4452186c620e4630451f86ce4e221fac4dd2305098e2dc8fd68367098c04280c783660d941b380c70ace14bc28f8525071e36146c384ca818f06cc1b183f5018e1ec420c85310aca0e446c243f583660d8c75b84190a6214e41c88d86818f0d941b1836707ea031c1dbc5270a42132a0d9c36506c60d9c0d98419076e031c29485231d6e1ec426543b786c614bc28f85251ae235bc7d8407b80f60d8c2d143ad875a47fa147c4e307f50216131838d0042006403b808504c60d8c1db828f0b47158c70483971c15158e1d183911c290a3e1b185631c3e382c7138e1507260a3a2b1c563071e0e9470b8e1d0dde38622b1c3631c26383470483990dde383a03dc3ab00f50ede0378262851f1bbc8ba4261876e480a042c0851185097e9bd85ec810b10641b1808504c220743cc8f9b240632043ed8c45019a022433e825e84c3146c243828e810b098c1c6843b0832021445b826309b2158c13040858832098c26c808504c3207428d8519091213cc45e916911a90216131838d0f32098425a84b70b1a02148c6889c8b1b008400c8072810b3e6c62287991902098c010801906c602147978e1307423d0c0f3888f035a44543bb8ef282d7207428d416982d205ac3b94589861a2e622c1c4d90ffa31122b3c52d0a5e147c2928d9b1b3a3ec22b2cd890a6236ba29ccd691b61098e4588539093a098a29cc0ab11850ef61868239057633ea147c36306ce3f94147852a877319f4881438984664bc2055c3b911620e241de85390a36121c21480aa8a730e241de88b106c620743cc8f9b1902311404485c71b6d0e261c48539103a158e3cc8f9b19020fa462245398772136428d8519090e13cc27884ef06ce22f423d86bd11a914d6010801906c6114603883cc87f30d9c4958b1b12750ef61dc84d9077a14642778534877b22c41b183bc87130e241dc8451116210c40d9842911860fe426c8363077a14d61b3851b0a32121c27884f313e22c6c50243f987f22322295c4e324e50e2625788b106c60d9c250838924e511461dc81b311620d8c1b38f391e5211442508f3107961b5c79b846708ab41e4503445187720d8c79c81b31162136409884510a320ef640e84a1077911461b384ef09ea13c42798451125624ec24d8b1a88a30d94207814708a2126c50b875502c111468cc88bc87f30c2c26c8b971abe174425587fc83670fe4298852703650fe61b18f391ab2355c1fa43b9916212841dc43bf86520d321dcc41906c60f2c2da83bf08320d8c1e5826308320c2c38885590aaa15340158021003215741b18027143602ac2ff89f30772357c2e8886b1e8e3cf43c186f12406046c78143f58a4614a47d843bf86c60fe41df83f487f313bc1fc84f5083246641b28889028e103a1fcc4f111790fd620c83630796136428b83f50b6a02ac1fc848b13e10fe620f848b14190fd61fa83f8889f0c2c212c7991f36471464043f988320d8c1e58367015616d483c86bd140a107c51643f588320d8c1de887306ca0d9c83c92af23d50efe40e83bd8f323e6c6d1920287730f941f18c74876f3f1c622426386c60d9c26d82630713116c147c67d019a440a131c36306ce4432130c36306ce1e647cd92030fb6033433e846084bf171c93441c9811231d20d9c3631ade35c42908fb081570d941b1836709c6116482383fb0cfa171c04491f8811b122c4f0407f862205449688921207626aa03dc36307620e7c794403b851e432a01cc5470aa2180a004c3090ba6134438e40059ff2116a001c4df17dd000601d8009000634f40028d8b00022fec25e82e705da130c01c8d8f0b3a167c23d829d022a046c66c811d1972254c62f40398076002401c8003800a00048838585096a130c131800280a31b0423d403b8076000434d910680770004002803b0b0a0f0c25a84c308b900ee000803b07720eec629403b80020b7c2c28d1b05e202343da4005800a000488382df05da113a002c6f300123674000803b0e1e0d8c386858520aa1bcc6e680ab0002441c1318051127e0edc3798e5d07c201ec68d81df1ba2371c2b3800480f700045fd803b0b3e0024762403b8012000468d8dfb00761bd46c7403b8012000468d8dfb035e3472004c00100a2131c25e8419001200ec1df807e807700045fd803b083216849b7403b80f600ec2d480012022441a0bcc30b1f6e311203dc0090002161425a84c300f500de6c08467006d02b615e9010807700240008585096a130c05683bf007601ee03d80028077002400080ad078210642c283630e1e1c346a281ab00763492056c4190002002402884c7097a01fe0bc80768013002405681b300022fec6be859f00fd06ce0e380ad8012316a03fc1ad1a31002620c870f00020d8c3868585007600045fd800900fe02b42cd81ad1a4902b602a800117f6162405581ad1a4a34ac0e183871a221fb47738805196a2e5408c83e11a420ef472e407f883201fc6334009838e06bc627400387861172000c0030002002400180010159067631e90b48007000462d804300e2000c20c84c7097a05e2002c565106a) (ReplayFast.packedGroup 6 0x4e409d8fbd0c26168c2798739058a1c723c4c8c3080a10642ac83f90c16153438482df05e200043c587710f1205844f084cd0bfe30a23c5c8c306c61e2c3778c1117f30e342c68bf89823230c3c586ef06ae1c24608843b13c216a2608c3c518a51e2e38484870ab215343c587890b5210a42ff83b7141a1eca3c4cd8706c60e343c4478b88323044214878b13c1304638485590a9a17fc6104bf998222fe2490c36513d645e44904c3b86522472266c4cd0e1221f24e7c70918a90fe62e183f9139e0582616c30703ce04d21fccc2d07f201ec6df4c2d985a12241db4c2d8aaa156462386370672273c2e188c310720fe420c860b11fa23dc48484f304ee30b416292d5172e30ec4814c5589ca3ec2623c5c3187b2c6c4614c3b86260ce42e188c3107200ac01084f30a32206c43787330d4a14e49698106985b170c461841918191ac63588a32939f0fe4094840521c2170c46183f9139e10143ef860b00f615644f0887d0a9a17fc20c82df05e2000461087711853371c61281f70b4530964ea93711465308643e8151141a303c28c8c1389e613d449d4c0f903620744378f9b121a455c3098a32941b000417882df03ed27863ef84190852215c4f289e913d60b7c178800109e61f944a8809b03e9273e385812907f21014870493186261d3c1ac492586ca0d8c275809b07f50fe62e188c30c1615642aa8b1b0c6e27c460783f9145a08bc4ec43f99262170c46183f900f60d9c8ab833510ee1ea440a814301d24dcc4928cbd13c1249619a85c311860fe40a280a9108a0d9c0a180e926e624944e79379141924961b183cd0b86230c1fc8d07124a00841b2836321720fea498c931045e2472607c5c3118627c41fc8b1b00f614d44f58a2312420cd48ab827710ee134426987a913d223c43b0807e93e30d9428680bd081d24962e188c309e60d9c4928335028603a49b98cbd13e110062ac854d06ca0d8c93783fb080213a43004c0d907209dc19a888897f7139c9394bef97de232258dcbfb25762c6c5fd8c0b82a2149a5fdcb1b1066139c99f4bf3822e39ba5f7c41f116d2f8617f8d5e9783134c28a4b99a6f23e648d44b9589a24e5a1c5c30d07152c76069823325de068c73544cd899a20e40948fb09637142c385851102b606648704ac7883228a6285802106ca009c7e9840c9447232421088b0943f4ea420f8efe94330d8c50c91750726286e1d08e0a94330d8c79483ad1e95281e1b283630ca6192c9aa49f5891603bc3d149f3a06e0d324d5d3471039263618e85f325bd254e6248d26906704ac419493f86964cfa3f8c0e30fe1236e1a48218909b213446d492b80420d94013850b0c46105c8178dbd017d21f626884cf13fd145628a88719faa4632401c07b100622c242bc12909d63ec2426c1b3126d210e159817704664bba41cc4d3099e23da41bc76525f520d634a87611a2520ce3859210906317cc67048058be23382376c4e90dd9200e2da8c8889071c2c2414801856a0d3238ac36506c617d438a46218be618823f8c36306ce139c84147ed86c60d9c99447eb863e04f23f3c2bb21e11ed6186869b0f691f8e18687b48fc30c6413747df8e1204a42768fb08fa33ed409947c79e720fa472847b584720aec13747b391ee240c2ac854d00320d8c01380a50c0e23848a285db10d63d1c72c881507ca146a3d8c2ff237d0a6e19b829a82d706cc4ff85590a9a00641b18027014a181c4b3808b0bda393472c879907c605aa3d6c5b50cd11e3e7ea851a8f1b23c44ee808b12a1092e19990c8818f092c7d882dd0e4e49cc0948199018e12742d44777865232a2125d27306c60004686802100320d9c23084a10eee1e2c4c6824b1aa21bd46e081c100ee31ea3c5cd8706c61e26010801900e630323bbc0011a1a0b7c176826d0dea1e3c6e081c118f51cc61b283671b9e3744265472f81d21a94240471589d6026c1ff43f989de13cc27a84f107f11c4e89f86a50a711c0e3138277066625d2376c36506c64592373c88922ae2352358c1b31211170e2e1842f0a69191e010801900e1003e4ee89e50ab215341b2836713d217fc2e8800f1b8e132a320c0210032418402b4613940a45144b545dd8002340c0dd8db48b8701ec45845ab89be13842d4c9e9036623c22d1c5a313f6176c4b045a38ba2174c4ab452b89fa11f2293c883076f06cc467436d86724132072c36301ca0e441ce8f4281cb0d8c79783a91eb901ee00c838d004201cc1c685550a9a0d8c03d836d075616dc32e80e487574d841cf83b507563cb21b6c07b06da14ac32e8527076d14ae1b180e48a4f0d8c2d1852187220e7470744898d26148203dc07b0a4d0ede1b190de86db0d8c1b683b726ca16a471444558a161b721dbc36306da11541c883a90b5238621b6c455076e15642aa854d0aba0db42d583910912286c295852113ea17fc50f85d11c3516ae295838d0a4e0edc21d452186c60d9c992436d8a9a16ac1b193651c5215641b3852b08b212bc27285ff1c560db429045ab88aa15642a6836306ce0e442d5852b08b213942ff85211c3516ae22a8391075238641b1836708b212bc1b6c36d08f516a637180e48a730d9c83c452193e228342e88a1288ab0d8c7068e09073a383c1db836d1c22119c247836708a90ede1b18c0b0a4201ec29c8391073e31541db45a39c12))) (q (q (ReplayFast.packedGroup 6 0x6ec6fb413b9d7e06b46f6400f801e02ae4618085893e170a007c00f010a02ac267887d06d6270a055c00f015500ae18f875d2571003e015820f09e60214007860b027609dc41b815110fa0a3a13bc13b0056083c27980850c1620e460682770a320e14199881b10de13cc13c897f02a206cc4714385825614344e740ab8056083c27980ab0a310dae015820f0c1613cc194873910ee205428d848709110a3e87e8279a2ae4e1c39c4269932205dc4ad402b8c16083c0078085116e189c44a8333099e00ac864936d004200641b1848708a1083e007892b11a900ae007892b00562352055c00f0c16206c437820e805700ac042800f0caa193c05584190c164dc4381402b8056021400786550c9e02ac20c892b0c16092446a8277065e228a124c30d0fcd03960f28e44815721f48b788388057003c3278655005647241a5800f08320214495860b10fa309417f93710d62268c15a80ab069a0c94313898281571f543ec8f9b102a46ec28d867d090e2fea015c08504d221f400786530caa1064495860b0492121c072848b005602ac042887d001e194c32a84191256182c13c843113d509e627982770a320b1440d881d10de3e6c399871b0d4a4c2a055c08510fa003c20c892b0c1628cc4ea890302a24d9c49b402b805600641b18367026202ac07386b104ee284c22d832f095e147c4db424984d2106412481ff03662672124c08504d221f412488e504f22622124c08504d221f40078655083224ac305802b0032092407384e704f227544ec830509e6144c40e8f9b0e3619f420280c684f3003c32a84191256182c0a8831125a2146c40d886f04f24e5c49d832f04ed09e64de91571231092643e841904922424476805d04ee0c3c19792d111cd092620c836306ce139c3f68461092a19f412489d5183e0c1488b871a849310640a88b71049109a6007864f0caa47220ffc78f231904ee313800e810b0214007836506c607fc50384eb02764d541fd864d1ee206ec13280308493146440d886f0dcd07fe00781ff0dda19544a941ff810a003c495860b06ca0d8c35884f3027607fc26982770a320b1440e8799026a022414741ff8276003c49586b109e60214305836506c6240c26882770a320b1440e8f9b0e3a171c823413b885a003a042c36506c610648238085001e17d42e384190dda24ac46a88cf027621cc7cd84d10e3a0c24447413b89e6003c30591570e720ccc3138912810b106400786ed0b8e17d4042813b02a2092446784d103fe1c72124c419001e1bb42e385f5010a04ec0a8892b10c621bc124896b13b2087c8cf89828493003c30584f3041f1ce419483330c4e25d20ffc2ff0612253a09dc00f1256182c484890311c213cc26883090c4e1c744718863066644aa042c00f08321bb42888085119d003e00781ff0276083c2748833158d083e1db813b001e1c2c124850f041d09260078ac703fd04ee09d88c317de07fa107c8571105082e2d18a2712ce17544ff41ff87f2159c61e800e838b074c1a3870b0ab2153400c830f03f607d42e385ff12623b040c341938e9e312209dc00f07f214b451485251065016695d815c801f182c1fc85590aaa18dc09d800f13e22354444833500b2230c37388770f522054243851b197a288c24d88bc80b327c4444802b004200641b184ff09ba0fd425184990b8e22c403988bd020603bc0368fb11856335a007c13b07f2092402c84ff001e008400c84a300e622c446488b7083a2862007c5550a9a003c1c685b6801f14bc25185ab001d05ae00081f680b3092409d85550ab218dc1fc860b00b21bbc46185590a9a17fc4f8848717de36746cd851b181e057c0e9854d00320ce4187835903ee395c0c3405991862fbc02c405d82d61eca02cc269049215642a685ff0aaa18dc09d81ff07f201643b886d90de6082c0e28ef51ede3d2c789859900ba407413c81930fe5082e2aa85590c6e0924461887d0a9a17fc09d89f107f2121c305802100320d94107820b081e0dac25f84ef0a26303c18780eb81d607da0e2c1af038a3baa02cc3631e723d447b88f750ad201640d78ef680b3163c1078e6300b219148484269918609a41c2813b14320e342c64385871a15542a685b684d3108420d89fa849315642aa824909fe230c205850509de12fc2578637027627c41fc860b04d21d840af4269890e15642a6838525720c7418f860310721c8c3698268870b1c242ac85550a9a008419c831322b6180c0e982f506b20844145819e84d3145c40d8f9710de0e145168a0504d2107c7a84385a192455c61d4269945a2764502893b142e147420f846d1eed09262aa85590c6e04ec38486411f62137c3ef89f102b504ee1fc852d080a0fe43c4813b071a163421d824910ae230c20c848706ca0d9c28d881b0d6245e4426812b0da109261fc836309d23ec41248cd304d20e1209dc7891186101420c83f9090e04ec21d88570b52146c274881b1f6204ac490413b8f1215642aa84050c6e0fe43058429027610a44618419090e15642a6851b103620744378f9b099a17fc3c5812902a20c447d88c0f02723ef23c5c6b1076e13cc39c88fd11ee240c1628d5e899b066462a413b8f12230c20284190aaa156431b83f9090e182c28d881b103a21bc7cd813b0fbe058209dc8c3099a10642ac854d0bfe058461281291f62) (ReplayFast.packedGroup 6 0xa3c58d88d4851f06cc1948883051e233c26882ff19ba20943c2834d056a1fc444e428f8366220c015822f119107162698cdd206e00c20d9c511004e430a075d0d11039021617c880080ff3e5c437851d0e5e44fa03ac02713b224741db89c880630bf41df4027801e009c01888d501d6302a018c085118601d445b84cf004e0fe403f88c90062003c2798519103621bc66891d7112903ae287805c80eb009c0a88883025606cc467870909d24832013c88900fe2324018808511860d941b1802701d64cdc44181b3119e17f49ab81930832235419a807481d7009c444807f119200c404288c306ca0d8c09484eb0136249424183ff083223542fe8335119e134403accb30fd22252013c075010a230c45b84cf00fe2fbc444803100420064013809f01d602fc0e28cb311a903ae04288c3116e133c03f8bef119200c400783651fce105c44a850b06621fa446a4075810a230c03f8bef0802304c00785590aaa15342ae812900ea4bb495d841110fa10ec28c881b103a21bc7cd88cf051e1fc4075428f860a1c6c33e84a117f503ae03f808511860a3c4cb407580fe00c4187800f0ab215542a680210032074c06380750ec217fc50680ea8803021461e43f980fe0214461800f0832408c5f74037866e00da1fac2bb201d0a3e4b789a3041713cc66841a986661fa2063c3391f9101fe010855500620c3c3b592d100ea3fd400c8071018e37cc2aa855900621dac03a855d0a9a031c1878085243e054497688c31256304c418871510fa0d6417182e1001e00642da936d0a32206c7cb807f00f61044374865903ee41bc0c340c780420064038855500620c3c3b592d100ea3fd42a682c1030e200c37a80a18352083c0e38ee480eb00c418792d1001e155419c81d318e100c695d803080bb1d3c7dc40318062149a01bc2bb1c6500c614792bb025200dc2738fb10032009c05081511b920214018820b010a230c43e84ef0062106428c881d1f3610c402e848f018e01d2105c8c310fa13bc20c820b0a16141428c881b103a3e5c7cd890d07ea1c741828309128d0fd65198a13076f0cd465e428fa5760edc094803709ce3ec42ac854d06ca0d8c30083ff026e1fb42438085118613bc14743b7885a00c21c2c4d127010a3e294807484d3216c0db81bb03463bba131c76b049f16d437f41e9866641aa0dfc4f309e2285a02ec95113ba45144f440318062003c1b190f900ba128413140a58b6a199a02ec0310ab215341b2836300ba10049aa92bb0c01017602e8031001e00641b18027013a43e202ec031006e215c277836506c64d542e3805d00f6121c8d58085118601d64478385119d017604288c3125600c48d5803706ca0d8c4a889eb13d213cc2688309036623c49aa88570b8e1c74435881509a20d9c28b8487011a14e423c937280630214461803126da00c4010801906c601740528f4d1e6a01d471183951161029601881bf0ab2153430186570c0e20dc052807b0626003c3748e030e4d029600c8027014a1e3472841bf8ab215340df82690c0506fe02e803106c63d3479a8f6d072622c202ec5c7001e01740c2c76b0cc901762e3800f0416380c96240318a9a0064147805d030a00c202ec5590a9a0174301828f037e07a43b081bf86c60edc1e585590a9a0174301828f0416093c7b686f3037e3c521dbc5590a9a0174301828f06c60edc1e690cf00620fd4105824f0de206dc78a43f5851e01741db8363079a433c01885590a9a180c3b081e980320d8c013916f1eea02943e381e91ca10ede2ac854d00ba180c147800f0dde0edc127c5590a9a180c1058f7480bb01743b2824f00320a3c2a681850062006401380a5234239421dbce0322b50176323824f051e02144618363079a121c02e80190a9a061401881b906ae06dc6ff424f851e0e3400785590a9a00641b18027106e181c0508647030a00c40dc8e251baa382c711856d049d0a3e007841101520d94206850d0a1613bc29a8487010a230c5f78889076e20dc43e828e876f02140ad428fa2f6145c19a881d14663e6c3094269801e15642a686670cc61d943034037801e00dc9b7426380420d8c85c83cc806f1c24385808504d2098c03d88c3006e1064214895113d20a3c4f540378e1209a42ac854d0c0200dc10585dc84d310c4216826300f61c244f48951006e15642a6860713ba176c2ee40c7916e233c2ed888e806f1c242ac854d07ea18041db826300020b7c25e82ed06ce031c37886e30dae287423d84290416340c6d2803704d1031e16f84bd05ce12d406386eb06b10fd621883b78832098c03d80010e121c2c4a889e913d60edc32e86591a1a07946e343b7810a230c147c4f30fca2792131c4bd096a098c37786e9018d098e1db828f0e1215642a68263085a1802131c3b7051e12d41b2836307fe17745fc83e10002003c1b182631ace33e46b0863b03ca258421b895084c7003c1fa856d000236e467f863f1a3e079413143f5804200040dd81c70c2a312a1dbc28f076e0fd41fc8c53078a16321fcc28f076e003c2ac87090a9a181c1fa83570cc10fd616f82e70cba1bd41ac43b78ab21c242a686070002082c6818dc70dde1bcc6da81bf1a910e16268830906d71dfc38e41e983d2255a147c00f26dd05ae178816a84f30e641d98e0884ef37d401840c7818e1cc2107c1b90346)) (q (ReplayFast.packedGroup 6 0x5bc0b9834101fe1b14152458189b631a225cc4fd09323b7221cc49f22e600a400b80e70c061d7c26f854f002e1a4c22e858108be12e41c184390a65180e3af8cc48b03156c2a792b923920c7430145738d264882266c30325ad11e623d847d0d4a03a4832440b90da1e1404243f38a0e4b2a1b8c2ad05622612175c17302da47ca135c1290e120c7c7df425b9286034c46e423d8d9620a20f9d31b053905ee35d86b507ca1a72033cb8d14e229dc2e88a78808f019c9c5833903a60c341758359008e09bc13586e307e6483c1b8406785da0ce40e9830d1f7e3e9c033823d06720c341ac804700ce07cc13881d3200215ec176817b0a22096c205911108f2025405e90d4881707cc138857b0e423efc88885bb0c9a15cc2ff80b10136056a12dc217081608420bdc067008e0ce4186835902f6096c0f991ae84b749ac0bdc06706720bb47d3830d1f7e074c0bd823d9f2605f4024823c82f7019c19c81d3061a40041768047222207cc138857b02f602642f48479099a102c2cd826882f7011c03381f304e215ec0bd833905da3e9c2ff85510b7647d20bdc06701120ce40e9830d20020bb47df911106b21d943b78d3f07f23f9c23c8095013249043518ae1148e19f42e391f880cf0bb443083391f4e074c18681f502f6019c2c080b5200d019e18681d303ea0ce4176902b0afe40047df85551fce019c063404783a60bb41868339008e428c9c582f4808f0bb419c81d3061a0d6409b80471f26096c17a812b1945011e17685c700da218419c813703a6011c2a385fb210e1c0c108456387564e0c2b187138a423822381c011033d011e19c82ed0b8e01b47d3830d1f7e011c11e46ef91ae3e5448242ed85da0c3400091f28037085c92c80b08023006c008809e8ddb141443246e99882050a373c4db06ea3f7c24e84c108b5145627a84d3091e14521edc5fd1b19076e0ed83da81471d2405146d9a3821044074860b18a11b4e24585168d8f026c5b141b383661d0a358c48b19951a3e18f84ed01c245f2346c329010919760e98091016a455232ac5010eb60cf43a1465385fa1f4401846478f323e6c95a464588ba327c22c46419f2e147231dc43f20f118be194862b85f2136496b4453885e114a314c4fd2245186e91c8142896f1e647cd92031f5a1c6a257c50109be1d0c0d9874483e318bc314813c83df07bc0f882f481071c9c25784b70e863efc230400f8106011c00746158d4248f493546138ea64752303c31d25ee17e47ed85e7027906ce2d08fdb0b7606ca2fac6bf19dd179695c869d05b20b5c81287410c3a0f922f0c4fb0b55170e3cb88630bb90fee26c8fab0b8605e21bbc377012e0fea2eecc81188a170e04485c718f116ae19a8f9710de313439c80a90c1633922d4c4fd1f51003e0078f9e847b003c11e45a3801e17922ccc00f26a1163e00790bc8b1b003c7ff41d7801e075a2c0c00f233515b600792448ad3003c9234567801e4c222b0c00f0e8d1576007868c8ab3003c8c24555801e49322a6c00f0c5514e60078d468a6b003c6214529801e47da293c00f241114960078ee08a3f003c41540b1801e02c2266c00f20f912fe0079042897b003c5c04489801e46ca241c00f0d8d11e60078c8688c3003c5c14451801e33ca1f9c00f07e5102e0078c8a880b003c8a04401801e353a1fcc00f0c350fde0078d4a87e3003c8c543e5801e46021f1c00f0bc10dae0078fea86cf003c8964363801e4172147c00f0e5106ce0079028827b003c2b0402d801e00b2005c00b0d0902ae26884f306d502360d9828f011a01e4377808d027a1b8c25a84c326920004055816f036e0f8c62540ab801e1c343878b590e1215841b3816b06c605ac17882e70b3e084c2d680ab07c700040dc81c319e90d9e37187ae86cb0ac493343638aea0d8a0dbc1b7034634421b1c6570c0104f609e81b3051f0a3c03c8c66851f00040dc8cfe835f00040dd81af19e106ce03c8001037606ca0e0d32f0fa906fe0dd81a31a4906f60dd81b918cd06ce0e38c4a82d7000417882df03ea0fdc0b5413d8de20232055c001189e312c6378c6b040618fc0f28b7c811b04f46e080ab0dea04f46e0808d015612d4261877a834b1214370847c827b00040dd8d0c825f011482240ab9aa200040db8d0c811b000468680ab1aa206f40d2808c8157003c0008d0d0e1e1c3425a84c300f231ec0e081a71b8234d40b7859f0ac21bac2bb86f508b1023663d868f1a6901fe15a8b9880f710fc2488458809704f422d845d009616041f8838280eb003c19f81d304722184888812f271618c401693412559009e00783f300ad005600a907e804300840138e4f07c6392a013c3e707d23cc2010cf671ca60f9479e4019847243da007c0ab0366220c147848717f60a3c243800f01c61fb2007c28f090e122433e8b1b001e0a3c2438367091600644ce8a3314260be415a84f306520d343e9886f00fe44fc49b86a520d1006658d800f051e121c26891bb10c621ac436886f102a1e143d8801909de13cc0df851f13790066007828f090e01ec010801906c6146420c802708a20232013cb1b0e262352007c28f090e06cc01388ed09162c6c4e489d9238612245fd84f31312275433e830509a21c6c431886b1f2e205428c800f06ca106403a840c851f0a3c01388a880eb14142868074851f) (q (ReplayFast.packedGroup 6 0x21fc18d906d02e205b40fa809b0bfe06bc2e3833f068a0eec0f482ff11950eee4998923122e1ec426a91130fa909ae135887e86ab0d1c17a41e982de46a40f487d5140228bc7cd84d5261d07a60f491a8840b3134102915686a7135c7d540538672014a05fc01f004a053405f426b86a6433413542ed892e120204ec017004a0bb404e8723013d0d4e392816485db05c40b682ed013a0c740fa42ed82e205b418981f500ad0bae3068c5085cb1ac44e242a18f322074358410382061244150419186820642150c8cb10fe059415082eb062a0b5c081816d05da0864114896905720b92176c34b0ed20272150c2a1020621fc4658165057a0a9c0b284d909fa0bf400f84db087e1a6c910864708fe03347f887d50ca61c5494689b883c319f40f042a18206156c2ab854f0abe1b6c36a8cc509b601ec2298598820720ec081902f02060d242af834b02ca1c2c2a7855702e604ac2c6809c82070ae40b285570abe040c36682bd05d60c54150816d10fe059446582e586520bf426c82e482070594014801f0206041c43f816f02da0d4c18a82ed1366283c51786af01e23a240d18e8e85db0594468832905d90d4e0b2810310fe22e4150832905fa0d343e9886f19ee227a176c2fd02e605b426c82030d92194a172c203223e194a150c22912d1040e0b782bd02060a8216fc50122c10b7635290788557127c32641e98fa63e5c43781e8853b1af431d425b85fe36ac38d425589ea40ea101cfa1069907a6626926322ad078e268851683c303347ce41b78dc232720d7c347035705bc0b8882682c713b43f5409d914a222c11688c480af0274160805705ae0baa09dc3090ba6108413f409d80ae0cec442809d00ae0cf4468409d813a015c19c813b043a222a09dc93d066e0ce44b8896d0e0e049c076813b0f4a49b209dc337067225c4156823306020c843dd81e10ee5027602b8339066e0cf419d8321257604ec4b18a2f133224cc4d9809d12f504ee09d805706720cdc19e83210e0a06ac09384f502c6267c4b489b913020c140e682330ee61e9481d4163835606bc02b833902c625b419b833912e20cec00f8029020203b4156834f1d39058e09d81ab09ea06bc2688057066e0cec1908163003e00a40db873722ae19b42c8860f11321a0408081e310f620444fa881283c705bc10180ed1d2106fe10282031cbd06e62479396836f06ac02b833722be227a0d5c1af0276134438292bb00ae0ce419b833d06760c840b7816d1216245449c8917121e0c242798233039a06ac0db8863228a1c7449185c703721ce4439930303ca34220dcc60b18c906de43784630e72080c69841ab921e24e4485855b0aae153c3008637125e06ac30685d31b8506be1a88056835708cc184870506420b9c17281cd260607a4231887310c633dc3908b33141104ee0b2805706720cdc19e833b06422574510892d136225e44c9809d8466049c38393030f4a471a02bc057013a03960b7816d1a6a068c686409d86ae039402b82df06b21dac04e816f02e61b5c14e813b0456231209dc16f02da250c4a482ab036e33d2072c05705820bb204ec16f02da06bc0df8cfe80af015c0b881730626096a03bc3bb078a117a02bc07702e2007c0b9835300ad01de09d81e30b8e1ca4072896300ee257c2e8895512c60c4446e84d9061a250c16e816d06aa02740b2895d04aa207427190c7166610644ac84f10a3101de0d585b500ed06ae0b7816d04d10396072872880ef005c00f807680af0bd4094809d00ad03961aa831103c602740b681e701c9027600b8025013904ee0f1872906a60c3409d81b9128504ee1888017004a079c04e816f02da079409d81ab1c7d1ca60b8817304b71ca417a41e380da1cbc7df41c39d96078c72341b986a60c44186816f02da06e409d81ab038637aa0dcc029002e039c0b78177034606e412d8dda8e5f0c44186887f1196226426c927918891ca600b801f004a04a404e805680a705c40b9830f20da014c17a47238bfa0c7483641f3857e07ca081c16f003e00a40b98103245e041a390c95f228a27da326c4ff0c990dc626d843f24421b5423f41f382de007c0148173066e07cc1b84703a22a4a3a21cc7991f36177214dc13102b109567cd8799060a083494941658052005c12a815701ce055421c816f003e05cc0b2810311321c0c46b8933124e13643908917057e0a6a390c16f055a03c458e470382aa1db40b28157119622e443f84d9259a0cd419688d10bea227a309c4d92599180e24f84db08a50dc60b781730535095644c86130872005c014837105f20ad4381812b02a6180c073871509b6488433e8255120a28bc93d89b884ab136c910867d056a0be424c84fd0e4223fc4d980d3046609543dd87d500611c86194843f056a0be4317834d0faa3e6c8dd84d511e6497c04686d08e2b1d4c46d470382ca184a1b8c61306e20592371c32f260a471a0b2c49909fa007c014912302ca16a21b8c613087e136c21c89d1060a126400b802902a6180c07388e9134a11740698371046619f47e792028773034c1dc46139132184c45246a3893e3312309c4390c26054c4658305117201fc4424677893e13fc63646138872232c43f889902b22294317861311a119363b48c6c8c27007c01486130ea619dc26c8d230f321f5418292d70f620c9412e89708c07) (ReplayFast.packedGroup 6 0x127409f82e701ae0562173c3270e0a049c1b0835f0f9a1f243e987a50ef60dc40a140d789aa13841938753001a127406b87a9028632f407483710ef61f4c43782e721ea16ac50a437186ba045473e40d78fb20ae43bd400d8e8a1c1424e81270a820034003853b019a0dc43b687470f4a1e9c7cb87a91f3618843c087d310ee135426082ff064e1ec437480850236035c0f6879110aa1acc89f89071342470c50a44c191d61b9c4e0843506ea497c04d845f0982253433e8e85061244821b8c49d021e04343a08357093a043c086874101de03a4066877f138e13f41b8477f8e0a1274093836106be0bfc8d487d310de1f3426a82e706b60d741ba8f2a85cf280c4f782e7227d1b9e37389c08ef70bfc8d447458e0a1274093836106be136418587cd0f921e5c3e988630f4a480c691871b2076033433e87450e8e03bc08691a91f3a271a3a3d26d02860c9c4eb4745819a1d1493689a10fc626ea3a2c10f021a0d5c3a0c35d1e111cce1858203069a05e433e87d50b8e1e646b99203019a3e7450585d113dd1cc626a85d1226d1cbe26c84d511e91ca62e88c448b0717442c147278e0a0d841af87cb226e21dc96445018a023172391c15711f107b61b0835d01de11ba0dfc1ed037d1c8633e8f9b26711c56058814e8c63372411c831724aa18c404885668ddf49ac35090528093074c16c823f03ee3ef4024802c8d9b3e5c43782048d930f6418f82e50d1e04a42728709099611042a684430a3e47c233ac1290a1a02f4220854d23e1193611c87e08c77348c8f083888c430d7c1b087c88c2b10ac424427f861609fa304c4e322061f6c066886b23be40e202ec33d062613a402e460788561822300c46b08ce3a4a2fbc4ff08563b6a2dece931d36119c74b41f38b7a015a012c02503e5157e012855e82f700940bd405d804a01720b9c02502e5040e0128102801f009400741f1804a07c22fac0250c0d014e012805280eb009403a45a3804a168a0ebc02503ad15b601286748ad300942b64567804a15a22b0c0250acd157601285608aab00942ae454d804a155229cc0250a9914d601285388a53009429a4525804a14a20d7c025035d147e01285248907009428f40b1804a02c20d5c0250355076e01281da88c300942414451804a1182202c02508a10fe601284048433009410c43f7804a0fe21f8c02507ed0f9601283f087c700941f2436b804a0f8a1b3c02506d50a3e0128366827b00941474057804a04f2016c02d004b015c01282291149015e02b81df0049179607685a983163a420d8c1b11de23b3c0d38e0688ff1244662445b887e124423f42e789fa4a2a0f9c56d0bc9016e21f849508f9014668d805a802f189c2828017087e125410a85c52245007e21f84950a0a014200bc43f092a005c3629078802f189c282801f002e0b9c1788212802f1254014801682030bfc1b2402989b6193200bc017016a02ec01485a902b500a621f84950a0a04a427385e506d6399c22d83dd08f60144411401f887e12540289030802f16a4313843f092a1414014801f002e07cc080847c8bcb139c1b592208b7710fc24a90788b53097421f84950a0a171493045998cce16ec334458d9b1a171c13f4573847e45722afc4e50d261d7434e85eb0bbe1c9c37b82d90b5a409c09e444188821b422adc02f25210a4680b864c851710fc8c940cb85220a2c06542a1854246320bdc74902f61a4c2f2455985fa1f4c3ea8f970f32147408781328aaf39dc0858e008a9f04fc86e4527827e1486288931283e70cfc0f941ef800207ba1bbc4eb06ed12f6272861480ff0be403f44af8256473a244c39f0a410eb61d283ac85c30b844204401855a33321fac4e50ae5010602090d2878b12442d443bb861e49f2177c33707e901ee26d807a85cb13a42fb426b8ea617d212cc30b2569063e0b3818e82970bbc0a54219867e1002100c3171ee507ce92c855883d33b1c8ec41d78a72075a0edc2bd091106fe000825880d702e403541b3863a406a0d7c3430a4d06ae3a884bc82e70c4c19e805c82e310fc0b7c49326e501763a781b300b905b6384931482cb1d2495c4103905218d40ed848281cb144495d815e817f0cf43aa8218813b27cc28b40538e9a12ba012c88b0ab6155c0b7817102e6014c04e830f20da171c0368103004a17cc04f863706a2224405f81bf1cd208047804025861e41b4072802502ca05440f9416582ae0544448889f119622142e380ed065622fc26884f502861e9444c8f9b060a1c72012c30f02e205b40fa80e5013605cc0b68025058242aa081c17102e61c2c19e82f481cb232c0b8816d061e07d4044906d0b8e31d443f409d80a60274452409f8e124bd204ec2231121014e081888b002e05c4014816d004a06ac098809d00a6274488a881d01ca1e844368c450fb6171c33e81f91f26027c07384e302ca488417289ca81cb13640b8816d1902348c0448fb31309014e029918f1946039204ec70900a602720d5c88b03561c24029826a8357222c0b7817102da06ac19c80c700a60c3c1b6870b141a07d42ad854f02de189c05e85ff01361bba0d5c8a50207222c15c8102813b05b404e4103869605b40d581310206027618e86210139040e0d581310696040c0b041ab8696156c2a7817102da09ac43f831b20da07d404d85ff0356156c2a7834b04d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x133c45385e19142196c44d85a385f20ad4155446f8206078c172c00d02bd0aae1b0835f013a0b3c16890ee83c703bc1b8410383da078c081835d06c213c42378781103e145c26885a305560d741b084f108de1e0440f851709a21784443831f0e1213c41ae836108de1e0440f8517099e21d40a889c113ae0b94321802b1399190e105867512e5178615588870a1e05cc45345a383da0d741b084f108de1e0440f851709a2078c2d185e11199181e22184828bc30c7c0b245a383da13c41ae836108de1e0440f851709a2078c43a880d0f0a168c518832919ee02144da865b1335168e0f684f106ba0d842378781103e146c0f18875101a1e142f0802b0b45178646983290c861ce22d1ca2b065233dc0428aad0cb626520f1c10306ba0d84278846f0f02207c2f088eb03c624042d1890719ba133c34988f51bde1cac46f822d11f5168e278835d06c211bc3c0881f03c6240446c8517099e168c47a45e186ba0d84278846f0f02207c2f0851682e713940b945e189a21e22081c35d06c213c4237880d0f56049c38c81431aee49b416885e1099e1344081890711d623d448084c18a160172081c143066249b40818747257628c2081c4c10205149628581728207274c4d3897313820c7c172810289830c4445a88a1119a0b943a781ae8973033407080db024203a42924473937e278c4ed91ab13cd0fb615e864c86e3054444342ab926a05444e941ed801a2302014c18b050d003601488a703da055c4698155110e1954352875b027a0aac006836106e2284439880ef19820cc4084897c86e30aac45d86550d4a13e4382812706c20d741af80ef08e6201c3e484d9110107b61b882ab005200341b0835d03da26fc4e388eb09ee054c48d833501de12343038cbc83db0dc4260833509720dc41f682ab001a03bc0a187a70f0207b40ab872689730dc4155872287db0aac27b84fb11f20544494437187da1db495d849f026205541b88cc50dcd0dc6092870706c20d7c1b884f70f921e941db888687db00a4453437191760aae2488029114e055c3be83ed06e21db43bf82ab11f610cc25c42ab8eda05541b0835f024a135c1558705118e221c46984fb066a1f340c184330f2e1d047b542ab89ae04940aa836106be234c46688c7110e1c1c68b876309f6171c155888c86e305541f6877d0e5e049426b850307c20d6c1b0835f119a0dc44438d170e0e13ec2e387f48e5f0fb43be84c10e5e1dbc3c4d2bb12011dbe093835b06c20d7c38284d507d61fdc3e684fb017e241a1f6c77d001a0fb420c88c70ede12e23bfd21b118d1df63b68cc511691d1690184d91da11d0608792028e5f171c2e88d1712010dc6014800d116a22041b883ed0a062332373c72f1202135c4fe45e186c20d7437341e19f361e6490181e10fb5116e27e845a8b8717842e147338d4237ba398ca11091a279a393c8f9091a23ba303d02d08dd00a624f80288433060c2358cfc805300a410c45338d261912280c6c50b75086627f88c7043222d428088d30a66221c113860711251b6627f8607817a181a299c00d011a0ca410c88b50bc21f4c1168085111a226c3928315119a1ec43bd822711420a9c03a88928a03086445a842b09ba127c28042ab81163bf210cc28f0432231a147c4db055508661478127043213ec29988cd027e45cc41d453386c20d7c39842198a66086436c8a310ea60424113897c8db345cc36c421986b60d7c10c471989f207b481693788db30a3c09f883a851f0a3c36c815311011b66006835b06be247c20e86d9043224d236cc28f22e62362147c00d07da0a3c28188cd09ae1c94469889b0b070ca4266428f851e14ce00683ed883a22ba147c28f06920d1c1138910851f140c26b835b06be2334029828f063a0c6429987ff07da022c446453385fa1e143d085ed12964ba44a2450386b60d7c2c1428f851e08b444644b3868e014a10cc2ff09aa12ca006c42f093a1b640068503126a137c10c4503893a1b6428188cd09be1d7c29946098472472a259c5d10ffa357a0e4c3750c1219f46b984b30b8e072481f46d9801a221c24e84db0a0614cc0a9888109b2049436c871911a60ca43b488c70e4e13dc45d8733087e0ac48c988a08e3300344438503093a136c62e46d9914e055436c46e78c42201c23746d9801a221a359c67d0e3a16ae2e38d72898305540ab88d886e3229c09e88d285db0c7c029400d801a137c24e82198ebe114a0c1c12706c20d7c25687ab02850036301813f06c20d740068753146213ec1768a1101de1db43b489d3144a4de403f91e518a21e9c4cd89b50c1a1e0411c82bd12fa11cc116833f0d4a2594807829f03b61a6403480152542060c10c42ed8a6200343a98a31093a13ec19a82e78db202a40a288ad0f521a9443b9205085e035e85d91ea801b1d4c00684fb11a500363b68753001a035c19382ff05ce0ae437442e781de03b4074849d11761df445040d78e8a23ac4eb83350e0a049c06b8f9b0c42135406d80e101c627044c3830505ce271c0778cbd18a21ea430588770ed2273466889730a3e3392173c37500f619f409b87190b8e41d206bc33505cd00363a987450e0a049c1b0835f001a275c19a80d70f920b9e43987a519fa050c65e86a501d20bb44e340d791d6138424e84d51382130487a8863263e271a006c753001a) (ReplayFast.packedGroup 6 0x1f2c4358135000e19f43ed84ad0f56048416e8a110306147407483f283070b74081812506be0d840f684d309ea1f2c4358135000e19f43ed864d024104d6081812503da13d42698621103a0d7c1b084ad0f42048416e80cd07d63e44358864c800f040c0f684d309ea0d7c1b08125095a1eac16e800705fa0c0c18589d313361f8c81d89b4800f001c081812506be0d840f684d309ea1f2c43585c7188a002e16e88cc800f040c0f684d309ea0d7c1b08125095a1e8409a8089090e4cd4310881d0a3210643e5886b05ba404c0038c451199001e08181ed09a613d41af8361024a12b43d081350c42207428c82dd07ce27f400389c100160cb44d787e3231a263a005c10303da134c27a835f06c2049425687a10266043c0c14007820604941af836103da134c27a87cb10d61f6c310881d0a3212b43d0813507ce04cc3c285430a82001c29d85370a7e0c9c005834c82430b740f684f5014a040c269812506c20d7c518870506160fac25687cb0c4211bc06687a110d6207424381350fb61c7428c8089238a19f42e38419226a280a06bc487024102960f6810309a60d841af8707024a13cc877848f08fa1e846919189103a1ac424380a5066a0cbc0f180d685171b1401b41e3820607b4269847d0f420b1409a8089026603340f184f306c20d7c8c4881d0a321064383812521de121c3e5886b25764a6414587b5133647144c7428b820607b4269847d0f420b1409a832f09e60d841af9189103a146409287070f9621ac4da91c5135d035e4ef891f051626a2052c1ed0206134c1b0835f0e0e049427990ef091e078c8c4881d0a321f2c43588730e72029406b89e3257618f462289e681af029425e836106be07b4081918910e613cc39c84d30e0e049423e87a11a46207435881e30a321f2c43584bb0c7a311406b92bb1421035e08181ed09a604941b0835f2312207438384f321de146420c848710e6035a25dca0b132a27e4239c69b2495029625e836106be07b4081918910e613cc39c860b0e6e1a942698707024a43bc24781e30696207428c84190f9621ac31c876b097619f43ed80a508e512f61b0835f03da040c8c4887309e61cdc35284d30e0e0494877848f08fa1e8469181e30f9621ac25e84bb0cfa1f6c2af92bb13cd157e0f1836106be07b4081918910e613cc39b86a509a61c1c09290ef090e098c160889a897b07b4279810309a60d841af9189103a14646838707024a43bc3588419090e21cc06b8a0a897707b408184d306c20d7c383812509e643bc247847d0f42348c0f184870ed61bec37b82c10b6a262a0f1c1ed09e6040c269836106be462440e851908321c1c09290ef090e21cc0f184bb0d62271c21f9193134e0cbc06b44bb83da13cc08184d306c20d7c8c48707024a43bc23e87a10faa12ea005c24d185a002a1f1c75d0df61bfc33286870b5a0f8a0f1c47d0f420d841af81ed020646243ea84d30e0e049427990ef03c612ee17e8329069a046c7c841e383da13cc08184d306c20d7c8c4881d0a321064383812521de121c3d288731236455c0f18c4d24da33f430589c7015203a4352812088fb040c0f684d3024a0d841af870709e612b223cc5690df216c495180568827157c2f585df08171b0435b805687d7040c092836106be1d121bfc2fd01e613e4374437787b236421b8c37d06fe07c430391f08207003408188c086bb13dc92e435b87b2497c214844306ee120c42f42e5801a390a025c04b0995053e28483e5029d0b3e205930e853b10a4742400f887e1bb41ec925f001e40fa081c1031101048625d841281af1ce439b860b0d4a035a081c12102060b3c1728a31090e122c14e8a1085cb121c18f8165091607cc50a42cf8242040c167848b090e22ec0f9c31f206a1c242738129087e16ec00f8e67232e1adc0f942dda57604fc17242cf89e6121c167893502a2274c194848b142210fc8e185092326266c4da82b5046611e2167c2cf09162842167c487059310fc2dd907b26e5086624589288243040c090848b090e234c14e88ba83c70d841af81272216078a090c103091604820f1c3350431048645d8103090e123c090843f09e6134428c881b10de0d7c1b087050f9a0b3c16e8736824304a4090843f0832141445788c70b7616d48bb8017236211f41e586c5110e01144168c8307c904861ad835d083e22d44578b3306ea3552081c1031102190c0f6812109a21c1c2378371114e13441b0835f0e0e13cc87782c90a2e20747cd871b104a1e141678ca90a8214ec29b85a30f62429c342416da356057a090c1031176048495d88cc8243233432181ed11020fd41f5816d065203340f1843f097a263c15a80850fa61f5c43787951fba048435280e90a0a12120f1c4cf09e60ae40f143eb8c8607b44408723138200ac267831f09e60d6c1af89cd083e144c40e87f9257a0faa391c709262a220238cc49320f112f607184bd02c51b9e59988b48a4b13b429246bd86460272321c1030c86234a326ca11017e274a321c8bb0bc31af42dd446f86c20d7c09384f521dd0b2e22380f701b2417a155c00d02c1040e081888083c70d841af85170556206c16582c90f99040e0f6810303c611bc45380f10c86178426888cd025203c40748709114222d41a0868f0a1a438c303c6070da1112e286844a8bc313c42f0464389e2)) (q (ReplayFast.packedGroup 6 0x29cc1a982dd948a097c56682dd06bf2b642e987e518ea1064210808916c62b0a16ec05114ba0b74172cc9315b90b76522825f159a0f6416e8ad90ba61f9463a84190842022417242dd80a22974522825f159a01f4216919f10de2a1c19987390553182c81141ed843e2ada0cdca45266e46343cc881d0a32145c20c848703924d8a028c05103361d2416e819b03da0144276835e83db0aa455b82dd03360c74028846f0ec607b21afc73f0be90aa609f8051033604f40ad419b833613d456b805105522adc23e8ad9044e0d7a23ec19b09ea2b5c16e80510eae10cc7f086230d6a1cfc1fc81d70b62197a154c19b09ea2b5c028875b02120aa2155c30b05550aa654386550eb60cf409f826b04ea2aa489785e483370144154819b15ad0aae3cc8f9b1abe177456642a995b604fc288815f05521d5402842a985522b6415584d105ba11f440d85190a2e341c20c93630d8e2b3223ec0510a163e5c81d914b15510aa6154854e88af13443cb881b19021464044841920250e160848a8686c308b456c435f950e0c4e3a9810885bb29cc16e8ab700a208b456c875106262a1c084805086270b7455b821f14e50b7616e8a872562014216ec2a915b2088453942d78eb60422154d21300a109f627685fd1bde0f6404d905b08ae0ffa0c2c5b5158501f63cb8863190201f46224131861a08e467d812080a301445438131043a29ca098c185156e01445438add0d9a1f4c0988a99066a02120c2c051150e2b7413e8adb25c22b64306818484fb04c454c8051150e2b74366886310361e5c27d8219060a4a545228d7f02ae2b3456b84d50a2e146438e93630832171c3b587ac826301445438add0d9a13ec0988a730442087c56c8ab704fa3f2c56d427d90c6206c8a2830907e62b34522842d02ae2b5c26883850a2e1c7433e84870b564d8a098c051150e2b7409891b515b2089c3068ab7030b314498c818484c71a543b093a0826301445438adb026208661128ad8830b03b4554413180a22a1c0988a451afe2b3426a8185041b088c55b418595ba01445438d7f159a1b3440d84fb0582055c56b85170a32121c20c841b15861dac13185b50cd219bc33385a107f104c618a8051150e2b7436688630f2e32049018c450fb6022406685c70cfa07ec174826f04460b0455b405195ba01440988a73043206140988a73041a0c4c54c8a73063e04fc3b2931d02ee4c64554810501da3a2a098c20d10622b6423e836102610616106818514e609f456c822d106a2ada13ed1b70419061613d82a880a32b7456d818514e6014410cc22b15b101465398219041a0c4c0ab8ad709a20c4454c8a73027e1dac9688105155205dc07693971d16121c0c087fb00a10866106821915b208b455b82dd026108662c48312830b2b6c56e820d04fa2a64182818515b211f40e98339229e218c6af8acd06be055c2688ad6830b2b6c56e827d15320c141068185156e08640e98335067e453c3e98800830b0614098427d84f62adc17f820d0252076c10cc36515510836522827d156e083456d82d714e608b410c8ad9095b1cac56642d7841a2b6c16b84ad0eba2b62256c27d08fb08bc55b42d7841a4c8c56d42af8be249aa10cc3351a0a17b40458219054e1e5c94e8aa885532adc11791b515b10836522827d156e0bf427d833508fa29cc0e982af1532369c39c860b05523f1410682d70062453c3e942a9866a1e943ea8c4d069a02a41548217067e2aa223ec27d062708a455b42af85fa13ec19a83151f8a21cc3d287d50e6e49b41a686a501d20a9c15790b1155109f6522827d15b611f45228a9906261d849688fa5155111f6522827d15b60c4c19c82c106b21d9c237c2ab15ad09f619c830b253629cc1f9827d15520afc94e43f389b21e5c43183eb985a31121edc1d307b50d8619c84fb03a60f6c8a78acd1036341a1afc33903a636348a785c7246506162688305067213ec0e9914f1036218c28c871d0832171c313818486a74aec56d42e5a07e2b0a16ec27b14e600244318f9b1f2e04848e38aa885a326ac68342ab827e435213dc2c1008d086626b833506a609ec9b441ed89662b640f1c227150d066e09f826b0ea62aa408280ed02121cfc543819b0b51060e0a98a448263055c56b41218f4a21cc67e926d0d4a03a401b410382aa2b5a052c76b25a1003618784d515ae484c56e84f3188a218c435886f102a146420c841b15861dac96885b51552199c197907280170bf48df40078206001c09882aa800f001c05288d2800f003400381ed001602fc10c400b801a121c08192bb119a0c2c38281ed09a604941b0835f0016048425687cb0c420fac3d0886b103a033464087db0e3a1464044867d0b8e106489a88b48243003424392bb119a07b408184f1091e02fc4f7812113bd0036052800d11a504d6249812188520722006d2bb119a04840818131001a056a090c1ed0206134c1b0835f0e0a0494877800b0e1613c409586e71175002e0f681030eb2231c20f8502800f040c0f684d309ea0b74090800708de145c38282d1103620743d18f970f3203a417289d301de348c81d8a11133626d43658036800f001c382800a800f048416e81ed09ea040c269812506c20d7c25687cb0f5621ac09a80070cfa1f6c0c18d77136a1afc34b86890ab9060e081812506be0d840f684d309ea) (ReplayFast.packedGroup 6 0x12ee04a802c818b0d2403e4023897a0d1c18f81290e1248fc3a484bb1a2645bc3438691007214e425f9019018a090c011816289770c7c3a48d132372155434384ba897b1d242fc85f525ee12ee29c86bb271d12ce35a853880a304a43848050895b1434364444189a6133c590418f8cda1844307818f21690dc6385850f08820dc2252c4d10a32202c8a2447da20e0ffa237c56b08c31a1442883ba88af1c3480a43fb8e1a11021f1cbc9045a2dea0c7c83d07c5001e003818e87c7001c40743bb800e20421c2c0070ee90d860ea856686bf0c9c1928b3e8077171c0368575061e0eec0e98fe7018e178c2cf903100ae1c3401d4353861e0292178c76d0d45052e3ab9146810f0d04871814b0ace131c1788086863b0ac492e40d986560e2200dc1d306360d140958d3f200247341fb821700360364888823b09864d0a0a5c56702960bbe1ef808685cb0c9426642e1860a2e5a16ec7991f3633ec640915318890aae3aa833b07150a5619d827d8ed60e2a127c2b11f5d0866359871a841b3f1440e41fd847233ea098c2bb026107b604d8fd0836716d461141ab862202920c2c03726ee0bba0c1c3f90091014e18e805280fb142c03e4103a64e40ea03ec7430d6a14a2028c6071f1d0036006818500a2040c543405195b2003403e8ab700a2297484281aa820701f4106400d82062b6c56e800d09e62b5c3af818283371a8440c84831f1d060e0288a5d001a2b742798ad702062b6c0a98a4500fa2adc19484a5099a467454c410395ba040c522819b159a00342798ad700fa2adc194818302f217441478ad8833700342798ad700fa2adc19483fb030701f415c8ab68207003456e84f315ae01440a98a5c80fb00340288a5d00fa055456b84f315ba13bc0b9407d80a229740aa805114ba01f40a88a4480fb003456b84f315ba2b6c0288a5d00fa42149328a7304be2b3203ec07d15ad030e18790d7057611840be82da80fb2a1c00684f315ba484c10c400d80a229740068ad700fa137c0aa8ab701862b743a681b314e6040c1b040c380a229740068ad70306014452e800d15ae055455b80c315b2066c0d5c22d14e5066e0068ad7227201f2061c07d001a2b5c0288a5d02aa2adc19487251532133426b84ac80fb014452e800d15ae060c56d800d15ae01f455b80c314e607b456e81ab15b201440cd8a5c835713640288a5d05be2a1c19284cd15320c2c13581ab155205f4158870283db040c56c8329018629cc0068ad700a22974155887319a21ce4543860b03c70d147f44103801a0a3c56b40c3845a2b6412f8acd00a229748cf910480fb014452e8103001b014452e800d0186078c03e81ed14e6093c55b81fd15b1086e9738c4883fb0ca4095827d159a133c20f93710fd2182c543834503a6097405e809f04360a54064c0c903f9093e0518adc83db01f455b836103c7030c015800c8187030c56e8adb00a2297403e8ab705fe061456c8b97159a49940f1418580a240bc52e40c395b600340288a5d030a01f455b82ff03da2b645cb8acd044e2a1c1a2825d017a416c06181d30cba13ac04d831b0b1a08440fa841900d2402481941ed80fa2adc0288a5d1fde088c543418595b61344006805114ba29cc03e8ab7065208b456c821f150e467c12e8acd0bb60b3c69b8a99054e0ac43188aa880fb0034028815114b9003603e800d030a1d3c55b874b15b2014452e81ed14e6066e84281e2830b2b740c28ad900fa4cdc522805114ba04ac0cd8acd05a2341c20f8a73103621bc6688a8703a60d1412e80bd013e093c146c0c906da0b840fec069020d066e0c2807d001a14440f68a731bde066c0fe41ed830a2b640cd822d156d066e03e87610019061603e875d001901f60c28ad9033601f4539805114ba421454381ed044e2ada0f6c19b0eaa00320cdc07d14e6291456d830b001a144456e818515b21dc45cb8acd08ae2a1c0cd827b1531061603e8a7300a229747f78a87041a1dac006407d95b6291412f8acd06be2b6c522825f159a00340288a5d233e2a1c3b581ec801b014452e82dd001a2b6c03e8add09ca06ca03ec2dd001a2b6c6248acd266e014452e812b00fa2b64683841f103621bc6688a8703a60d1404f825d017a0614127cab71ffa4dc20c2c3bb06da01a4146407d801a2b6c4c682dc801b003456e838500fa2adc0c2822715b106160288a5d001a0b9203ec05114ba003456e8a45061611bc5668b9719262b62006ca4505ba4cdc0068ab700fa1464111881d104a2a1c3cc8f9b0f0a3f1490187db00620c541268a9880fb003455b8a45061601f45668b9715b24cdc20d8ac3089e21cc3ea881d227e00c428b86a5054e121c127400d8a220b74522830b00fa2b345cb8ad9001a171c1a984190836061433443538a220b74522830f243e4cdc28c881d0f3246341a9407d8a2201f456c8457150e058416e83e30775115e522820b10e621bc7cd83d9188a171c22b407d88de2adc19482dd148a01f443787390c16468a237c2dd00a22974187833b06b20f8e0cd835385822a6216eca4500a229745398353156e0b7456e846f159a087c1688a870c4a2b6216ec353156e29cc16e8adb266e2914194846f159a34142f682d1054e1e5c3cc8ad910de207489f87390a32145c352860b0832121c1f1446f86a62adc539836114e60b743958ada86a7))) (q (q (ReplayFast.packedGroup 6 0x16b65358821155d168e2f68821149507fe51b81ff14d11686574914514f516665b991451669162e24391c08ac3123c59e42d9866e0afc96882d921ed156667d8af48aa34d7c5954541a57601aa25aca490bda29da255ca4d011629ea242ca7b089b088457340fd811a009609484e7090a113430c80fd07be0092254c2fb05fe2e7a249c10d01d50f0e18d83c2890b125429c403b8cae00ea007c493001d0dfe196837e89030c64377445989a61562226c129260d1116181862084cf099c2d1437182560dc2011d1ad0045098e16082628877010400644318616191a041c7490105080e17e8202884b0c9c3744415893e18a203ac31500e9104e1928329064e2d0a201c32506522a3a1f7c04114e10f7626882ff01390e0617f82fd1649035e27a88730f4a207467e915724da313428b86a50c1603a405480d686c7126c1b1437981a6426a1b6c30b084a20721b1c43f0a0a10c42da9079261a0f2c1bc840b0a6a3e321abc5d1261d061e020818715690d3e5778d231689075e5338a8503ae2a3a14bc21f14f10a4e25291450bb612ac1f74241866614dc65241fb811629b20ebc4f3094906c617d91be834b1ec45564187957a129453641838cda11820bfc49508261a7209cc02b02c1031e5688ad50c1a2a1205dca790f6229aa05ac6db0de61202035c04124a5009600f8024808314441b1804100d602d4187833906b2074c1e1851d02b502d605a8017008102d61b1806b016a0c3c96840b586c60104035851102fe02f40ad80bb016a14140cc830f06720d640e982c10c4604e40c180c718e20a4c2a38551090a17fc7f9809e83070104288815b0c6618b401241398672074c1878fd1141a07dc04a8139030649240c3417f80d6010428283630a220664187833906b2074c7f3836d0c660ce416086231ebe0692013c1d3004d03de5578fc5147901ae1b1876b06c6010413d83630082144403580f682d701b4120938a81ef0ce4187876103320a5c0ad406b8a0a02f412e931103c618cc3168151025610fc19c81d3061e12542b48645096a0f7202dd1c302b5010602081b10a2201ac02d815a80d718f400f8505092a10fc09484e71a0235fc30c856908b211740b58867082a15dc22686370806198202dc363061e06c419d8359058206c4020863d06c601041a98363008206c4288830f06760d640a8849500b601e403580f70c86158436f92dc81ef0c3c19d835901ee16c437581d702fe1b7c81382e903f505fe3258659082103de00f84950b3205fc07b866084ef123c565426994ca4e5c55841b186c61dac020c04100b7141400f805a814318348644077955a4e5c53040418a220664282827706c60c3c96880bf087e125400f834f02e241e441685a1014212a402080770daa09a2050c495061e4b44050921f0362470c68085dc869f01e40468b3306ad028624d830f05820d3c22285ad01410d5e2888a1f087618921a8c4cf0c1109de282801f00b6125421f83630ec20c3c288835706a2066414b815b04ee05c483c865d01fa1b5c1c082691be509de2888079011a37cc59985b7143e10ec13b4297892a10fc2c584e70b760a5c30c854084971834125405ba17e016a30cc70f24ad178e5308a51035229922d9cae514c6456457445af9472034c53e45a1a1ce1414208884510be18c22c3cae7083e2b52204c1c7035a3bea1e1d05b01360f0a0c1c5050812161a013c1950306009c17a42418b8e325a0c1c241032e060a2b9c19506d909a61e390fb04d1141e2839002898b2dbc9cb8c02819f10fc06780730953018489143dd8952188c23d40f9897604dc07c857287031414208840f21760f742d0873c83f74a9c0fd417f8bc6131207bc12b003e141430c864f0ad2283498681d701ee0e040bf45998cd21664262c5610ad21bda222c6df0b6616bc83c84c5088900fe3358e07007e3c6a085c10b1d39147698892868487151c87240f7861e0cec87180f70486147232ec14702b509de2bc82768c9b04b47f6464382b6051c99041a18a12068423d463d8a0a126c2da84310c6f199c334930d0c3e0fe2318c5c10c6d0f0e0fa83c30aff07ec2bf81f48c4b3bdc0d68e268c47130c33c82f4898f131c8f5429789ce125421f81290a0a14e42dd8ed90d9e0a5c22e8459230e04dc205858503f111162228679230e015a310c23301a64bfa304c41f0351161e2c3851e83af007c0eb45fd887e12548c945f5892a4c842a0c4950d821502206c3d9085a1032104c2091df10dee1bd83ca8be301144334587825a48ea1b1c363267d05fe0bf858686ab1c2c0e9835480cb01947f845538486154c0cf45eb857a18221b1c51102be470c1b145e5810a2a7a152c2390549177e2fd85e900ad11f6892847c8bbb4a942d6d10707a116ae37286f304dd168e00091e28b1b45d41d68a1b1e51157e0898f108abb16bc2d9805686c7340424a85bb06c614e22aac3450e29153e78d8e9d0226381a2a1c2b1056a2f521b1c31b025203dc07e8149028e0f9414b83630122479a2a0c43f0ad2102c1be93a683e712540f9453fa5864dca29dc2f925d114e621f93728977024425d42c9892a0b2229bc6a50b7514a60c582808a3b0d8c17a42ef86c60bba281c22314f9042e0858e7889df0434757402389da008a21ac43506ea0f3624e83cc89cb45cc0ac40c98192084225ec83102c1) (ReplayFast.packedGroup 6 0xa5486a40f781ee4aec20d455d903620744378f9b19ee29ac8a28aae8a931abc434444f955a082c53f441b802e003426784f30916145c40e8f9b05e615242d8841f001a133c24582f3089e106a2a4c4cf09e6005c006848b0a2e20747cd82f30b62005c00684cf09e6122c28b881b10de33dc17982c9002e003424584cf05e6113c2798151099e298c53085e305c20684529444f801a133c2798517103621bc67b83530593054452a40f7a57603dc254848b09e6133c28b881d1f360b242278a37228a292a227c799089e17b453c42c98952133c279848b0a2e206c4378cf701ee0b221ded0bf0d361692164c4cf0a2e20743cc85ad0b46188451b83bd14f10a3605e828d04b903de95d855d095203dc20f8ae50592292207bc4a909e6122c2678513103621bc67b881d0aba0c3c2a480f7099e2ab40d48a7e8a9312a42ae84f30916133c289881d061e161c0d085491492292c1708a3a8b0f13cc24584cf0a2620742c38bc1057e176c57281a91519176e7cd872903fa2a722c3ca49035228e22aed2e10aba12a424584f3099e145c40d881d10de33dc1a98aaf089e28f22aec4a921aa0cec1a984f30916133c289881b10de33dc24584f3147a2f0413e8a908a932f047e28a9e8953005c006449b89164b1a249cbb320762cfa1dfc2bd0d2a1a6493a83f10ace38ca1b6d145165d0bce19a89f485930db435840bb866227d2035c1db05e601d200bc06b22ce124c0f980bb09260b2424d8041002e0efc2a4812909ce470c1f785bb003e1864012803d081615a40008d9f01190efe2c384a90aba176c27983bf05622e1c255c22d15590efe268834d0fa61f543ec8f971f3620541df80090a3212ac5b545dd8842146a2edc58716de300c27a824e87df0ad41f7458786520c9c5b7455d98022db41b28c36895713d4212903b01d22ab4210817117ed1296193824e85930b2405d8ab48937177428882c902bd124e164933e84130bf426984f5064e082428b809d09261e8a23bcd2317b10fbe1588bd286f73e6c00442c9817e02ec56a806b0592005c05d847702a213cc020833900260dec1f740a78ec2029a1f7c4a507dd0dee2848419143e02f492d849b0822053c986837b0c5a1572252c7e525762b4a23bc01701762b42164c2c9017e02ec56a42c981760b2452d4475901600221dfcb3120762e1a18eca431a462a5a168cbd3231a2c42149caf11a462d1a05dc29300d602ec284825d105202f423a84770b8a45b20c3c72914ed05fe5ed8b0b0e522f7205dc29300d601040c380bb0832107c00b858714ee02f498884f305f61044556860b063902ee0c380bb02fe0b441168ae685a3010453d417f8176061c26784f30a3220943c2860902fe0bec11683bf04ff0ac4556417f830e02ec020822f14ed02ee0c3829300d605fc0209311017629ec5748ab10bb64cc205dd277099e13cc28c881d104a3e6c3c280bb077e45141588aae830f0104149806b002e061c20c841f0b0e2aec27980bd262205442088aad096a182c1979218830f061c0f99391030d07fe95d8160830f0a4c0ff8151030d07fe00b804100ce09fc16884f3095607fc57442d1894a2b941688a4a84ff28dc53c827f14f5061e55f84f3030d09fe279827e8c4328dc6918a688c130a4c2eed31100d5162e00f856885270a4c2888541817e057a149c0170526150420f8a608a830a4c00b8a650082133c2798519103a3e6c5308a4f265a4aec1168a568527005c149858722ee287a149c0170526010427a84cf0a3220747cd8ae70b4229ec11692bb157d0a4e26782928a6f4dd455e4459969208b459642d985b20ac43d8935925190b6659784a516a90a4e29b9020848f00040134075857a01d2104c2fd041211648d48797022a1902104cf9105fa116408d91a883af03b41968378802f005c03541a18576011a06bc3090bb61c142f6808b0f2e1e748fc84630f6e091a014c2b3005101ae06b8a850342134406b806b03ae08240a882c90525082695d934c8343068406b83ef04422b420d0c0d700d6484c56a81a101ae01ac104848f059205441b18b60841314dc9c641a180d6484c06b8ad5066601ac06b876b0a2210fc1b184951582123c9c690c90d4a056c32193211cca068410441d7817e075a149d2bb2675075e95d8c3681af01ac267854103ae106420f829303be035c5728a8b0482097c431886b14923e5c40a82d90837054453040d78526075c20c8541099e01ac20d8a8d04be45149098a391f362a3c06b815114a1106e14981df03ae10642a084cf00d6106c9098ae90b42097c431886b149a3e5c40a82d9090b0544532441b8526075c20d8541066612141b18ac8890b13cc8a2886310de14dc39b42d989ea0cc40a281430a2e02a4074858a8527075c20f841b008229bc1b18a7683ff133c14941d783fe01042a0806b017e075a0ffc1ff0a8201ac16c8041017e12122d8c15126590b6602084cf09e606a428c881d1f360906572914514ed07fe020854100d607fc90981d783ae2a320ffc06b017e09040ff4277891e30ba120c24106c609da120c4cf048107fe035854105b2146c40e8f9b0ed602fc02084cf0b424e343528151008202fc28d881d1f36168427985a303fe0b0434d92f88b47146c40e87990b450b662a0804100d602fc28d881d1f36206c7cb876b26fa1684996903b05b2)) (q (ReplayFast.packedGroup 6 0x13c424580f78a2e20747cd853681b3008c02490dd0187054400d8017001a149426784f10916145c40e8f9b265a484c95880f68093008c00d84cf002e003406184f10916145c40e87991f3618848a285ed01b2292a011c01b099e005c024802302ba06c40068aa309e2122c07893970a2e295c40d881d103e1efc7cd879503aa2aec0518abd1abe0b1416382b3024606b414041d5899e122c5519397205e295a0dac32b0a5106c6024802302ba4cfa041c3150e161d2434a8c990bf2179c041415d8036005c0ae8151099e003424584f10a2e206c7cb8105036248049a741b1817629540788755058205fe1598e9c82bb006c90580170036484c86a84cf001a122c2788517103e1e5440e8f9b10361efc0ae80f10eaa327435282b3050e048c0da82c1007a3c7a0aeca3d155e1ca455640238092006c26780170046030c00684f10916145c40d881d0f7e3e6c5518a93272e295c0ae832b210a2a020aec0f107121a940518c9d157a1d4496d8aba8187003451f82a1152501de3a493228047012400d80c30952057401181510916133c94f8077099e13c42458517103a3e6c0bf8a5325b6298a0bfc48b09e2133c4fa9397058a2e5c557415d8036421486a40c38092006c00b80c3001a133c0a8848b09e2145c40d8f97067a04149a780bb0eaa295489780f10b51030e00b801b0092003406180d9a1aa143c0b940c3899e122c2788517103a3e6c3cc881b0f7e435428792130186463436e8a39147a1a9407880d881872a7c54e87291475012600d870b0a22012411c80c303422184257812902b9030e024865b01864cfa06fcf9b0f3246f2061c049062a006c15d84a9242e05fc061867d02a21494267848b09e2145c40e8f9b01ee298488d8a6281870d0c3858315047204a417a81d5230e0aec06f80c30b1e00dc034900e82ff006c02484a902fe1d3c34f81ae82ff006c18a82bb242e133c24584f10a2e207411c80f724464ccc51a40f789e2133c4fa80bb058a2a345cb8a8a8093006c02480f702fe12a42788a9321ba324455d82e100462af20bfc31b006103de267801708360034278848b0a2e20743cc817e8093006c00b804901ee003427881b104d24afc8ea875115260efc55e4269801a0a9c18d8165099e0bbc35f8269227a1d441a7c61d0c2e11e207bc01b099e12a4278848b0a2e20743cc8f9b08360d3c95f80f723a90d3e278848b0a2e20743cc834f05de02ec8c68afe8837006c209d22321a901262678017009206c40068a810176021c52b43bf85c22aea177cb4501762ea2134c4cf09e2122c28b881d1f3609a405d8bbf05c22ef2134cb5d25b62d7a0d8d0990035012600d84cf002e012400684f10916145c40e8799244605fe51f8d23152503de3a8817f231a2c5c96d8b188093133c00684f10916145c40f8795103a1e640248a351a46294a024c0bb0b5e126a018c75525a1009e20980848037106c0188049099e005c013801b001a13c42458517104a1e1453d81b11561027e245809c8037133c04f80f7001a122c134801b077d03de1118a8e813f027c2a184cf001a13c4245809d05f22a82013c017009200c420d8027045229ea013c65b001a133c278848b0a2e206c7cb9379103a3e6c07b8a6515420be41778ae9004e0efe1178ae6804f17cc01342efa5b61c741778ae681ef003426784f10916145c41287851542100c042409f86462ac203ac239068204ac04f81d5062a461c1df403181ee012426780750952122c3bb8cdd0d5e00c432d855d14d646dc25540318452133c2458cdd104a1e1451b82b9006103ee34a80fb223108de11b83ba83c71d748ce407581ee012419484cf002e12f403a800d09160bcc3bb8cdd21921abc40d860b10de46d422781e314a91176874845c80eb12f438480f70092005c8da807502522184111822f151501d6006848b0e12088c11782b9038a01d4582451385fe2e5c0d2436186c2350a25ec0f700920ca427984cf002e003424587770d5e144c25e8aae8a270034267848b05e6088c2898a63151a04ac0ed4513899e0ca427984bd85fe0d9e15c809c85df171c01340f780920d2c00b851101ee0bbc1b384bd045e2a721b3c22914d10bbe19484f3099e0ad417c809d05b7122c00640f78092133c00b800d0916337441287850d1a20747cd87770d561a9c19485e5112e0bfc055871b0b9a175c230404981ee012455f40fb9af60af42df8ffb05b5012607d804901ee051e536822b157503ee20d8049002e03dc0068c1f099e122c28b881d1f3600ac29b40f594da17b451f4049899e005c07b800d05e6122c60f841b01ea133c52b8abb083e144c40d886f19ee012207ac017001a133c179848b14ae051c549801b15020ccc65486a50d5e2a8c15e8239068238cc06f80fb01ea159c24182ee828f133c1798a57016f1004024c0871545009e0e98341063604a47de81f7141a024401382f5042202dc02440879a02139c0438147017202cc24183672251106e07b933e87db1a541f640f781ee106c00b800d091613c42678517103a3e6c95d85a08837133c00b841b001a122c2d68ae70b62161a294c2b30a5116c627882e10b4916b61a9815104d1161e55081510b0d106e2678017149a0034358881d1f36106c57387290b4b4aec57445878916299413480bb03422a3a20dca4d0d6220743cc8d231542) (q (ReplayFast.packedGroup 6 0x2f92033c0ad0cb602b40158173014603ec0b980ad0056006c00b800d02ba20744128f9b0f0a037c0338ad309a24c3a033d28102f6171c033850f02520c6c1aa8fbd047e02520bdc17b17ce089c5d5417b810a0c9454240dfa502057440e8f9b1832021c06f417381f643720aed34b02c504260b9802a81f7426401540eba42600aa06fcc1700122e3a056c0ad267d031e3a8817a815b104c015c24f0056006c00b800d154e027624584f3065e1abc13384a7195100ae01580ad013a1c2406f84ed063e12a407580c700ea03ea063c02b013a02b400d80df095203ac1a08109152e122c27684f30d1a0be415a87d70fb249743ca8815018e182c65b86930832287c25c80bd09421172084c01b156903ae00d8ab502ba006c54b807f14b5037e0ec80ad013a1c24015801b01d604ac1a080df003604240f1c163063a2072075c1e307da033407584d315e2149c58a40eb83d20bcc0b180eb16b5078e0f184d315e22c5403f8b0c83c707a41798b5b0b062d1a0ecc0ad013a1c24015801b002e30542208b21065208242668b6917ca04ac1a080df863208e46bd82bd24d61a842df826d03de3fea056d2bb013b4d2c056801b0056005c006848b02c6206c40e886f1f3633dc06f82c7013a2ab460081e317e1027600d8163104a1e1440e8f9b09160274134801b02c6122c40e8f9b104a1e1404e800903c6021c5c7409d89e6305c61a832905fe1ddc04e93390d1a1a94153867d03b22f9a163c0df02a202b206fc017003600ac056800d02c6206c4378cf7103a3e6c24582c705c2037c5f881e317fd0b8661a8269845e306206fcf9b0f3204ac170820b0012078c58a826917762e3c11c8861062a000406f42e1982e2c8c1c0862f05c24ce45f38b9d0cfa03d2163c017003600ac0068163103621bc67b881d1f361e641638b1118022ffc64087dd188a082c0448b870b8e3f445d842c7803600ac00b80ad001a2b4c00d8163103a3e6c40d886f02562b441058009058e0c340fe8af903b62c0a18ec799063902b69a580ad0951078e194930f0c7e4322056c2f30036296a015c1e3005602b2133ccf701e215220f1d34b015a00ac0f1824f80362b520f1c1e3015a006c00b8343049e003424581630eee207435386ab0d5e3e6c133865b1801099e3bb86a50652432412284f300360bfc99c930f013a19f42b585b9054e07644d6846083b30c5c1a58129068208e46a180f5227649d4136856704ce07649ad424f8686006c00b824f09160bcc3bb86af0cb62d3a127c32909e630c45b482ff049e196c5fe43438652006c2548163104a1e143468be905fe0bbe15c834c85b31e1434641e38036078c60d80ad02a21dac0568311002e006c619848b16de131405d82bf24fa2f1a0f1c0ad0036005c00682f314b6054455a40ad803602b4084c4d3148502b616c801b002e02b40f18b21164e122c0b183290eee20943578785162202143ae8b0d236a04220f1c01700360b6405681e30916058c40e87991a4607145f591b504522e820f1cc33065213340f18be4815b0e040568b21164e13c4245832906cd02b61c08209015a058c40e88250f323e6c3c293691a4646fc1778c3716de2fac601930f0366079c5d042ef8916071615c81c483671a6c07a40ad93da30cc61884f3065218bc0568bfd05621ec412d925d02f21f4c2b585b910de3f7435486ad08c102b63178be50d3608245b480f517360fcc4378fdd0d4a0b84243848f036602b2170ccdd015620743cc8c2c85b3006c16c84d3269a4aec58a42d9a1aa006c16c8295156908de3838333271a1f3c35386ab046d0b662548163103a0b1e3cc801b06390b1613381d9005909a623b8b1483fb0af40fe41e9964e0bcc57841d581a648da0d8c233036906b607880ef1695061e27a81d682f71afc89e82bd069d042618c869519320af411c922a81eb0c540958341057a08e489d927504da461c34c826707e20d8206cc0f10c75008e34d8d528037133c00b8187002e006c01180d901ea05ec2678109014600340b1881d1f3608bc1204109802e006c01180d901ea05ec26781ad09e2058c40d881d1f2e3e6c9bc81b1247e1d240f4810922e24caa0d8c4cf0b32107c1ab82d91b6607520d6c1ad0e221d2408481b0835b06b43d8826907c636cc28984f516a109a610f8227174507a60428458835b30e41168ba482f740bc3a884cf228e05ec6de91710642061c26781ad02c627d440e8f9b03aa1ec41b641ad835a1ec45c4821f1765075659b821f0aa106c61af8085035a48fc5bf821f175906b65d2821f179503d6267801701ea061e3ec881502c6003207ac0170036008c06c80f5205e028c842800d09e206b4546902f001a028c2788187035b021c2894095812a02442b38554830f089c572416389e21b4a07bc1e902c503d6290802281b324fc0114049864a0212011c0230036005c02480d9001a122c07a923f099e003427880f681eb133c278848b0a2e20743cc80f482bb08e407184811b9103660248023003603649058151003612a424584f12426133c28b881d1f361e6425a841f0b4628dc0c38a7881b3006c02480230952482c06c412381e203bc52a40d9899e122c2788517103a3e6c996801b2426133c24584f10a2e20747cd89f5058a019c120871d018708ac53c40498046006c00b80490186036400680a3099e) (ReplayFast.packedGroup 6 0x2ed442e881c838b071426880fb14a202fc006848b02c64e5c40e8f9b21322ed40048d6316f1071607d819d814e2a32099caeb160e2e5457e40a1825208da04fd0dd006b00d453e809f014200d40e2802b014e0c345478a8b151a13440998a67008205440068a3902c6027440e81fd14fd04ce0538a8d09a20024184886b0f0620540a88a390266058c066819d00190716155809e832711c421e86d0814300d404f829514f9027e01a809f150101662888d6a806b00d404f81c500b2072499b8a931476006c0c98a9f0876058c40e87991f36028202ec3d9053901660e2850f006a027c0e48a69266e2a4c51d8059017e01740068a9f0d6220743cc8f9b07d507260a88a92838b00d404f8a93038a07240a8843b09162a8499b824b1539072604f803515264aec01a809f152607140a881dd094207241108a68839300ac2148b0f03922fb20eec035038a2a54247854b0a36206c4378aa104162a72085c10b022e044473841c582560b1c015419b9bd2381c0868de08143320490187db188a0224066867d0b8e077201ac035055602820b4c2c10eaa0d62050c0350a2205840e2902f06e500d601a809f02d2028400d80a789d2029a0b4c01b01420abc13440a182d2006c104933f221202840cd800d013a0b2c245801b06661344864860b221204ac6ad808d0a1a181c90e40a182d2082499f824d0666122c55e8abb09a20282165c65b17e908260b48abe83370b2c104416982a2066c006848b02d20cec13e933703670ccc0508a4883370b8400d416982a22932047c237001902065248a4b001228da01ac02b013e0b441708169006a11343508def25762e4a01ac4d305c20b6c0068ccb103a1e647cd819b15ce13c428683e1024a04ac574870506163204901871d011200d42e48377011a1b4421e90ef01020f5c3c3808e83372ba40048ae682d3066c19984d302d21a846f7800d0916432430692bb172105a619984f30e0e134c092800d05b643249c685170c1e184430686a70d5e20747cd81b3061602ac38d816908dd06ce5d381b3180d066e19984d3063246740cd90c90c1a1d8455d419b8a1a04ac38486d10886121c0cd842926c50c6619984d3001a0b6c86480c10c1a2b92170c12b046f2ccc04681718852003e007817081830ccc38381cd060e134c0928ccb21924e34055881b103a209430786af0bb2118c3cc8169046e030409942d182560b1e286842d081a0a9630f83d907f614d41b5837d208d0a4e24785dc849f0d2466385070d9603fc42c82a481bb1a6c22180dd0b561fba10cc4a1043107761b89268838b358c00d418f95f633dc57b40f5890e1bea04fc18f0036027c07a8a7d0e6608b453340f5844e063a04fc18f038a13441138a7d045a299c21d809f02c629fc40e872101e907160c782271519067634d9242831f063c1a581dd033a2b9454e807506e5067600d834b0a2206749408a9f15d217ac006848b0cb6071452541dd831e04ac0ee8ae5153a1c24556801b09d215bc573809d166600320eec24f155e006c0ee902f15d10776158812b09e60274006843b0a1249dc92e860b085a0f6426381dc84d31ccc1b9424f80360d2c288819c841310b4104419d900a05820c7c18f0a0613441a585eb001a058c40e8f9b267219f407a9252831f063c556818f0696027c21d8372831f40bc15c801b07c24e14127818f05fe134469b834d0fa61f543ec886f1f36205499c8163001a2ac40ce8cdd091e099e2398bae849f40bc127409f89e20c8c17f84d10562027a127c24f06460bfc26882b10f6234dc12d87d30fb2171c2b5886f102a2a3c279883f24ba3f7428c848f0c1616442dc866d0832198c34285b5109625dc1c2424f831e0c8c268801b05621ec41f08d3704b61f4c3ec886f102a067426887b10fb220540b1800d0faa006c1278a4d09c610c2127c4d10f621f6440a8163049b470c00642098a120f64241840e833b15ac26884f30e723f7428c866d0d0a213c41e821f0339063e5488209056229f426882ff251a1f4c43787d9102a058c006801707c210ec1918d3704b615ac10f8b85128213cc39c818f1fb908268178a9c840b1e6494a41ef9c424d141ce8e1483d3013c1c141e38776214434141d190e61e9410240d98d4a03620a7c0ef18a103461ef814e800f0c2c382823301a219fc12686810ee60a040e8800683b31d448a541d5861612da0c3c2fb22fd05ee9a983ab0e2505ce3a9916a82bb49b4084c0e908b5019e15b8066812b0ab4033c1d51a45006e0158095003648fc084401b80362b4c00d8067002e003407d8aa709a2058c41287850f622ad2084d33f01f700ac04a80ad867a028e3aa838a812b00ac2888059012a028c292815e812b005c006848b09e2019c00d8095015a2f4c5f48bd909a20bfc0b940ad801a2a9c55a853b0fb220540ae409580b2054400b800d0916019c015801b020a037c05687551d5e2a9c1568e9d0dc2115202cc0670056006c00b8059012a042400680fb0d4a1d2464e4109812a00ac02c850f0211025600d8017001a4d340f1405980b2025207dc48b09e203ec5e98b0d17b2134c17e817387de1af207dc2a116222c54078853b2322205a02cc51100b1037e07880ef169d02b65e98b47172a2fa204ac0670036005c9a680950916058c40e879905264e5c168409598622ff45908b69030e))))) (q (q (q (ReplayFast.packedGroup 6 0x21e43c280272576295a007c047001d0286050801a818f05c458f400f8036039454580c7001a0104547800f046e45dc0948a831472108428a40c7801e0514268807f018e2a020a2c04105e62a3a072c01b09ea0cc4072814f153a3344306887718a21ea440a8145015203bc00686ed05262a520a7c01b0a22053c0cc808e829f03940c2814f03271344179414f829e2b920c2c14f00fe4aec55d414f8c1a053a072c04115ce0394574823b0876088453d40eba4fe295a020c04101d505fe00d848b196e061425c817e81f7134427882f900360ad4245816320b6026c1ee881d019a0b343dd8f9b04a21c740ba87b8808303ec8178041003649940bd837282ff12841ad417b86e24994287812907f60f6427383490136021c1ff82890bf617a42ef845103e205fa07dc04121b903ae99f8041a5620104260801a8083010401a850f025603ec3858755017e05448ea86dd001a080435284f109160a8451e832b01e20e240c987c48083027c020800f017e09340064041813e03ec288817b0082003407584d1060a058c40e8f9b0e3a171c0ad809b09d634043aa833d0a1601f41ec86dd005e11f494b40eb80820034150848b09e2298c5468a4b01de0cc482d82b701d505ee90980bf001a05ec268825504ae293c1108a5084af134405d816308ea299a12aca6101762a2a0bdc75502f5001e1958006849b294c54f823b89a202ea10bd19f02b502be2da843706ea02ba00fc12b09c6186400f843f092a17d42b48644832720240c9417b817e00345318a8d066203bc65e87a70a1645c43e186dd155e1a941c44127824e05ea100ca7f040228e2104c30102ee0adc12b420189a6122c078809483bb0ad419283dc835f48c40d741b7885a0a92028c50d00a10676286819c8077192c01d409f848a027a028c68f00a10676095860682772a7c54e813b1529016e530805b14c5066e066909a81ef13d407b851682f708cc9168d7682db2af40538aae820f3aa47b484691e9d029e67b879f0a7500267cd8009155e1f7455640099626002455640598a9a147c10b404780b214440af80a7048a027c00d80590a22011c0ce815a819314440b640a7814e032205ec48b0143028400640a7814e09142c4809e814f006c288805902be041c05e80a702f60034245819b15ca13449cb865b1559066e05e817b001a122c0838245013e066c26882f302c64e5c40e8f9b0012196c9588b8a833702f40bd800d0916041c053865b1ab6061428d881b1f2e0954557418588422b220bdd1c30179041e02c8a61017a029c02c810709a2470c0068163103a3e6c0048a4e820f016453140a78036029c064c05921b902f686a80598036091404f80bd04f6016205ec01b019202f207bd285103903769a9817b075612242b240c18de606da05ec01b01ee04ac11b8245013e097405e92650d360d1428880dd062e0544071865b1ab644243b880c1011a19d483782730a8e15e48228f5f030903761ec812b046e143412e80bd09c61a6c1a28161061a0b041ac80dd03ba041c060819b082e4034137826d011a151498b40dd847603720eec30d068a04ac11c87790fc609b493a82c481ef091404f85112576097428690a102c21b241fa83ed01ed07361cd8f52833b074c1e1419b8a1a21920c2c40923f9042e085819a82ff47b42d341219d4e11b47a440c9848a467c04f40c185d20322056cbf31bcd027e0bf848b013e003c01a80ad01820cdc0ee87b48183122c07783310176129c66086a5197a1ea443b84d309a2006c05384550b6609a4589809d165102b600d809f006a003c0bf82c1061a119428880ad04720304133815b09d644241009251030a10145ef40c1a13208e400d80a70582122c18684650f6a196c0c281210d4a058c0ce938d0ab22072056c01b013e00d4007817f014e0b04245830d08ca144408280ad049a08243b5826704d207345768b2f01822d5a0e6c4d102c6205440e8705065602740788b3915ea33a40e6830919f608c416a42698ed60b04914426784fa0b8c980815a841309342688163103a3e6c245830d0412092c0048b391ac60b7457a424d96aa02745bb420996a602745ba41dd819a0cc42788465017603bc253861b19820a9c3528e3326ee403a0bfc00d006a05fc86a41c5846e005a0cecb7304962dda0bfc0a1002d04ce0448376824313442698af281d7033430d40c7a5762a3202dc4d10012108488b4019a35603aa007ca7d006a027c02d800f01f600640ce800d09a227d4190827c80b7144402d40378236045484d400f81f60064157830d1682134401b8b4309e6003c8e18b3f013a196c59d40378ed60b0405f80c7167e2cec08280f102fd006607d80a7038a294401b8133091e122c16080fb014e00dc00c830d001a2a3c0ee8267024207f451c41dd891e09543d2869b09c610c49258b0082670b0400c84d109ea145c9cb81dd177204cc179843a83bb207440d82c1061a0cdc11c81fd21ee2c2200cc4f5179a2f3c58383350032134c4fa881b179614642109177178500de07d819d006e122c126403789a24e5c27a84d10a2e206c7cb8a8f066a32a493686a501d200dc53f40199f2e09545db83370031003e57584e303ba058c28b8519167e158420c800e83bb13cc40d881d1f2e07f42188493013a2cea0e2c511038a056a099c4d109ea4e5c28b813316f2) (ReplayFast.packedGroup 6 0x171c2f7806d012d01662ba8e74809b1c343878056808f0ae41598aa280831d4c062402d8ea600b401ac3471f1500b625991628057070c0f281e71c81009e30c858a80370024562401989fe132a007cae10013011c0078041001200ac8cf8026802f28340164009802e0134279803500321c440048041153a00ac00d8a690ba604ec0998c74809b002402d401b8876122c04e40198012024c54f4017803228ec004c04d0012024c00b801b00b213cc245843b001a134c8c687990f4220744368519188a10642e384c903890166245848f001a05c4564404d8012006c00c848b091e00340b88a40802f0024049801b002e0134020848b091e003409a8aca809b010413b848b02e2003200bc01b00320104245848f018e0032004c01709e6016400b84f30126006404c84d1060a145c40e8f9b0e3619f4004800d003610fc271849524424e9c02780e7025a08da004c093009a005c04c84d1060a13cc28b881d103621bc055800f006a00640208cf700560bcc576805d031e467c004405d825611942e3800f0672074c1878a0d051a0bd200bc093009a006404d84d300ba0a840068017087e125427181d5103a145c27a801f013d0176269800f0082302404a939701d209745bb404d80ba134c026809300ba134c00780810542003400b843f092a138c8c981d52096027a04ec00f08760c3c1068cca809b13cc02640818606134c02082a101a6003407b931116ed017601a809d060a024c04d80ab00ba13442798517103a3e6c00c800f008214440408217005501762e38019001e144402e801a813b024c04c409b80320104526405d941a017204cc0191495024e95d803480bb056c016c12b067e074c1878fd105ea0264049823f016215cc016405989a601364388516806b006499f4027a1aa0066020802b001e009c8cf805d0032011c01a8a690876016402640358032011c54e822d0069017600c804700b701045504059810e009a026c09d152100d60138019008e0722013c02709a200640238041005604a45508a5305e6023a013c511262600640238a9325762a7a00cc00f008200ac026919f008200ac0948237004e006415a800f001a13c4245803506521a3420083dd0fae1f643ca881500b22abc19f8a6315ca006415a817e80b30104015800f095a01362908018806b010401a8ae7003201040728ae8806b009c04f8041005612b400740278a4e006600780410056016c01380350032013402c8401059100d602c81ab00b5006600c804d09a2003c02d804100560bcc013c00d0c4e009a00cc04d00b20c4402d8019006a10040528aae80b7010401580bd00b20134020802b001e026c18280ab0b8e07b40a884d10b8e1c442798041005604a411b805d001a0bcc527805b14b1026e02c92bb15ca030c02680410056003c21d83db00021004557405980b2003c020809b0055016602c848b0141016602c8305009a02ac2888abb0ba629b421d80b702bd0166020802b00b2003c04dd19f21b90166020802b001e2af41ed8146809b026c02c8311009a1344020802b02a2299405780a5159606e4558409b8136016402684d1008200ac0948ab1011e010424593970909026e0268041005604a4573808f09a20104015800f02c6000440e837b14f501660208abe809b01042d28abe80030cfc18d812903a6115c82d809b03ea15fc000804d0c9a016204bc1d3067e115c1fb81d3067e115c7e48197048e0fe40fb4051a3ca2a8a01ac00f0c4e003400b80278a0a1032007c00f00a201040158027006a04ac05d8a3880a3003c020802b02a2025c2798027006a04ac5408403056a1a343ec8815038a00342458cb707ba10640288a8c812f009c0208a8e804f0104015800f0256023c00780410056025c0a89337019210b4013833309160aa48644097a67e0104015800f0256023c020802b001e03242258d7f012e134414b8abc812f003c28680c9008200ac0958035004e112c24581b7216e35fc275842d07b2058c41287850d1a29b455e80af060202ac04685c7033a025c1fe40c9808200ac013800f006a04ac0648151011e4cdc150848b03650326020802b004e0ccc00780350256032426982a1231a13343cb886f041608dc60e40c9819228fc1138a4881930104015800f0256023c1b9800f006a009c020802b01f6134404380c902d903ee24581630496209416c8aba81930104288821a804f003c01a8027008203240154027801e05440138041005635fc9034027804e0104015800f006a04ac11b8abf15ce0034072c0fb045a29ea013c027008200ac0078035019304ac52680bb8542023a013c02702a2003a013c00f006a02ec99b802681770104015800f02562ba455f808f001e00d402487d9102a01040158cb708320142013c041149a0b9455f400f804e294400790d4813f0104532400f82520104015808f004e0104532809f14a64df4007809d0916295405d8a6303ba06ac52b40bb808200ac402800e804f435401380bb02520104064808f005503260208a8d03262a3a05dc1290192011c013800f049a03948f280bb00fe134455e81ab155d0396020823b15d103260e2800c804f006c064800f801e009c0238a52804f01049be800f14c229445328cd110e63e6c1a88a5b004e298c268830503521064210821914b1009e007804126fa29845288a6519a2)) (q (ReplayFast.packedGroup 6 0x4c64007406789b205dc069929525de1e6c11887bd053e0824074867d01ea019a062c2bf0ed60cec2c4900f077a38ca021c02b02b602540628081015e1abc05c402b812a024c07e80ab0b12025c01580f7015e1364421402b8b12025c0698095024a0afc98c80fb001e05dc02184d925de39cc76682d3059a20bc36186b901ae00ac1b5809a81fb087404a40c582b6324410e80aa80770024007401183a60ce4187817503ee214c062803b25c600440b5900720c606f417a8553041d037e27b80b881a3003c07b8139008102e600f800c816f04ec0a1813f028a385a059c10901be2ff2027c04d097d010e0ef914d21e6440483b81810086079c71d401989ba0f6400c40439e3a06ec0e38ecb00863812013c01f004e013c20881490a5a14fa027c14d004f007c013804f0166120c1f2844709224dca027c0270a12034420b4027803e013c26d812b004d013e03d804f1f39022e04580b7022a046c73840b789de3a0a045cf1b1cf2043c74e402586364bf200fc01f02c200941b180fc804b007c0b0809d0172003c0458097025610fc11b8025092a464c04d80c70e1602dc26a82ce803f02e40a880930116025c06985fd015e08cc156801f017e0204197809b001e136409283050e0a480c130928304be1e5c2e38175012a118c187911c817307cc0ff408b811605cc04e8041017208b404a408b82c605cc05c808b24e204cc04a82210155058e0b68151017204ac049800f012a097c0b1416d8172022c127812b02d905ce05c808b049e04ac960921302db0274057800f012a08dc04d81c10f6103fe1138040811704ac11b808b017305b419d851d0156089413e80408117026c0b6833b01160aec9888cc701fe38cc0c880b921d9022e0578095056605b40a880930bda1e844369145001e022c055822102e5022e04080af065e05b40a880930bda1e5c18381250e0e4acc169808b02e73f2c020408b8bda1e743db808b060e17540f5817504c505c617d81c1069905b68e1816082c708dc04d414f820a2d3405641479d2a157c6ff414582860e647144143827604fc1d783971c3104fe1d983b1039901f63a9807c827707bc9a283b5073e3d2a09ac6011e1904b623384691d61040e081858d075a09e208fc4fb1f81042606f80ed16d1040e2c68103074e0e3c70c41039c1e0e6c796410189f2129204fc7250932137c21f81088083027c0208ae52272027c0808a6102aa211a044c3291bf901060808a61013e022408f87d50082081454e4041823e1f547cd8711013e01041208ad1025a10e45244041823e1f540808a61013e0c540208aad02a607f452440418202298404f80410113054c524404182062aec1918135023e1f547cd87990fa621bc04f810114c205e464085c7011207e40be84db04b2003467b804115cd04d618a811f0faa040c55d812d149207f413f412d820229840a9809e823f040c55d809f023e2b9c13581a4823f040c55d82ff06520bba081c10102662982080c101025a0034081807f1575040e096800d09f2040404f811f15ce1954352810304d62ab208fc12d001a047c5728101066a04d43098a48826b055c04f412d813e04b455d8145026a2ab4076832d025a2aec08f8ae50202027c26c80d30c76426c35284fb0caa2b9a09ac12d1576027c3b6812d1576027c08f8ae50202126436282bf02ae1bec1dc8a48825b027c27e8101064e04b455680850fa610fc2488d0b04d62b9a096c101023e2b9415a80ed04660c14382809f06ca46fc57387d302e6081c545411fa57604fc272809e82032a7408f8aad026a040409d8ae68203027c3928ae5025a040455d413b825a2aec04f817304462a2a09ac09f0e4a2b940968abb05fe003427c811f094a2ab2096c135025a2b9c19a84fb0582027c3b6813b028605160ab8a488287027c3928ae52136033434d849f04e2117c37d8701015a16141e0859d0b6d04ee07680ef155a0a2c006413581d204fc0968ae7066a13ec04f872515ca04d408281570f6a066c5244135825a2b9c19a84fb013e1c9457281571492426c066869b1f39047e09a8ae7013e1c94572811f0cb6292209ac26b013d04b60998a61013e1d6c0ab8a49027a2b94186813515160cc40968aad1d0e08e415d800d09f203bc84d80cd035d04b60998a61013e195435280ed025a1e9c3e18028826b0b5c04f413382aa027a096cd77017e003208fc09f00da00348f28aad057a0edc3d28f97232a0fcc53b4037806e127c75741098a66105202ec497085e0172004c761001103ee15b8096815b03ec056811d0236376207dcde31d2e046473640e581ca03de95d800e81cb03949098151013202bc04b84e7055a03b41828233065a020493690670f4a1e9c00687bb0f860a0407b80cd244219f40d1825281ef08cc076832d055a49b43d387c305021e943dd811f034e0942072c151013202bc04b80e501021b8c20086a501cf16ec00640e58eaa0022064c0af012e100404040c7813e003c2e8809a818b0c3c8d340c38ba2098205ec24318fd02ee00581e10fa9002600482f6816f002460240b18012109a057c009155502ae0048a8881430024211409f80122b7a04ec0091571026e0048ace8133002452f409780122a6a04ac00914e9024e0048a4681030024571406d866a13ec0f088730f4a33f40a186a50211017627d82e680b7) (ReplayFast.packedGroup 6 0x42088ce2b01723d5201ac74d0069043e27e85c50a55027e008853101fa027c05f80c11ef5027e70e8f511eba14b404f8f58821b0cfc0e9920e821313f424c9388820f041c090846b08ce3a82081c137005501ee3809221012a01ea07ece2f1c6202ec70e40fb8ea600d207bc0c7001903d63788cc4818b031429540a1a0a20282072c5bd01ca3c242368f1881cb11a409a40e3851e000206fc1570001010e0aa8000805300a4021403b808a00ea002c4db000902861c680a081bb0e341b740d7871a0e1a001c3a9000503461d2800281930ec400140c7891a000a060c3a1000502fe1cf800281770e7400140b98736000a05bc399000502be1cb8002815b0e5400140ab8726000a054c391000502961c78002813f0ed4001409d875e000a037c32d024d019e037806681370c9c84d4099a2e6027a02cc64b00b1025e3928000809b01342b640939cfe024c71e40958aee07a2047c0150c09008608d8020810f0e8c001401f803e051a040c491002101be0968ead08da3de2033cea31ea611ac7ad402380464a22025c4db000100ae025802b0159012e0568557021e044c6ee401f803e04749ae40498b3e003a021c56307aa000a018c41d000500ae08681150222377a00fce1f022a379200dc06f000500461e980b70005003e1e781030005002606e800280030024000865b0022003c0064011803e1504008400f815e000402180110036003c004802b0d4a00c404e82ff05622e6404c834d193a372c3ea87511f3601045f0809b1ac6025410f8635015500c622a8010805700240088001062e00ac19e816880570024000869b01c6372405780f10086004400d800f062e04a404e815f05fe0ac41a683490fa61efc1428231246a09cc06081bf2159004604080110012000405781510132470c8f2800c8023020400d800f013a0bfc00880af094a026401587d310de33dc05c402b8036003c04e87b1015d006e38880d1003608bc04e401189f6004200dc009106a0006000815f00360024015801f001a021c064402b8002027404b800900360c6c287802b015601243ea8f9b0fa60594007804b01364b6c020916903b200c4006404b82f60022018c7bf012e02bc11980f1036900ae842801b812a0004114809c8023037c04c400180120c4400892bb001e02940208097057e00c4040815101320c1400d80ab253a218c96d809b000208ac04a401b801204a4306811f18a2026c077808e800700ac559801b02aa4aec00180671529000e001804b14824a5400d8d2309ae0bc4613406780361db40258a410006019c0669203233a2b22033c01b09b61a6c16087b5093e488403c814e8007006c3cb8f970006019c054400381761e5c7cb800d017e000c55291c71595000e00d876d04921b1405f801b00061e5c7cb815d17c5000e3cb8f970036000c05d800d00cf35dc1db80668177006c054c15514b1019e552826b1595000e00d876d01762a9400d80670096290418187a110da1e6c3de80bf018e111433e8003015205545b28b611abe2d9a054c01b0f361ef40258a41088a19f4001914906060ab411987970f7e3e5c3c1812501da0cb48e3820705020b540a08bc50312072c05483390421031e23f801a8177006c36283c480cf0a3c00d404b803600ac0ab8ab28057042400d804b00562b2a025c2df00cd00ae072802b003629bc05d8a59018e2b042e1804b148102ee0158a6f01ca006c07b8a4104be2b0436c821f1505012e00d8a590e5a02ec54a80d708ca012a072c0e5159102ee17c8083003500ae072801b15920bfc015862f148203ec041c329010a1f4c43782b509f601fc67e80f5084900ae54a822f0082006c1a5802b010603dc2f58a4101ca2b2400d80bb154900ae54a801b001a13dc07e8a59005604ac0728ac9011a22ac00b8aa510c204261118a8281fb1cb406b801a81f7054c52c40f782a6006a072c0e50035005e158832905fe18ac0bc82030112005c92e404b8036138418b8129011a003427e80e3092210fc02540f581d21a9422d800c818f0ca4063817081cb44e40518fa281af2b2c00682b9066a32f47cb87d30ef62b243928a94818f0a9c8a2821f030e218c552929d1505031625893aa81471c4431c80a301a102c615b82b317a1028e3ae84df0ced024e1f483e71cf5020e24c829080eb396c7498e9901623a52033c67306262a0a01dcbd7070500ae0a98a4080530f2c03c401181ca00260b08011001200ac0ad80930076025c0148081008202bc05c827b01561834160873b10e64aec8ca800e805309ec05582c1067602bc2878083017e0a2436e800f001a1a9407882b3031600a474687c11fee1e648ee9203023201bc77684a1003500ee0ad8011001202bc04982450076034c156823309b24a5497787970f7e007c00680f10f26019c0d3828680cf1a9435780810eaa3272008c009015e00ac0ad80930c72034426c8161067609f404b80fb04664a54977879700221efc055828303621a9407480f125b2003200bc66d0b721ab4237400982c200ac0ad809324460afc1a980810082037c004800f00ce21cc66880ab0342025c06982610b8e005c06340678f32465494a80968013056c015835300ea0022015c095005608ac020404386420c8c197809d01460202015c16102b6024c19d802b0d4a010c0628097057e1dac04a80fb00ce))) (q (q (ReplayFast.packedGroup 6 0x14471a40db806201a486c40ad80ea38d2052c4490031025604a80c701cd025604a80791c5902567ab80e1015a045c79f80951d01024e04980a51c3a02bc71340a5819202fc7a840939ed638bc05c8f5880db3a7c0528eaa809f014403685750cae013c03190970bfd01b60288075013a17c403640218042024a067c0890096033a04ec09d01b5038678c86f11f050276072809d01c1039607280af010e3cb2072c0e51e65000e0018f5c815702ac0548f7a81db02ec7a140e581523d2a070c0db0176000c79440db81b63cc479580b71e75036e06d8f4901563d9206dc0a501a23d4a000c3cd000100ee01d8000818b031400040d781ea0002002c0050001027e04f800080f701ec00040cb8212000200cc019000102ce2c08000816344e4000405d80ba000204cc099000101f603e8000814f0c4c00040a38bee0002050c6150001026e3018000812f114c0004091998a0002046d1330001022627e8000810b1274000408389fe0002040c769000101fe219800080d310ac00040638ebe000202fc76d000101462988000809f148c000404989c20002018c4dd000100ae2c98030804b014455f400980021384094815303a60c6c06f8009010200ac86080892726416c01284bb00920cfc22b8197047e013c17a84c31d92032c14c806300be2832031c00109460232024c001033e0b0c0828547020614b4024849d0705017e2ba857b0df900ae000805f01be00240ca82c300c601a40a9849f005601fa02fc0010012018c03480df032a0b0c18d81532726017c01540818002002406f831b02a613840419393004a0a8c040819500d20b0c24c802a8103000425d80f9088e067c087859f0a5a0202041c0010012020c03484148107036c25d807f86360384041402ba16600aa01ec42f00010026000807f09fa00a401e843f001214c408a4009800201fc27e80291f5210fc004809109c204a42ad840b0b820852032d1db0a9e047429e4009800201fc0488029007a00240a9808500ca14e2042c00109fa00ac01f92250a62111c08a407f8002054c004810501be00340488029007a0c6c094802b012e026c03f91e5076e0cd47cb87d315460214548407f81362a8403f8abe813729545328a57014e294a04bc00101f642741aa40918012037c16140758a5e000202fc52f021500f6014800901be02c4000800901be0c6c0a984e1058601e48e890c1085e017c8e0800d01ca048c01e807480e3041c324804080b7124400040598a5a000201ad1730001002600091730636022482d81d3067e002495480590425002600084e101120094004810d00e100260448009220e000418d81d302a64e4c82d8091006a07da016c02d001500a624f800080130004014852d07a20022014c001093e00a201ac33f03a6099402d8213042200d473a84070afa003a044c0e10002037c18d81532166020a036c0010a5e01b2041c1d3224e3ef2036c0010022106404f406b886a0002029c061016900de71a8f7501723d8201ad0411f0e07d2018c0a101ad00b60188040802f0cbc39a400b805a2b540058a5b002e13e42f0800c802f00d454b8001002e2ad40168ad5027a2b4c32a875b01be290c0058a5b058209ac2f08275154e02cc74e832d006d00b601a8a97012e2b4c0168aa7002e2ad4000800b14b6037c52191e500da0032016c035152e005c55a80df1486002c0988a5a802f00d454b8017012e2b4a00bc00b14b600b427d8053148622cc0358017154d01ae01680531486002c52d8035152e0af4041919500d60744542408380a6290c0058a5b005a00d454b82bd14e24cf494e83f2805b000456a826b15aa2a9c0298a43024e010401a8a970016296c00080970bc22b4c006822d09f203cc538822706fe026c54282a7019a454401640538016296c000805315aa09ac0808aa680a700d454b809715a6002c52d82ff06ca196c553403580a62b4c95d805315a6028c020800b14b62ad417c8089006a2b5427d8227084a03b454240358016296c55a805315a60224000826b0bc22a9c00680ff22622a14352803480a7002c52d800100a62b5413585e1154e003427c81d7148604ac0ab8ab480a70c140058a5b0002014c0418ab480a7002c52d800100a600340ab806d1485014e0058a5b09f60cd400080ef06f2055c521400b80162a9c029812115a9014e000815500a62ad4051875f264601041168a7081132ad415a80f080a700040aa8ab502a6290c15c8ad309b218bc19482fd116600040bc8653040615ac066867d1f3a003427b835d011216e42c88182801700040a98a4302aa2ad4459800b15aa014c56987b1002e1f5427b81e10019014e02980f1812e2a5a029c00102aa2ad40058ad500a62b4c000840101320032029c00b15aa0004317811a80170d24000812b025a29c40298ad300161f540f0811f01e20032096d02f045a0102095c001148604ac0a98a5a8257290c080c12b15a60bfc2f08101001904ae00082ed068e2a1407fc001043e29c43b180fe824f484c817829a81e304845538323056203c426c88b30c560dfc005825b02f2296c3e9856b069232743df86a5050a0a1c11a8127008217240c68460824f052c000412184d6000208fc7530001046e0a98a4281db03b4553807f001a000411e808315a904660a9800081630ae40584015802a411208ac47b0dae) (ReplayFast.packedGroup 5 0x46408281ad012e000c06380471d2d003e03b800e800f020c0028023014e2a0455e8a3f0bc2003408f81210166001c549869b00660d2464e811f007a01f4017801a806700140ac400781c6008c551832b06161c14000800b09ae01040198a57035a03ac27c806f21361e943d381cf1f361f0c003871e8067036464e400f81c60014007402381c608bc020401d8cfa1a9400e4007824a001a00dc0290035007601486fa800f0354003401980320cd41938abe8033295c1948a64802b02ac005400580be001404d8002800b017c015808300be02cc01e80290122010c025801501be02f4840843f00f6001434d92e4802b14040218015003200a402f80df003a019200cc02900be022a00ac0230052017c00c8015007d008e02f80df0492023a00ec083016601e400e83c70045006e00187008033017c04d4011805202d4062400f814e0dca001c0290036000c008809d008a01cc030800f01020062007c0290036000c008809d008a01cc0308019003600a400180110066003404e804500e6018436d800e8067006c014800300220274022807300c2014c06240038052006c0198051000604bc00c40338052006c20c809e803701e437886eb0dbe00a400c80931daa01fc02080c9012a002c01c801b006e37e471c85cf0ba2172c0b385970cda078a018c33500b900ae04d801980f200a401580190062044c07e40319c5e3dec0608f58805700ac00d8e2e805703dc04480650dbe422a00cc0191d5601a400c8eab007a0064755806700563acc05d8ea480570064755802b078e343c74f80311d5e02a4752403180320164755402b80323aac02c80191d5600f46f48eaf017e3a9200cc06b00323a7c6758ced00563a9405780a51d5d00ae04280908033006404380291d5d0066035803107c201b41b4841919d633b40388de900663a940158eb90b36020c86d83d9003215d484b8057009a19c475e8ebb0b2a15c4699909501b900ae02a806b07c200aa038c06b00da0f24048406d8832026c046406b813601ac6f480b91d4901ae04d84191d4a01b405b8d0f1d65019e02c8eae801f01c4033400180d200c405080a300d6036c819800f0d163e1c000406b815a01d4050909300d2028c05680110ca215dc2cd806b0b6d003e0508069006240cc7c3800e81931bd406b40bd8086041202dc05b019d02b60148090815707ec51f400381563d640018f2e815702ac0768f40811b3aac0688eb2807315d405e85b7011a00e2036c06d1d4900de06480e1015a02e405f80371ecd032607080ad1e9a0324088803780ea00da056c0e11c36388c05780ad02210386070805900a23d8405f8f7e81c3)) (q (ReplayFast.packedGroup 3 0x2c02080050046003c0318abd0ba200440288075005a013c00180371e2a19ec030803b21520082008c0e30002003c028807502de00b4008805b003d006e07188770f5221cc7cd800f000a001c011800100160104074926d14ae046451f80138e52018c55e400f81c6000400580050046003c55e84d5008217440258029000e025c015800301d2004c51f811914ae49b43d287a91f3621dc38b801d19f9004e07180290096025c00180050002002c0208023001e2af406180cd00f200fa007c04b005200140118001006a0264058800d002a004c72a8097018d001e0118029000a2afc09085e1023e003400780070092) (q (ReplayFast.packedGroup 2 0x34c00a81db152500460718001001600140118009023228fc00780411f36004a004c0e3000a30fc0008003001a003c003872d0046002c0208a57003205640128cbd01de018c3d282eb1f362a0429b81db0011000e21f8011003600140038023000600c438c8a570196009c3528aa30c16005a001c0e30002) (ReplayFast.packedGroup 1 0x1c6000c006800f000a001c01180010016010461f8009023228fc008887323a633dc5408aa300c62af42e880c318ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31248 : (runProg 6 (evenMask 217) (s31248,get4 s31248 0) p31248).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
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
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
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
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h20 h24 h64 h72 h76 h80 h99 h103 h106 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s31248 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3689,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1154 24),Z4618,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1976,Z5678,Z1976,Z1976⟩,⟨Z2782,Z6832,Z2782,Z2782⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z3979 u8 8) u72 72),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1381,(R (R Z4815 u8 8) u72 72),Z1381,Z1381⟩,⟨(R Z2239 u99 99),Z6038,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z2964,Z7276,Z2964,Z2964⟩⟩,⟨⟨(R Z559 u76 76),Z4183,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1505 29),Z5105,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2411 109),Z6382,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u124 Z3104 124),(R Z7629 u64 64),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R Z930 u84 84),Z4418,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u106 Z1758 106),Z5439,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2556 113),(R Z6584 u99 99),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3333,(R Z7831 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3762,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1205 24),Z4706,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2047,Z5748,Z2047,Z2047⟩,⟨Z2820,Z6857,Z2820,Z2820⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4003 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1410,(R (R Z4837 u8 8) u72 72),Z1410,Z1410⟩,⟨(R u124 (R u106 Z2282 106) 124),Z6132,(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨(R u106 Z2991 106),(R Z7362 u99 99),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4216,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1553,Z5159,Z1553,Z1553⟩,⟨(R u80 Z2470 80),Z6424,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3195,Z7725,Z3195,Z3195⟩⟩,⟨⟨Z988,Z4467,Z988,Z988⟩,⟨Z1828,Z5480,Z1828,Z1828⟩,⟨(R u113 Z2612 113),Z6632,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3816,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1293 93),(R (R Z4758 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5958,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u24 Z2847 24),Z6948,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4031 u8 8) u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u124 Z1452 124),(R (R Z4859 u8 8) u72 72),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2322 109),Z6214,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3033 124),Z7493,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z745 u16 16),Z4317,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1591 93),Z5233,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2502 49),Z6508,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3259,(R Z7753 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u20 Z1005 20),Z4519,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1860,Z5545,Z1860,Z1860⟩,⟨(R u113 Z2719 113),(R Z6672 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3868,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1347,(R (R Z4780 u8 8) u72 72),Z1347,Z1347⟩,⟨(R u106 Z2187 106),Z6002,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z2888 u88 88),(R Z7127 u64 64),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u106 Z503 106),Z4132,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u93 Z1489 93),(R (R Z4896 u8 8) u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2359 109),Z6274,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u124 Z3088 124),(R Z7545 u64 64),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4356,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5268,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2521 113),Z6548,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u124 Z3303 124),(R (R Z7790 u64 64) u99 99),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨(R u24 Z1096 24),Z4568,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1924,Z5613,Z1924,Z1924⟩,⟨Z2763,(R Z6763 u64 64),Z2763,Z2763⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3719,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1167,Z4678,Z1167,Z1167⟩,⟨(R u103 Z2019 103),Z5707,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2786,(R Z6839 u99 99),Z2786,Z2786⟩⟩,⟨⟨Z247,(R (R Z3984 u8 8) u72 72),Z247,Z247⟩,⟨Z1385,(R (R Z4821 u8 8) u72 72),Z1385,Z1385⟩,⟨Z2247,Z6062,Z2247,Z2247⟩,⟨(R u124 (R u106 Z2975 106) 124),Z7318,(R u124 (R u106 Z2975 106) 124),(R u124 (R u106 Z2975 106) 124)⟩⟩,⟨⟨(R Z563 u76 76),Z4188,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1509 29),Z5114,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2421 109),(R Z6397 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7698 u99 99),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z936,Z4428,Z936,Z936⟩,⟨Z1789,Z5448,Z1789,Z1789⟩,⟨Z2575,Z6602,Z2575,Z2575⟩,⟨Z3375,Z7846,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3767,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 (R u20 Z1212 20) 24),Z4717,(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨(R u103 Z2057 103),Z5775,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u103 Z2827 103),Z6863,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z300,(R (R Z4008 u8 8) u72 72),Z300,Z300⟩,⟨Z1414,(R (R Z4843 u8 8) u72 72),Z1414,Z1414⟩,⟨(R u45 Z2300 45),Z6150,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3012,Z7375,Z3012,Z3012⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4231,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1557 29),Z5192,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u80 Z2477 80),Z6432,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3208,(R Z7733 u99 99),Z3208,Z3208⟩⟩,⟨⟨(R u20 Z993 20),Z4475,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1832,Z5510,Z1832,Z1832⟩,⟨Z2628,Z6644,Z2628,Z2628⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1321,(R (R Z4764 u8 8) u72 72),Z1321,Z1321⟩,⟨(R u106 Z2164 106),Z5974,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u24 Z2859 24),(R Z6991 u64 64),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4036 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1471 29),(R (R Z4866 u8 8) u72 72),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2326 109),(R Z6232 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3043,Z7516,Z3043,Z3043⟩⟩,⟨⟨(R u80 Z756 80),Z4322,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1595 93),Z5243,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2507 113),Z6516,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u124 Z3291 124),(R Z7769 u99 99),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u20 Z1009 20),Z4532,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1864,Z5573,Z1864,Z1864⟩,⟨Z2736,Z6690,Z2736,Z2736⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3877,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1353,(R (R Z4800 u8 8) u72 72),Z1353,Z1353⟩,⟨Z2198,Z6010,Z2198,Z2198⟩,⟨(R Z2892 u88 88),(R Z7169 u64 64),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z512,Z4146,Z512,Z512⟩,⟨(R u93 Z1493 93),(R (R Z4903 u8 8) u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2363 109),(R Z6289 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u124 Z3092 124),(R Z7560 u64 64),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4366,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1712,Z5279,Z1712,Z1712⟩,⟨(R u49 Z2525 49),Z6560,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u124 Z3307 124),Z7801,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨Z1114,Z4584,Z1114,Z1114⟩,⟨Z1943,Z5623,Z1943,Z1943⟩,⟨Z2770,(R Z6778 u64 64),Z2770,Z2770⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3735,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1195 u88 88),Z4687,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 (R Z2026 u99 99) 103),Z5715,(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨Z2805,Z6846,Z2805,Z2805⟩⟩,⟨⟨Z281,(R (R Z3994 u8 8) u72 72),Z281,Z281⟩,⟨Z1394,(R (R Z4826 u8 8) u72 72),Z1394,Z1394⟩,⟨(R u106 Z2269 106),Z6076,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u124 Z2983 124),(R Z7331 u64 64),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u12 Z573 12),Z4199,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1529 93),Z5129,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2435,Z6408,Z2435,Z2435⟩,⟨Z3158,Z7705,Z3158,Z3158⟩⟩,⟨⟨Z954,Z4448,Z954,Z954⟩,⟨Z1820,Z5460,Z1820,Z1820⟩,⟨(R u49 Z2586 49),Z6610,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3793,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1254,Z4731,Z1254,Z1254⟩,⟨(R u103 Z2062 103),Z5805,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2831,(R Z6873 u64 64),Z2831,Z2831⟩⟩,⟨⟨Z340,(R (R Z4012 u8 8) u72 72),Z340,Z340⟩,⟨(R u12 Z1419 12),(R (R Z4848 u8 8) u72 72),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2314 109),Z6178,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3021 u60 60),Z7386,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z671,Z4240,Z671,Z671⟩,⟨(R u29 Z1567 29),Z5213,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u80 Z2481 80),(R Z6445 u64 64),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3229,Z7741,Z3229,Z3229⟩⟩,⟨⟨(R u20 Z997 20),Z4494,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1836,Z5523,Z1836,Z1836⟩,⟨(R u124 Z2665 124),(R Z6652 u64 64),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3847,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1328,(R (R Z4770 u8 8) u72 72),Z1328,Z1328⟩,⟨(R u106 Z2177 106),Z5986,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2871,(R Z7015 u64 64),Z2871,Z2871⟩⟩,⟨⟨Z465,(R (R Z4046 u8 8) u72 72),Z465,Z465⟩,⟨(R u29 Z1476 29),(R (R Z4872 u8 8) u72 72),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2332 45),Z6250,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3080 124),Z7523,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u80 Z806 80),Z4332,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u80 Z1642 80),Z5252,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2511 113),(R Z6532 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u124 Z3295 124),(R (R Z7775 u64 64) u99 99),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u29 Z1057 29),Z4546,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1868 u99 99),Z5587,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨Z2748,(R Z6708 u64 64),Z2748,Z2748⟩,Z3613⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3881,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1357,(R (R Z4804 u8 8) u72 72),Z1357,Z1357⟩,⟨Z2212,Z6018,Z2212,Z2212⟩,⟨(R u113 Z2927 113),(R Z7187 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z522 12),Z4152,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1497 93),Z5064,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2383 45),Z6352,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u124 Z3096 124),(R Z7587 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4374,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1736 u42 42),Z5302,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2530 49),(R Z6568 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3314,(R Z7807 u64 64),Z3314,Z3314⟩⟩,⟨⟨Z1139,Z4600,Z1139,Z1139⟩,⟨Z1957,Z5654,Z1957,Z1957⟩,⟨Z2774,(R Z6805 u64 64),Z2774,Z2774⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1199 u88 88),Z4693,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2030,Z5723,Z2030,Z2030⟩,⟨(R u103 Z2816 103),(R Z6850 u99 99),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z292,(R (R Z3998 u8 8) u72 72),Z292,Z292⟩,⟨Z1406,(R (R Z4832 u8 8) u72 72),Z1406,Z1406⟩,⟨(R u124 Z2274 124),(R Z6098 u64 64),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z2987 124),Z7347,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u12 Z580 12),Z4208,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1533 93),Z5146,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6416 u99 99),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3180 u64 64),Z7716,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z981,Z4462,Z981,Z981⟩,⟨Z1824,Z5471,Z1824,Z1824⟩,⟨(R u49 Z2591 49),Z6624,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3810,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1281 93),(R (R Z4754 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2073,Z5858,Z2073,Z2073⟩,⟨Z2840,(R Z6882 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4026 u8 8) u72 72),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u20 (R u12 Z1430 12) 20),(R (R Z4854 u8 8) u72 72),(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨(R u109 Z2318 109),Z6204,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3029 124),(R Z7394 u64 64),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u80 Z712 80),Z4250,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1581 93),Z5221,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2495 49),Z6496,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3235 u64 64),(R Z7747 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u24 (R u20 Z1001 20) 24),Z4510,(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨Z1856,Z5531,Z1856,Z1856⟩,⟨(R u49 Z2682 49),Z6660,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3854,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1335,(R (R Z4774 u8 8) u72 72),Z1335,Z1335⟩,⟨(R u106 Z2183 106),(R Z5994 u99 99),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2878,(R Z7030 u64 64),Z2878,Z2878⟩⟩,⟨⟨Z491,Z4123,Z491,Z491⟩,⟨(R u93 Z1485 93),(R (R Z4890 u8 8) u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2339 45),Z6264,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u124 Z3084 124),Z7539,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4346,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R Z1654 u88 88),Z5258,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2516 113),Z6540,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3299,(R (R Z7781 u64 64) u99 99),Z3299,Z3299⟩⟩,⟨⟨(R u93 Z1082 93),Z4552,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5599,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2752,Z6748,Z2752,Z2752⟩,Z3618⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3886,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1369,(R (R Z4811 u8 8) u72 72),Z1369,Z1369⟩,⟨Z2234,(R Z6026 u64 64),Z2234,Z2234⟩,⟨(R u113 Z2939 113),(R Z7247 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z554,Z4167,Z554,Z554⟩,⟨(R u29 Z1501 29),Z5093,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2395 45),Z6364,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u124 Z3100 124),(R Z7617 u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z908,Z4402,Z908,Z908⟩,⟨(R u106 Z1752 106),Z5419,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2552 113),(R Z6576 u99 99),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3325,Z7821,Z3325,Z3325⟩⟩,⟨⟨(R Z1144 u88 88),Z4607,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1971,Z5666,Z1971,Z1971⟩,⟨Z2778,(R Z6817 u64 64),Z2778,Z2778⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3690,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z1155 24),Z4619,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u103 Z2006 103),Z5679,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2783,Z6833,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z3980 u8 8) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1382,(R (R Z4816 u8 8) u72 72),Z1382,Z1382⟩,⟨(R Z2240 u99 99),Z6046,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R (R Z2967 u42 42) u60 60),(R Z7277 u64 64),(R (R Z2967 u42 42) u60 60),(R (R Z2967 u42 42) u60 60)⟩⟩,⟨⟨(R Z560 u76 76),Z4184,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1506 29),Z5106,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2412 109),Z6384,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3105,Z7692,Z3105,Z3105⟩⟩,⟨⟨(R Z931 u84 84),Z4420,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1761,Z5441,Z1761,Z1761⟩,⟨(R u113 Z2557 113),(R Z6588 u99 99),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3337,(R Z7832 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3763,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 (R u20 Z1206 20) 24),Z4713,(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨(R (R Z2052 u8 8) u39 39),Z5755,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u103 Z2821 103),Z6858,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4004 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1411,(R (R Z4838 u8 8) u72 72),Z1411,Z1411⟩,⟨(R u124 Z2285 124),Z6142,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u106 Z2992 106),(R Z7364 u99 99),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4218,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1554 29),Z5161,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u80 Z2471 80),Z6426,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3205,(R Z7726 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u24 (R u20 Z990 20) 24),Z4468,(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨Z1829,Z5495,Z1829,Z1829⟩,⟨(R u113 Z2614 113),Z6634,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3818,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1304,(R (R Z4759 u8 8) u72 72),Z1304,Z1304⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5962,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u24 Z2850 24),Z6951,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4032 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R Z4862 u8 8) u72 72),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2323 109),Z6216,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3034 124),Z7495,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z747 u16 16),Z4318,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1592 93),Z5234,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2504 49),Z6510,(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3260,(R Z7758 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u24 (R u20 Z1006 20) 24),Z4520,(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨Z1861,Z5549,Z1861,Z1861⟩,⟨(R u113 Z2720 113),Z6673,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3873,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1348,(R (R Z4782 u8 8) u72 72),Z1348,Z1348⟩,⟨(R u106 Z2188 106),Z6004,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R Z2889 u88 88),(R Z7151 u64 64),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u106 Z504 106),Z4136,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u93 Z1490 93),(R (R Z4897 u8 8) u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6276,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R u124 Z3089 124),(R Z7551 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z830,Z4362,Z830,Z830⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5271,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2522,Z6550,Z2522,Z2522⟩,⟨Z3304,(R (R Z7795 u64 64) u99 99),Z3304,Z3304⟩⟩,⟨⟨(R u24 Z1107 24),Z4575,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1936,Z5616,Z1936,Z1936⟩,⟨Z2764,Z6768,Z2764,Z2764⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3722,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1187,Z4679,Z1187,Z1187⟩,⟨(R u103 Z2023 103),Z5708,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2787,Z6840,Z2787,Z2787⟩⟩,⟨⟨Z267,(R (R Z3990 u8 8) u72 72),Z267,Z267⟩,⟨Z1388,(R (R Z4822 u8 8) u72 72),Z1388,Z1388⟩,⟨(R u12 Z2249 12),Z6070,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u124 Z2976 124),(R Z7319 u64 64),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u12 Z567 12),Z4194,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1510 29),Z5116,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6398 u64 64),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7702 u99 99),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u20 Z941 20),Z4431,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1791 u39 39),Z5453,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2576 49),Z6604,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3382,(R Z7848 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3769,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 (R u20 Z1214 20) 24),Z4719,(R u24 (R u20 Z1214 20) 24),(R u24 (R u20 Z1214 20) 24)⟩,⟨(R u103 Z2058 103),Z5784,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2828,Z6864,Z2828,Z2828⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4009 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u20 Z1415 20),(R (R Z4844 u8 8) u72 72),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u45 Z2303 45),Z6152,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3016,(R Z7376 u64 64),Z3016,Z3016⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4232,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1564 29),Z5208,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2478,Z6436,Z2478,Z2478⟩,⟨Z3209,(R Z7734 u99 99),Z3209,Z3209⟩⟩,⟨⟨(R u24 (R u20 Z994 20) 24),Z4476,(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨Z1833,Z5512,Z1833,Z1833⟩,⟨(R Z2649 u60 60),Z6646,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3842,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1322,(R (R Z4766 u8 8) u72 72),Z1322,Z1322⟩,⟨(R u106 Z2170 106),Z5976,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2867,Z6994,Z2867,Z2867⟩⟩,⟨⟨Z455,(R (R Z4042 u8 8) u72 72),Z455,Z455⟩,⟨(R u29 Z1472 29),(R (R Z4867 u8 8) u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2328 109),Z6238,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3044,Z7517,Z3044,Z3044⟩⟩,⟨⟨(R u80 Z757 80),Z4323,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1606,Z5247,Z1606,Z1606⟩,⟨(R u113 Z2508 113),Z6518,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3292,(R Z7770 u99 99),Z3292,Z3292⟩⟩,⟨⟨Z1042,Z4534,Z1042,Z1042⟩,⟨(R Z1865 u99 99),Z5575,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨Z2737,Z6694,Z2737,Z2737⟩,Z3593⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3878,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1354,(R (R Z4801 u8 8) u72 72),Z1354,Z1354⟩,⟨Z2199,Z6012,Z2199,Z2199⟩,⟨Z2893,Z7175,Z2893,Z2893⟩⟩,⟨⟨(R u12 Z513 12),Z4147,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1494 93),Z5059,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2364 109),(R Z6290 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u124 Z3093 124),Z7580,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4368,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1733 u42 42),Z5281,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2527 49),Z6562,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u124 Z3308 124),(R Z7802 u64 64),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨Z1120,Z4588,Z1120,Z1120⟩,⟨Z1945,Z5624,Z1945,Z1945⟩,⟨Z2771,Z6793,Z2771,Z2771⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3738,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1196 u88 88),Z4688,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 Z2027 103),Z5716,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2809,(R Z6847 u64 64),Z2809,Z2809⟩⟩,⟨⟨Z283,(R (R Z3995 u8 8) u72 72),Z283,Z283⟩,⟨Z1395,(R (R Z4827 u8 8) u72 72),Z1395,Z1395⟩,⟨(R u106 Z2270 106),Z6078,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u124 (R u106 Z2984 106) 124),(R Z7344 u99 99),(R u124 (R u106 Z2984 106) 124),(R u124 (R u106 Z2984 106) 124)⟩⟩,⟨⟨(R u12 Z574 12),Z4200,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1530 93),Z5136,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2456 u64 64),Z6410,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3175,Z7706,Z3175,Z3175⟩⟩,⟨⟨Z962,Z4450,Z962,Z962⟩,⟨Z1821,Z5463,Z1821,Z1821⟩,⟨(R u49 Z2587 49),Z6612,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3794,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1255 29),Z4732,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2064 103),Z5806,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u103 Z2832 103),Z6876,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4013 u8 8) u72 72),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u20 (R u12 Z1421 12) 20),(R (R Z4849 u8 8) u72 72),(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨(R u109 Z2315 109),Z6182,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3023 u60 60),(R Z7387 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z694 u16 16),Z4246,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1568 29),Z5216,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2482,(R Z6446 u64 64),Z2482,Z2482⟩,⟨(R Z3232 u64 64),Z7742,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u20 Z998 20),Z4506,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1837,Z5526,Z1837,Z1837⟩,⟨(R u124 Z2668 124),Z6654,(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3505⟩⟩,⟨⟨⟨Z88,Z3848,Z88,Z88⟩,⟨Z1329,(R (R Z4771 u8 8) u72 72),Z1329,Z1329⟩,⟨(R u106 Z2178 106),Z5988,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2872,Z7017,Z2872,Z2872⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4047 u8 8) u72 72),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1477 29),(R (R Z4874 u8 8) u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2333 45),Z6254,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3081 124),(R Z7530 u64 64),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u80 Z807 80),Z4333,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u80 Z1644 80),Z5254,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2512 113),(R Z6534 u99 99),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u124 Z3296 124),(R Z7776 u99 99),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u93 Z1070 93),Z4547,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1869 u99 99),Z5589,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨Z2749,(R Z6712 u64 64),Z2749,Z2749⟩,Z3614⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3882,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1358,(R (R Z4807 u8 8) u72 72),Z1358,Z1358⟩,⟨Z2215,Z6020,Z2215,Z2215⟩,⟨(R u113 Z2928 113),Z7204,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z531,Z4154,Z531,Z531⟩,⟨(R u93 Z1498 93),Z5071,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2385 45),Z6358,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u124 Z3097 124),(R Z7596 u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4379,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1737 u42 42),Z5308,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2532 49),(R Z6570 u99 99),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3317,Z7810,Z3317,Z3317⟩⟩,⟨⟨Z1140,Z4602,Z1140,Z1140⟩,⟨Z1962,Z5659,Z1962,Z1962⟩,⟨Z2775,Z6807,Z2775,Z2775⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3758,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1200,Z4694,Z1200,Z1200⟩,⟨Z2041,Z5724,Z2041,Z2041⟩,⟨Z2817,(R Z6851 u99 99),Z2817,Z2817⟩⟩,⟨⟨Z293,(R (R Z3999 u8 8) u72 72),Z293,Z293⟩,⟨Z1407,(R (R Z4833 u8 8) u72 72),Z1407,Z1407⟩,⟨(R u124 Z2276 124),(R Z6100 u64 64),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 (R u106 Z2988 106) 124),Z7351,(R u124 (R u106 Z2988 106) 124),(R u124 (R u106 Z2988 106) 124)⟩⟩,⟨⟨(R u12 Z581 12),Z4211,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1534 93),Z5148,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6418,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3181 u64 64),(R Z7717 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z984 u84 84),Z4463,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1825,Z5475,Z1825,Z1825⟩,⟨(R u113 Z2602 113),(R Z6626 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3811,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1286 93),(R (R Z4755 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2082 u72 72),Z5864,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2841,Z6906,Z2841,Z2841⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4027 u8 8) u72 72),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1440,(R (R Z4855 u8 8) u72 72),Z1440,Z1440⟩,⟨(R u109 Z2319 109),Z6208,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3030 124),(R Z7396 u64 64),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u80 Z713 80),Z4252,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u93 Z1582 93),Z5223,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2497 49),(R Z6500 u99 99),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3237,Z7748,Z3237,Z3237⟩⟩,⟨⟨(R u24 (R u20 Z1002 20) 24),Z4511,(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨Z1857,Z5533,Z1857,Z1857⟩,⟨(R u113 Z2708 113),Z6664,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3855,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1341,(R (R Z4775 u8 8) u72 72),Z1341,Z1341⟩,⟨(R u106 Z2184 106),(R Z5996 u99 99),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2880,Z7057,Z2880,Z2880⟩⟩,⟨⟨(R u106 Z492 106),Z4124,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u93 Z1486 93),(R (R Z4892 u8 8) u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6268,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R u124 Z3085 124),Z7540,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4348,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5259,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2517 113),Z6542,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3300,(R Z7785 u99 99),Z3300,Z3300⟩⟩,⟨⟨(R u93 Z1083 93),Z4555,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1905 109),Z5604,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2754,Z6751,Z2754,Z2754⟩,Z3619⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3927,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1370,(R (R Z4812 u8 8) u72 72),Z1370,Z1370⟩,⟨(R Z2236 u99 99),(R Z6028 u64 64),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z2942,Z7249,Z2942,Z2942⟩⟩,⟨⟨Z555,Z4175,Z555,Z555⟩,⟨(R u29 Z1502 29),Z5101,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2398 45),Z6374,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u124 Z3101 124),(R Z7622 u64 64),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z926,Z4414,Z926,Z926⟩,⟨(R u106 Z1753 106),Z5425,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2553 113),(R Z6578 u99 99),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3326,(R Z7822 u64 64),Z3326,Z3326⟩⟩,⟨⟨(R Z1145 u88 88),Z4608,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1972,Z5668,Z1972,Z1972⟩,⟨Z2779,Z6829,Z2779,Z2779⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3691,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u24 Z1158 24),Z4620,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u103 Z2011 103),Z5701,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2784,Z6834,Z2784,Z2784⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z3982 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1383,(R (R Z4817 u8 8) u72 72),Z1383,Z1383⟩,⟨(R Z2241 u99 99),Z6050,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R (R Z2970 u42 42) u60 60),Z7285,(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨(R Z561 u76 76),Z4186,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1507 29),Z5111,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6386,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7694,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z932 u84 84),Z4426,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1787 u39 39),Z5442,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2558 113),(R (R Z6598 u64 64) u99 99),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3339,Z7835,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3764,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 (R u20 Z1208 20) 24),Z4715,(R u24 (R u20 Z1208 20) 24),(R u24 (R u20 Z1208 20) 24)⟩,⟨(R (R Z2053 u8 8) u39 39),Z5757,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2822,Z6859,Z2822,Z2822⟩⟩,⟨⟨Z298,(R (R Z4006 u8 8) u72 72),Z298,Z298⟩,⟨Z1412,(R (R Z4839 u8 8) u72 72),Z1412,Z1412⟩,⟨(R u45 Z2297 45),Z6146,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2999,(R (R Z7369 u64 64) u99 99),Z2999,Z2999⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4220,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1555 29),Z5163,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u80 Z2474 80),Z6428,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3206,(R Z7729 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u20 Z991 20),Z4470,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1830,Z5497,Z1830,Z1830⟩,⟨(R u113 Z2616 113),Z6636,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1307,(R (R Z4762 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u109 Z2121 109),Z5966,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u24 Z2853 24),(R Z6958 u64 64),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4034 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1468 29),(R (R Z4863 u8 8) u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2324 109),Z6218,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3035 124),(R Z7500 u64 64),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z748 u16 16),Z4319,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1593 93),Z5236,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2505 49),Z6512,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3261,Z7761,Z3261,Z3261⟩⟩,⟨⟨(R u24 (R u20 Z1007 20) 24),Z4530,(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨Z1862,Z5550,Z1862,Z1862⟩,⟨Z2731,Z6680,Z2731,Z2731⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3874,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1349,(R (R Z4783 u8 8) u72 72),Z1349,Z1349⟩,⟨Z2189,Z6006,Z2189,Z2189⟩,⟨(R Z2890 u88 88),(R Z7157 u64 64),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u106 Z505 106),Z4140,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 Z1491 93),(R (R Z4899 u8 8) u72 72),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6278,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨(R u124 Z3090 124),(R Z7556 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4363,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5273,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2523 49),Z6552,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3305,Z7797,Z3305,Z3305⟩⟩,⟨⟨(R u24 Z1108 24),Z4576,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1937,Z5619,Z1937,Z1937⟩,⟨Z2768,Z6771,Z2768,Z2768⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3724,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1190,Z4680,Z1190,Z1190⟩,⟨(R u103 (R Z2024 u99 99) 103),Z5711,(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨Z2796,Z6841,Z2796,Z2796⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z3991 u8 8) u72 72),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1389,(R (R Z4824 u8 8) u72 72),Z1389,Z1389⟩,⟨(R u12 Z2251 12),Z6072,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u106 Z2978 106),Z7321,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u12 Z568 12),Z4196,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1527 93),Z5118,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6400 u64 64),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7703 u99 99),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u20 Z945 20),Z4432,(R u20 Z945 20),(R u20 Z945 20)⟩,⟨Z1818,Z5454,Z1818,Z1818⟩,⟨(R u49 Z2577 49),Z6606,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3771,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1216 24),Z4720,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u103 Z2059 103),Z5785,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u103 Z2829 103),Z6867,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4010 u8 8) u72 72),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u12 Z1416 12),(R (R Z4845 u8 8) u72 72),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2312 45),Z6160,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3017,Z7377,Z3017,Z3017⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4234,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1565 29),Z5209,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u80 Z2479 80),Z6440,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3211,(R Z7735 u99 99),Z3211,Z3211⟩⟩,⟨⟨(R u24 (R u20 Z995 20) 24),Z4477,(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨Z1834,Z5515,Z1834,Z1834⟩,⟨(R u124 Z2659 124),Z6648,(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3843,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1323,(R (R Z4767 u8 8) u72 72),Z1323,Z1323⟩,⟨(R u106 Z2171 106),Z5978,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2868,(R Z7000 u64 64),Z2868,Z2868⟩⟩,⟨⟨Z459,(R (R Z4043 u8 8) u72 72),Z459,Z459⟩,⟨(R u29 Z1473 29),(R (R Z4870 u8 8) u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2329,Z6242,Z2329,Z2329⟩,⟨Z3051,Z7520,Z3051,Z3051⟩⟩,⟨⟨(R u80 Z758 80),Z4327,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5248,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2509 113),Z6528,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3293,(R Z7771 u99 99),Z3293,Z3293⟩⟩,⟨⟨(R u29 Z1044 29),Z4539,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1866 u99 99),Z5582,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨Z2742,(R Z6700 u64 64),Z2742,Z2742⟩,Z3595⟩⟩,⟨⟨⟨Z141,Z3879,Z141,Z141⟩,⟨Z1355,(R (R Z4802 u8 8) u72 72),Z1355,Z1355⟩,⟨Z2209,Z6014,Z2209,Z2209⟩,⟨(R u49 Z2895 49),Z7177,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z518 12),Z4148,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1495 93),Z5061,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2365 109),(R Z6292 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u124 Z3094 124),Z7581,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4370,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1734 u42 42),Z5283,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2528 49),Z6564,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u124 Z3309 124),Z7803,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z1127,Z4597,Z1127,Z1127⟩,⟨Z1946,Z5648,Z1946,Z1946⟩,⟨Z2772,Z6795,Z2772,Z2772⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1197 u88 88),Z4691,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 (R Z2028 u99 99) 103),Z5719,(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨(R Z2810 u39 39),(R Z6848 u99 99),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z290,(R (R Z3996 u8 8) u72 72),Z290,Z290⟩,⟨Z1400,(R (R Z4828 u8 8) u72 72),Z1400,Z1400⟩,⟨(R u124 (R u106 Z2271 106) 124),Z6080,(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨(R u124 Z2985 124),Z7345,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u12 Z575 12),Z4202,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1531 93),Z5139,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2457 u16 16),Z6412,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3176,Z7707,Z3176,Z3176⟩⟩,⟨⟨Z979,Z4455,Z979,Z979⟩,⟨Z1822,Z5464,Z1822,Z1822⟩,⟨(R u49 Z2589 49),Z6616,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3795,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1267 29),(R (R Z4751 u8 8) u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2067,Z5812,Z2067,Z2067⟩,⟨(R u103 Z2833 103),(R Z6877 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4015 u8 8) u72 72),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u12 Z1425 12),(R (R Z4850 u8 8) u72 72),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2316 109),Z6184,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3026 124),Z7390,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z695 u16 16),Z4247,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1569 29),Z5218,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2490 49),(R Z6448 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3233 u64 64),Z7743,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u20 Z999 20),Z4507,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1838,Z5528,Z1838,Z1838⟩,⟨(R u124 Z2671 124),Z6656,(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3850,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1330,(R (R Z4772 u8 8) u72 72),Z1330,Z1330⟩,⟨(R u106 Z2180 106),Z5990,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2874,(R Z7021 u64 64),Z2874,Z2874⟩⟩,⟨⟨Z476,(R (R Z4048 u8 8) u72 72),Z476,Z476⟩,⟨(R u29 Z1483 29),(R (R Z4875 u8 8) u72 72),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2337 45),Z6256,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3082 124),(R Z7531 u99 99),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u80 Z813 80),Z4334,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u80 Z1648 80),Z5256,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2513 113),(R Z6536 u99 99),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u124 Z3297 124),(R Z7777 u99 99),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u93 Z1076 93),Z4548,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1870,Z5597,Z1870,Z1870⟩,⟨Z2750,Z6723,Z2750,Z2750⟩,Z3615⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3883,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1359,(R (R Z4808 u8 8) u72 72),Z1359,Z1359⟩,⟨Z2225,Z6022,Z2225,Z2225⟩,⟨(R u113 Z2933 113),Z7207,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z550,Z4155,Z550,Z550⟩,⟨(R u93 Z1499 93),Z5072,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2386 45),Z6360,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u124 Z3098 124),Z7606,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z883,Z4380,Z883,Z883⟩,⟨(R u106 Z1749 106),Z5309,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2549 113),(R Z6572 u99 99),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3318,(R Z7811 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R Z1142 u88 88),Z4604,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1963,Z5661,Z1963,Z1963⟩,⟨Z2776,Z6810,Z2776,Z2776⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 (R u20 Z1202 20) 24),Z4696,(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨Z2042,Z5739,Z2042,Z2042⟩,⟨Z2818,(R (R Z6855 u64 64) u99 99),Z2818,Z2818⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4000 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1408,(R (R Z4834 u8 8) u72 72),Z1408,Z1408⟩,⟨(R u106 Z2279 106),Z6118,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u106 Z2989 106),(R Z7352 u64 64),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u12 Z585 12),Z4212,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1535 93),Z5153,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6420,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R Z3182 u64 64),Z7718,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z985 u84 84),Z4464,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1826,Z5477,Z1826,Z1826⟩,⟨(R u113 Z2603 113),(R Z6628 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3813,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1287 93),(R (R Z4756 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2083,Z5930,Z2083,Z2083⟩,⟨Z2843,Z6909,Z2843,Z2843⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4028 u8 8) u72 72),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u124 Z1443 124),(R (R Z4857 u8 8) u72 72),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2320 109),Z6210,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3031 124),(R Z7397 u64 64),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z722,Z4314,Z722,Z722⟩,⟨(R u93 Z1583 93),Z5225,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2499 49),Z6504,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3242,Z7749,Z3242,Z3242⟩⟩,⟨⟨(R u20 Z1003 20),Z4512,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1858,Z5538,Z1858,Z1858⟩,⟨(R u113 Z2713 113),Z6666,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3861,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1343,(R (R Z4778 u8 8) u72 72),Z1343,Z1343⟩,⟨(R u106 Z2185 106),Z5998,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2883,Z7087,Z2883,Z2883⟩⟩,⟨⟨(R u106 Z495 106),Z4130,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u93 Z1487 93),(R (R Z4893 u8 8) u72 72),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2357 109),Z6270,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 Z3086 124),Z7543,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4350,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5264,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2518 113),Z6544,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u124 Z3301 124),(R (R Z7786 u64 64) u99 99),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨Z1091,Z4556,Z1091,Z1091⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5606,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2757,Z6753,Z2757,Z2757⟩,Z3620⟩⟩,⟨⟨⟨Z194,Z3958,Z194,Z194⟩,⟨Z1376,(R (R Z4813 u8 8) u72 72),Z1376,Z1376⟩,⟨(R Z2237 u99 99),Z6032,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z2946,(R Z7258 u99 99),Z2946,Z2946⟩⟩,⟨⟨Z556,Z4176,Z556,Z556⟩,⟨(R u29 Z1503 29),Z5103,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2409 109),Z6378,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u124 Z3102 124),Z7625,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z927,Z4415,Z927,Z927⟩,⟨(R u106 Z1755 106),Z5427,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2554 113),(R Z6580 u99 99),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3327,Z7825,Z3327,Z3327⟩⟩,⟨⟨(R Z1147 u88 88),Z4615,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1974,Z5674,Z1974,Z1974⟩,⟨Z2780,(R Z6830 u99 99),Z2780,Z2780⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3718,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1160,Z4676,Z1160,Z1160⟩,⟨(R u103 Z2013 103),Z5703,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2785,(R Z6838 u64 64),Z2785,Z2785⟩⟩,⟨⟨Z244,(R (R Z3983 u8 8) u72 72),Z244,Z244⟩,⟨Z1384,(R (R Z4820 u8 8) u72 72),Z1384,Z1384⟩,⟨Z2242,Z6058,Z2242,Z2242⟩,⟨(R u124 Z2973 124),Z7312,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z562 u76 76),Z4187,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1508 29),Z5113,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2420 109),Z6394,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7696 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z933 u84 84),Z4427,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1788 u39 39),Z5445,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2574,(R (R Z6600 u64 64) u99 99),Z2574,Z2574⟩,⟨Z3372,Z7844,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3765,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1210 24),Z4716,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R (R Z2055 u8 8) u39 39),Z5759,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u103 Z2823 103),(R Z6862 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4007 u8 8) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1413,(R (R Z4840 u8 8) u72 72),Z1413,Z1413⟩,⟨(R u45 Z2298 45),Z6148,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3011,Z7370,Z3011,Z3011⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4230,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1556 29),Z5164,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u80 Z2476 80),Z6430,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3207,(R Z7731 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u20 Z992 20),Z4471,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1831,Z5504,Z1831,Z1831⟩,⟨(R Z2626 u99 99),Z6638,(R Z2626 u99 99),(R Z2626 u99 99)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3824,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1316,(R (R Z4763 u8 8) u72 72),Z1316,Z1316⟩,⟨(R u109 Z2122 109),Z5968,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u24 Z2856 24),Z6987,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4035 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1469 29),(R (R Z4864 u8 8) u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2325 109),(R Z6230 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3038,Z7514,Z3038,Z3038⟩⟩,⟨⟨(R u80 Z755 80),Z4320,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1594 93),Z5238,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2506 113),Z6514,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3263,(R Z7762 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u24 (R u20 Z1008 20) 24),Z4531,(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨Z1863,Z5558,Z1863,Z1863⟩,⟨Z2734,(R Z6688 u64 64),Z2734,Z2734⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1350,(R (R Z4799 u8 8) u72 72),Z1350,Z1350⟩,⟨Z2197,Z6008,Z2197,Z2197⟩,⟨(R Z2891 u88 88),Z7165,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R Z506 u76 76),Z4144,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1492 93),(R (R Z4900 u8 8) u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6284,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨(R u124 Z3091 124),Z7559,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4364,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5275,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2524 49),Z6556,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3306,Z7798,Z3306,Z3306⟩⟩,⟨⟨(R u24 Z1111 24),Z4583,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1940,Z5621,Z1940,Z1940⟩,⟨Z2769,Z6772,Z2769,Z2769⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3733,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1193,Z4686,Z1193,Z1193⟩,⟨(R u103 (R Z2025 u99 99) 103),Z5713,(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨Z2802,Z6842,Z2802,Z2802⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z3992 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1391,(R (R Z4825 u8 8) u72 72),Z1391,Z1391⟩,⟨(R u12 Z2260 12),Z6074,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u106 Z2982 106),Z7330,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u12 Z569 12),Z4198,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1528 93),Z5123,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2424 109),Z6406,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7704 u64 64) u99 99),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z953,Z4435,Z953,Z953⟩,⟨Z1819,Z5455,Z1819,Z1819⟩,⟨(R u49 Z2578 49),Z6608,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3385⟩⟩,⟨⟨⟨Z35,Z3773,Z35,Z35⟩,⟨(R u24 (R u20 Z1219 20) 24),Z4730,(R u24 (R u20 Z1219 20) 24),(R u24 (R u20 Z1219 20) 24)⟩,⟨(R u103 Z2061 103),Z5788,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u103 Z2830 103),(R Z6868 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R (R Z4011 u8 8) u72 72),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u20 Z1418 20),(R (R Z4847 u8 8) u72 72),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2313 109),(R Z6168 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3018,(R Z7382 u64 64),Z3018,Z3018⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4238,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1566 29),Z5210,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u80 Z2480 80),Z6444,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3228,(R (R Z7740 u64 64) u99 99),Z3228,Z3228⟩⟩,⟨⟨(R u24 (R u20 Z996 20) 24),Z4479,(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨Z1835,Z5522,Z1835,Z1835⟩,⟨(R u124 Z2662 124),(R Z6650 u64 64),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3845,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1327,(R (R Z4769 u8 8) u72 72),Z1327,Z1327⟩,⟨(R u106 Z2176 106),Z5980,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2869,Z7009,Z2869,Z2869⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4044 u8 8) u72 72),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u29 Z1475 29),(R (R Z4871 u8 8) u72 72),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2331 45),Z6244,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3079 124),(R Z7521 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z776,Z4328,Z776,Z776⟩,⟨(R u80 Z1638 80),Z5249,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2510 113),(R Z6530 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3294,(R Z7774 u99 99),Z3294,Z3294⟩⟩,⟨⟨(R u29 Z1056 29),Z4540,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1867 u99 99),Z5586,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2746,(R Z6706 u64 64),Z2746,Z2746⟩,Z3596⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z3880,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1356,(R (R Z4803 u8 8) u72 72),Z1356,Z1356⟩,⟨Z2211,Z6016,Z2211,Z2211⟩,⟨(R u113 Z2921 113),Z7181,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z519 12),Z4151,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1496 93),Z5062,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2382,Z6350,Z2382,Z2382⟩,⟨(R u124 Z3095 124),Z7582,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4372,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1735,Z5284,Z1735,Z1735⟩,⟨(R u49 Z2529 49),(R Z6566 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3310,Z7806,Z3310,Z3310⟩⟩,⟨⟨Z1128,Z4599,Z1128,Z1128⟩,⟨Z1948,Z5653,Z1948,Z1948⟩,⟨Z2773,Z6798,Z2773,Z2773⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3741,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1198 u88 88),Z4692,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 (R Z2029 u99 99) 103),Z5721,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2815,(R Z6849 u99 99),Z2815,Z2815⟩⟩,⟨⟨Z291,(R (R Z3997 u8 8) u72 72),Z291,Z291⟩,⟨Z1402,(R (R Z4829 u8 8) u72 72),Z1402,Z1402⟩,⟨Z2273,Z6082,Z2273,Z2273⟩,⟨(R u124 (R u106 Z2986 106) 124),Z7346,(R u124 (R u106 Z2986 106) 124),(R u124 (R u106 Z2986 106) 124)⟩⟩,⟨⟨(R u12 Z579 12),Z4206,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1532 93),Z5144,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6414 u99 99),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3179 u64 64),(R Z7711 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z980,Z4456,Z980,Z980⟩,⟨Z1823,Z5469,Z1823,Z1823⟩,⟨(R u49 Z2590 49),Z6620,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3799,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1278,(R (R Z4753 u8 8) u72 72),Z1278,Z1278⟩,⟨Z2068,Z5816,Z2068,Z2068⟩,⟨Z2835,(R Z6880 u64 64),Z2835,Z2835⟩⟩,⟨⟨Z343,(R (R Z4016 u8 8) u72 72),Z343,Z343⟩,⟨(R u20 (R u12 Z1427 12) 20),(R (R Z4853 u8 8) u72 72),(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨(R u109 Z2317 109),Z6190,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3028 124),(R Z7391 u64 64),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u80 Z708 80),Z4248,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1580 93),Z5220,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2493 49),Z6494,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R Z3234 u64 64),Z7746,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u24 (R u20 Z1000 20) 24),Z4508,(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨Z1855,Z5530,Z1855,Z1855⟩,⟨(R Z2677 u84 84),Z6658,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3852,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1333,(R (R Z4773 u8 8) u72 72),Z1333,Z1333⟩,⟨(R u106 Z2182 106),Z5992,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2877,Z7029,Z2877,Z2877⟩⟩,⟨⟨(R Z484 u42 42),Z4122,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u93 Z1484 93),(R (R Z4889 u8 8) u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2338 45),(R Z6260 u99 99),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u124 Z3083 124),(R (R Z7538 u64 64) u99 99),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u80 Z819 80),Z4336,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u80 Z1651 80),Z5257,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2514 113),Z6538,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3298,(R Z7780 u99 99),Z3298,Z3298⟩⟩,⟨⟨(R u93 Z1077 93),Z4551,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1894 u39 39),Z5598,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2751,(R Z6730 u64 64),Z2751,Z2751⟩,Z3616⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3885,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1368,(R (R Z4809 u8 8) u72 72),Z1368,Z1368⟩,⟨Z2231,Z6024,Z2231,Z2231⟩,⟨(R u113 Z2934 113),Z7241,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z551,Z4156,Z551,Z551⟩,⟨Z1500,Z5090,Z1500,Z1500⟩,⟨(R u45 Z2394 45),Z6362,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u124 Z3099 124),(R Z7611 u64 64),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u20 Z894 20),Z4381,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1751,Z5312,Z1751,Z1751⟩,⟨(R u113 Z2551 113),(R Z6574 u99 99),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3319,(R Z7817 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R Z1143 u88 88),Z4606,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1969,Z5663,Z1969,Z1969⟩,⟨Z2777,Z6812,Z2777,Z2777⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3760,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1203 24),Z4704,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2044,Z5742,Z2044,Z2044⟩,⟨(R u103 Z2819 103),Z6856,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4002 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1409,(R (R Z4836 u8 8) u72 72),Z1409,Z1409⟩,⟨(R u124 (R u106 Z2280 106) 124),Z6126,(R u124 (R u106 Z2280 106) 124),(R u124 (R u106 Z2280 106) 124)⟩,⟨Z2990,(R Z7361 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4215,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1536 93),Z5156,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u80 Z2468 80),Z6422,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3183,(R Z7722 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R Z986 u84 84),Z4466,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1827,Z5479,Z1827,Z1827⟩,⟨(R u113 Z2605 113),Z6630,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3814,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1292 93),(R (R Z4757 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5954,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u24 Z2844 24),Z6946,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4030 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u124 Z1446 124),(R (R Z4858 u8 8) u72 72),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2321 109),Z6212,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3032 124),Z7490,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z724,Z4316,Z724,Z724⟩,⟨(R u93 Z1590 93),Z5229,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2500 49),Z6506,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3258,Z7752,Z3258,Z3258⟩⟩,⟨⟨(R u20 Z1004 20),Z4515,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1859,Z5540,Z1859,Z1859⟩,⟨(R u113 Z2714 113),Z6668,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3866,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1344,(R (R Z4779 u8 8) u72 72),Z1344,Z1344⟩,⟨(R u106 Z2186 106),Z6000,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2887,(R Z7106 u64 64),Z2887,Z2887⟩⟩,⟨⟨Z502,Z4131,Z502,Z502⟩,⟨(R u93 Z1488 93),(R (R Z4894 u8 8) u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2358 109),Z6272,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 Z3087 124),Z7544,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4354,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5266,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2519 113),Z6546,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u124 Z3302 124),(R Z7789 u99 99),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨Z1095,Z4567,Z1095,Z1095⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5608,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2762,Z6757,Z2762,Z2762⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z3978 u8 8) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1380,(R (R Z4814 u8 8) u72 72),Z1380,Z1380⟩,⟨Z2238,Z6034,Z2238,Z2238⟩,⟨Z2953,Z7267,Z2953,Z2953⟩⟩,⟨⟨Z557,Z4182,Z557,Z557⟩,⟨(R u29 Z1504 29),Z5104,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6380,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u124 Z3103 124),(R Z7626 u64 64),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z928,Z4416,Z928,Z928⟩,⟨(R u106 Z1756 106),Z5437,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2555 113),(R Z6582 u99 99),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3331,(R Z7826 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z1148,Z4616,Z1148,Z1148⟩,⟨Z1975,Z5676,Z1975,Z1975⟩,⟨Z2781,Z6831,Z2781,Z2781⟩,Z3679⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31248 ok31248)
