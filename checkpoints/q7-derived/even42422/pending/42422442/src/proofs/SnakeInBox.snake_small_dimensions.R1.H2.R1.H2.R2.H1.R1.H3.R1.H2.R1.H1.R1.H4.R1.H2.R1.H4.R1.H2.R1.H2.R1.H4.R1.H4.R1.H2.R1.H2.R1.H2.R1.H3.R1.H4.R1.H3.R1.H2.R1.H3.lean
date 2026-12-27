import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s42517 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1108019664322756792) (lf 1044949474571255888) (lf 57349)) (node (lf 84122774184073) (lf 864774695835664408) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953558553) (lf 6420241640352802766872) (lf 35737953558553) (lf 35737953558553)) (node (lf 119311441748119) (lf 1153003977105915912) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 7305658333200028598407) (lf 3490077) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12148056197) (lf 954870333990141982) (lf 12148056197) (lf 12148056197)) (node (lf 4362592311) (lf 7084369465202851627036) (lf 4362592311) (lf 4362592311)) (node (lf 1810645) (lf 1153055654421626892) (lf 1810645) (lf 1810645))) (node (node (lf 25840603750407) (lf 3244363) (lf 25840603750407) (lf 25840603750407)) (node (lf 11068532865973856059428) (lf 864791188510081078) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 14430036103) (lf 7822239236948668891180) (lf 14430036103) (lf 14430036103)) (node (lf 16443547813) (lf 140749300744214) (lf 16443547813) (lf 16443547813))) (node (node (lf 86321931657349) (lf 3473789) (lf 86321931657349) (lf 86321931657349)) (node (lf 92487031301390908245950482) (lf 8264843985735028801552) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130855843971214) (lf 8265105231896812109908) (lf 130855843971214) (lf 130855843971214)) (node (lf 7986913395) (lf 130855172161606) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1204363) (lf 2105569) (lf 8707800052675719594040) (lf 1204363)) (node (lf 253979) (lf 734173611149213724) (lf 253979) (lf 253979)) (node (lf 12953526453) (lf 7084360455804573614104) (lf 12953526453) (lf 12953526453)) (node (lf 53332287348809) (lf 6789149491433807593480) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 84122371432581) (lf 3260711) (lf 84122371432581) (lf 84122371432581)) (node (lf 88859811120685952352403462) (lf 864785697394393132) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1581121) (lf 6715389548831227346974) (lf 1581121) (lf 1581121)) (node (lf 141302345474257) (lf 140749300678670) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 10671480967) (lf 3490139) (lf 10671480967) (lf 10671480967)) (node (lf 6936768500368374268044) (lf 954868679756505152) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57730333745221) (lf 7896017207143898185774) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577847527) (lf 130852890460196) (lf 16577847527) (lf 16577847527))) (node (node (lf 1237015) (lf 774708755769425936) (lf 1237015) (lf 1237015)) (node (lf 64325255864357) (lf 7895981161854204739600) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101206673) (lf 972862741730230294) (lf 15101206673) (lf 15101206673)) (node (lf 7852433461) (lf 130857453863016) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 4630814725) (lf 3449251) (lf 1153049061109858372) (lf 4630814725)) (node (lf 1302559) (lf 900827138327379996) (lf 1302559) (lf 1302559)) (node (lf 417835) (lf 7896161310237346398232) (lf 417835) (lf 417835)) (node (lf 14564384969) (lf 7969885227341442498568) (lf 14564384969) (lf 14564384969))) (node (node (lf 1155085) (lf 3522869) (lf 1155085) (lf 1155085)) (node (lf 15637733513) (lf 878300895061114926) (lf 15637733513) (lf 15637733513)) (node (lf 1153027620096901296) (lf 7822230222052832739358) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 106994141370981130044981282) (lf 6125057704176870785044) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 97316510998665) (lf 3211625) (lf 97316510998665) (lf 97316510998665)) (node (lf 105015240155303) (lf 1008916280780783688) (lf 105015240155303) (lf 105015240155303)) (node (lf 119311039013061) (lf 8265105211006091182126) (lf 119311039013061) (lf 119311039013061)) (node (lf 7315742763) (lf 12349472824) (lf 7315742763) (lf 7315742763))) (node (node (lf 100615985504407) (lf 954852740864573456) (lf 100615985504407) (lf 100615985504407)) (node (lf 9002857885867424759972) (lf 7822239221555506102288) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726248130400632900) (lf 15838961772) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1684411688424226870) (lf 1153012775078117412) (lf 1684411688424226870) (lf 1684411688424226870)))) (node (node (node (lf 1543626759) (lf 3457297) (lf 1543626759) (lf 1543626759)) (node (lf 417827) (lf 878297595452440606) (lf 417827) (lf 417827)) (node (lf 4362575901) (lf 7379472334386467536924) (lf 4362575901) (lf 4362575901)) (node (lf 778267) (lf 11812306956) (lf 778267) (lf 778267))) (node (node (lf 86321394720901) (lf 3408193) (lf 86321394720901) (lf 86321394720901)) (node (lf 3154485291) (lf 864790088797028387) (lf 3154485291) (lf 3154485291)) (node (lf 125907571875973) (lf 8265096195010743402526) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852597349) (lf 108861718052886) (lf 7852597349) (lf 7852597349))) (node (node (lf 1220629) (lf 3277173) (lf 1220629) (lf 1220629)) (node (lf 106114751783085) (lf 6641512492847125954576) (lf 106114751783085) (lf 106114751783085)) (node (lf 14832771213) (lf 7896071254737473241142) (lf 14832771213) (lf 14832771213)) (node (lf 1648378493627318318) (lf 129754720993336) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 7896026205551489900678) (lf 878288798956634136) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 93696104730989123407855638) (lf 6641530511643681980440) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9002984002601856041108) (lf 1107986673805738040) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17249001689) (lf 8781623047872106397734) (lf 17249001689) (lf 17249001689))))) (node (node (node (node (lf 548875) (lf 208914994659388) (lf 1107999869354557520) (lf 548875)) (node (lf 119307280507017) (lf 900827138058944536) (lf 119307280507017) (lf 119307280507017)) (node (lf 1405158271937331224) (lf 7379472332187444281368) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 135804116164807) (lf 101164197019656) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 40133852274697) (lf 3440927) (lf 40133852274697) (lf 40133852274697)) (node (lf 125906229502117) (lf 963877533244899358) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228309023) (lf 7379562406379015110684) (lf 4228309023) (lf 4228309023)) (node (lf 6510338079) (lf 91268994875406) (lf 6510338079) (lf 6510338079))) (node (node (lf 96216999387275) (lf 3424597) (lf 96216999387275) (lf 96216999387275)) (node (lf 97318390292645) (lf 954863187500105782) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933166964805) (lf 7822284272944942678060) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449944167) (lf 1153022669743390742) (lf 7449944167) (lf 7449944167))) (node (node (lf 117108257235077) (lf 107212852977692) (lf 117108257235077) (lf 117108257235077)) (node (lf 12282388627) (lf 6715326490739862650896) (lf 12282388627) (lf 12282388627)) (node (lf 6510223433) (lf 140747891376140) (lf 6510223433) (lf 6510223433)) (node (lf 13651122103080490516530) (lf 118761215164496) (lf 13651122103080490516530) (lf 13651122103080490516530)))) (node (node (node (lf 1597587) (lf 3162371) (lf 8781695115361749106744) (lf 1597587)) (node (lf 1269899) (lf 783715955829489692) (lf 1269899) (lf 1269899)) (node (lf 1515701) (lf 8264952076524132401176) (lf 1515701) (lf 1515701)) (node (lf 53332287332377) (lf 936845488643768328) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 13490004101) (lf 3309867) (lf 13490004101) (lf 13490004101)) (node (lf 12282290311) (lf 954857684640038947) (lf 12282290311) (lf 12282290311)) (node (lf 175926223028284) (lf 7895981169550786134046) (lf 175926223028284) (lf 175926223028284)) (node (lf 140752589652184) (lf 11812372500) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 1187857) (lf 3408225) (lf 1187857) (lf 1187857)) (node (lf 8707709974640019669132) (lf 963877535526600768) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933703852041) (lf 7822239238048180518958) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781927) (lf 11812519974) (lf 16577781927) (lf 16577781927))) (node (node (lf 30238650327059) (lf 810737552788455440) (lf 30238650327059) (lf 30238650327059)) (node (lf 93089501971846011145191444) (lf 7084333429808762830864) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430150867) (lf 1441947) (lf 14430150867) (lf 14430150867)) (node (lf 16443547861) (lf 134156257230956) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 13221568645) (lf 3178761) (lf 8560262136579375169606) (lf 13221568645)) (node (lf 10551960982613777399822) (lf 963856087935901724) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1548459) (lf 6420178592157042720796) (lf 1548459) (lf 1548459)) (node (lf 14564368585) (lf 8560226073697495678984) (lf 14564368585) (lf 14564368585))) (node (node (lf 15944059559941) (lf 3473719) (lf 15944059559941) (lf 15944059559941)) (node (lf 15637717129) (lf 864786796906020910) (lf 15637717129) (lf 15637717129)) (node (lf 614467) (lf 7379517371482252951582) (lf 614467) (lf 614467)) (node (lf 1876163) (lf 972874286468104212) (lf 1876163) (lf 1876163))) (node (node (lf 936828446616682632) (lf 3457387) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 131403519221903) (lf 963886881576763476) (lf 131403519221903) (lf 131403519221903)) (node (lf 119310502109321) (lf 8264961099116549947444) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943787) (lf 14496956504) (lf 16040943787) (lf 16040943787))) (node (node (lf 118209782161559) (lf 963859940119330832) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002857885867424645268) (lf 7822284257551779889168) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311307530437) (lf 2097179) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023655) (lf 1153051257985663012) (lf 2023655) (lf 2023655)))) (node (node (node (lf 4764917767) (lf 3293461) (lf 4764917767) (lf 4764917767)) (node (lf 1466531) (lf 819744752982736926) (lf 1466531) (lf 1466531)) (node (lf 499765) (lf 6641611578635998052380) (lf 499765) (lf 499765)) (node (lf 1728667) (lf 114358605185036) (lf 1728667) (lf 1728667))) (node (node (lf 10537279629) (lf 3522881) (lf 10537279629) (lf 10537279629)) (node (lf 90068884478223274941366282) (lf 900818892459933748) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 125908377182341) (lf 7084333445201925619756) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315693605) (lf 134150485868566) (lf 7315693605) (lf 7315693605))) (node (node (lf 46731190542357) (lf 3228023) (lf 46731190542357) (lf 46731190542357)) (node (lf 106114751783057) (lf 7822104113566684741648) (lf 106114751783057) (lf 106114751783057)) (node (lf 15906414733) (lf 7896161326730020814902) (lf 15906414733) (lf 15906414733)) (node (lf 1958119) (lf 17181376568) (lf 1958119) (lf 1958119))) (node (node (lf 31337759301653) (lf 783715955561054232) (lf 31337759301653) (lf 31337759301653)) (node (lf 100617327796375) (lf 7822122132363240767512) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426915254343) (lf 140750776483867) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577667257) (lf 936849889374634040) (lf 16577667257) (lf 16577667257))))) (node (node (node (node (lf 1138821) (lf 17249001663) (lf 140751985311832) (lf 1138821)) (node (lf 119309428007049) (lf 963853888912646168) (lf 119309428007049) (lf 119309428007049)) (node (lf 101717107974297) (lf 6641611576436974796824) (lf 101717107974297) (lf 101717107974297)) (node (lf 1108004270019068102) (lf 118756383326216) (lf 1108004270019068102) (lf 1108004270019068102))) (node (node (lf 9740205143286557491204) (lf 3178789) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1368103) (lf 783720896249823267) (lf 1368103) (lf 1368103)) (node (lf 12953575583) (lf 7822320292945868685340) (lf 12953575583) (lf 12953575583)) (node (lf 12986944728738600517712) (lf 108861181181966) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9731956871) (lf 3424599) (lf 9731956871) (lf 9731956871)) (node (lf 130303739125925) (lf 963877534855512118) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729796874311) (lf 7896107278036934131756) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927751) (lf 11812503588) (lf 7449927751) (lf 7449927751))) (node (node (lf 117110136348821) (lf 684626312694005776) (lf 117110136348821) (lf 117110136348821)) (node (lf 1482805) (lf 7895918111459421437968) (lf 1482805) (lf 1482805)) (node (lf 1513262256791027728) (lf 10403086356) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 16577880243) (lf 135253889826896) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1409359877) (lf 3227907) (lf 7969885260326791331908) (lf 1409359877)) (node (lf 10478164998020038606860) (lf 819744752848519196) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953526425) (lf 8264961083723387158552) (lf 12953526425) (lf 12953526425)) (node (lf 12691792317210438467608) (lf 140749300629512) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 13490135177) (lf 3457325) (lf 13490135177) (lf 13490135177)) (node (lf 11879637157) (lf 963864884029186092) (lf 11879637157) (lf 11879637157)) (node (lf 106115557171377) (lf 7084333437505344225310) (lf 106115557171377) (lf 106115557171377)) (node (lf 942181) (lf 114359142055956) (lf 942181) (lf 942181))) (node (node (lf 44531361882121) (lf 3514795) (lf 44531361882121) (lf 44531361882121)) (node (lf 61026049810471) (lf 1008913531800387648) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912455614661) (lf 7822284274044454305838) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274569) (lf 114360350015526) (lf 7047274569) (lf 7047274569))) (node (node (lf 47832447049751) (lf 878301992559493136) (lf 47832447049751) (lf 47832447049751)) (node (lf 99517816152213) (lf 6715425569931664982032) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134419) (lf 13154607172) (lf 14430134419) (lf 14430134419)) (node (lf 1103514964915290292) (lf 135255903092846) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 11074183301) (lf 3293449) (lf 1153040265822011472) (lf 11074183301)) (node (lf 87421510402190) (lf 1008892084880695324) (lf 87421510402190) (lf 87421510402190)) (node (lf 1564827) (lf 7379409283991684235292) (lf 1564827) (lf 1564827)) (node (lf 15101272217) (lf 1153049057083326472) (lf 15101272217) (lf 15101272217))) (node (node (lf 9887580933094851559428) (lf 3277113) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 15637880969) (lf 954858784151855150) (lf 15637880969) (lf 15637880969)) (node (lf 1728707) (lf 7379562407478526738462) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 1153035863748902932) (lf 1990891) (lf 1990891))) (node (node (lf 1543675923) (lf 3408241) (lf 1543675923) (lf 1543675923)) (node (lf 131403384938639) (lf 1008923970718318627) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560226109437932765320) (lf 8265006135112823734324) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 893029) (lf 16376004724) (lf 893029) (lf 893029))) (node (node (lf 100615985488007) (lf 1008895936393117712) (lf 100615985488007) (lf 100615985488007)) (node (lf 65424767508519) (lf 7896107262643771342864) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510599237781) (lf 140748495478820) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577781943) (lf 1107982276497424422) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11208302727) (lf 3326231) (lf 11208302727) (lf 11208302727)) (node (lf 10773132750418740527108) (lf 864780749256523806) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12953559221) (lf 7822203199355556839452) (lf 12953559221) (lf 12953559221)) (node (lf 794717) (lf 134149814779916) (lf 794717) (lf 794717))) (node (node (lf 11610988677) (lf 3293509) (lf 11610988677) (lf 11610988677)) (node (lf 11745452171) (lf 963869287243235380) (lf 11745452171) (lf 11745452171)) (node (lf 12027736542807803314182) (lf 8264925065921484406828) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906709733) (lf 9002749780780306956310) (lf 15906709733) (lf 15906709733))) (node (node (lf 46732801187861) (lf 3342711) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953460881) (lf 6346382602065745772560) (lf 12953460881) (lf 12953460881)) (node (lf 129757137731724) (lf 7896107289032050409536) (lf 129757137731724) (lf 129757137731724)) (node (lf 7449976913) (lf 127556503011396) (lf 7449976913) (lf 7449976913))) (node (node (lf 48932092846103) (lf 810737553325326360) (lf 48932092846103) (lf 48932092846103)) (node (lf 9076653869361651925158) (lf 6420178589958019465240) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65427317907479) (lf 140753864188020) (lf 65427317907479) (lf 65427317907479)) (node (lf 16443580633) (lf 140749837828152) (lf 16443580633) (lf 16443580633))))) (node (node (node (node (lf 1138823) (lf 140753999085758) (lf 7674737348549831868472) (lf 1138823)) (node (lf 7969822186296669536392) (lf 1008889885857439768) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953526455) (lf 7822203197156533583896) (lf 12953526455) (lf 12953526455)) (node (lf 1108003719927611542) (lf 134149546344456) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 9731907719) (lf 3309861) (lf 9731907719) (lf 9731907719)) (node (lf 10846928735012479320070) (lf 810742501865848876) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1564855) (lf 8265096193911231774748) (lf 1564855) (lf 1564855)) (node (lf 1585320401457315920) (lf 130851414065166) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 96217938911371) (lf 3342681) (lf 96217938911371) (lf 96217938911371)) (node (lf 103915728511117) (lf 900825489529700416) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729259986953) (lf 8265105209906579554348) (lf 57729259986953) (lf 57729259986953)) (node (lf 6912794663) (lf 114360215797796) (lf 6912794663) (lf 6912794663))) (node (node (lf 7822230220957885309074) (lf 878287698908119056) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 29140480991253) (lf 6715389541134645952528) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027399313) (lf 140747891441684) (lf 14027399313) (lf 14027399313)) (node (lf 7852679253) (lf 130856380121176) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 8560226106682844512324) (lf 2483134469)) (node (lf 990878240020267148) (lf 864776894858919964) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 499739) (lf 8265006119719660945432) (lf 499739) (lf 499739)) (node (lf 14564384981) (lf 8560172030501967134728) (lf 14564384981) (lf 14564384981))) (node (node (lf 9597722763) (lf 3506479) (lf 9597722763) (lf 9597722763)) (node (lf 12416589991) (lf 1008913530458210348) (lf 12416589991) (lf 12416589991)) (node (lf 9445602264933595545776) (lf 8264925058224903012382) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 843843) (lf 130851816718356) (lf 843843) (lf 843843))) (node (node (lf 1225023080250834952) (lf 3260771) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 11142328842320922066958) (lf 954873085252239432) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 119311039013063) (lf 7896107279136445759534) (lf 119311039013063) (lf 119311039013063)) (node (lf 15638241481) (lf 130853024677926) (lf 15638241481) (lf 15638241481))) (node (node (lf 87421443301523) (lf 900809545336029200) (lf 87421443301523) (lf 87421443301523)) (node (lf 134702859460773) (lf 7896017190651223769104) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327403610181) (lf 14496235547) (lf 64327403610181) (lf 64327403610181)) (node (lf 1684411689229664342) (lf 17181884534) (lf 1684411689229664342) (lf 1684411689229664342)))) (node (node (node (lf 1006706695) (lf 3211535) (lf 1006706695) (lf 1006706695)) (node (lf 1335331) (lf 774708756708950046) (lf 1335331) (lf 1335331)) (node (lf 855787295240175770) (lf 6420241642551826022428) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 761939) (lf 82472767504396) (lf 761939) (lf 761939))) (node (node (lf 9731940491) (lf 3506491) (lf 9731940491) (lf 9731940491)) (node (lf 1044936279761125512) (lf 1008901984982138926) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 11953940565910645915652) (lf 7822320294045380313118) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990819) (lf 91269531746326) (lf 1990819) (lf 1990819))) (node (node (lf 14161191059) (lf 3506547) (lf 14161191059) (lf 14161191059)) (node (lf 8781505959783715651726) (lf 5756068777307456864272) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1486246156182241290) (lf 8265096207105371308084) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 130307833233580) (lf 108863999754296) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 6715326495144419672198) (lf 702645109250031640) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 65425170161703) (lf 8265105194513416765456) (lf 65425170161703) (lf 65425170161703)) (node (lf 134704470204565) (lf 129754184122395) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577896681) (lf 1153029267886997542) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 13355835527) (lf 3375389) (lf 13355835527) (lf 13355835527)) (node (lf 88255274414894044026257412) (lf 900806791725080606) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12685058205) (lf 7379508363183486566428) (lf 12685058205) (lf 12685058205)) (node (lf 761885) (lf 1153012773467504652) (lf 761885) (lf 761885))) (node (node (lf 17043571204107) (lf 3260743) (lf 17043571204107) (lf 17043571204107)) (node (lf 24741897609229) (lf 1008905283517022260) (lf 24741897609229) (lf 24741897609229)) (node (lf 15503794375) (lf 7896017206044386557996) (lf 15503794375) (lf 15503794375)) (node (lf 16443613413) (lf 828759098526203926) (lf 16443613413) (lf 16443613413))) (node (node (lf 117108257235091) (lf 3375485) (lf 117108257235091) (lf 117108257235091)) (node (lf 3557187603) (lf 7084252365015470014480) (lf 3557187603) (lf 3557187603)) (node (lf 16040730767) (lf 8265105220901695832128) (lf 16040730767) (lf 16040730767)) (node (lf 202317522370640) (lf 114362497499206) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 48932092846089) (lf 819738699561877528) (lf 48932092846089) (lf 48932092846089)) (node (lf 9076653868811560468630) (lf 7379409281792660979736) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215151126) (lf 792714907404632072) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17248755897) (lf 972886382975057990) (lf 17248755897) (lf 17248755897)))))) (node (node (node (node (node (lf 548869) (lf 1153056760108089528) (lf 1062963873080770640) (lf 548869)) (node (lf 101715094462613) (lf 878307490654584856) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737953542169) (lf 6641602569237720039448) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804250415303) (lf 90169080578056) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 1122313) (lf 3522845) (lf 1122313) (lf 1122313)) (node (lf 15369412773) (lf 963857187447529502) (lf 15369412773) (lf 15369412773)) (node (lf 4362592303) (lf 7379517370382741323804) (lf 4362592303) (lf 4362592303)) (node (lf 14832803997) (lf 81373390077966) (lf 14832803997) (lf 14832803997))) (node (node (lf 9961376916589078724614) (lf 3293515) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 11068532857727317475340) (lf 878307492667850806) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8486466154191170060422) (lf 7896026213243641315372) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15369543845) (lf 7305739397988488773654) (lf 15369543845) (lf 15369543845))) (node (node (lf 99516339658901) (lf 3506557) (lf 99516339658901) (lf 99516339658901)) (node (lf 12282405043) (lf 6346391609265000529936) (lf 12282405043) (lf 12282405043)) (node (lf 15973613710) (lf 10402988040) (lf 15973613710) (lf 15973613710)) (node (lf 7852679219) (lf 134153707094086) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1335435) (lf 2105537) (lf 8781587028970692018232) (lf 1335435)) (node (lf 1286299) (lf 711654507528044572) (lf 1286299) (lf 1286299)) (node (lf 106115288703129) (lf 7379508360984463310872) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332287348761) (lf 1153012773199069192) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 9731907717) (lf 3309863) (lf 9731907717) (lf 9731907717)) (node (lf 12282355879) (lf 864785690951942188) (lf 12282355879) (lf 12282355879)) (node (lf 1441187619047702584) (lf 7084324430306089467934) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 141302345441489) (lf 82473304375316) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 11745222791) (lf 3539291) (lf 11745222791) (lf 11745222791)) (node (lf 8707709976289488486564) (lf 963875879145439267) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48933166948361) (lf 8264952088618760306734) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911047) (lf 134151425392676) (lf 16040911047) (lf 16040911047))) (node (node (lf 30238650343447) (lf 774698305241579536) (lf 30238650343447) (lf 30238650343447)) (node (lf 64325255864341) (lf 8264916043329066860560) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728595) (lf 140747891458070) (lf 1728595) (lf 1728595)) (node (lf 13724904574675183108148) (lf 134155988795496) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 9463472261) (lf 3482023) (lf 7969930297422576746566) (lf 9463472261)) (node (lf 10551816850382935736334) (lf 954852741669879836) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 11584834534455200006170) (lf 8265096191712208519192) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 119311441666201) (lf 8560181037701221892104) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 15944059559947) (lf 3359031) (lf 15944059559947) (lf 15944059559947)) (node (lf 12416589989) (lf 819750800632234030) (lf 12416589989) (lf 12416589989)) (node (lf 1597507) (lf 7896017198347805163550) (lf 1597507) (lf 1597507)) (node (lf 1892581) (lf 9002758786880050085908) (lf 1892581) (lf 1892581))) (node (node (lf 114908697043081) (lf 3260777) (lf 114908697043081) (lf 114908697043081)) (node (lf 97318524477583) (lf 963886874261880867) (lf 97318524477583) (lf 97318524477583)) (node (lf 128107132035269) (lf 7084369478396991160372) (lf 128107132035269) (lf 128107132035269)) (node (lf 13355938164705535279146) (lf 13154779204) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 118208171548823) (lf 954842291477438480) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002857885867424759956) (lf 7896026197850478526480) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762089264516544363790356) (lf 16375832692) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2023667) (lf 828759099465728036) (lf 2023667) (lf 2023667)))) (node (node (node (lf 2617368583) (lf 3490065) (lf 2617368583) (lf 2617368583)) (node (lf 1351843) (lf 810737553727979550) (lf 1351843) (lf 1351843)) (node (lf 532541) (lf 7822194192156302082076) (lf 532541) (lf 532541)) (node (lf 12765570287955020955674) (lf 101164465455116) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 95117487743109) (lf 3440961) (lf 95117487743109) (lf 95117487743109)) (node (lf 7181017131) (lf 864790095440904244) (lf 7181017131) (lf 7181017131)) (node (lf 15369674949) (lf 8265105202209998159902) (lf 15369674949) (lf 15369674949)) (node (lf 7047258181) (lf 114359276273686) (lf 7047258181) (lf 7047258181))) (node (node (lf 29139004465171) (lf 3309941) (lf 29139004465171) (lf 29139004465171)) (node (lf 97318524526737) (lf 6715299469142098378768) (lf 97318524526737) (lf 97318524526737)) (node (lf 15906513037) (lf 8265006136212335362102) (lf 15906513037) (lf 15906513037)) (node (lf 1958123) (lf 130854232637496) (lf 1958123) (lf 1958123))) (node (node (lf 7896026205551422750854) (lf 774708756306296856) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 93696104730988573316399126) (lf 6715317487938654404632) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9003002017000365523092) (lf 140749837656120) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249001657) (lf 1153040263003439142) (lf 17249001657) (lf 17249001657))))) (node (node (node (node (lf 548883) (lf 208914457788476) (lf 140751448440912) (lf 548883)) (node (lf 101715094446217) (lf 954852741401444376) (lf 101715094446217) (lf 101715094446217)) (node (lf 1405158271937314840) (lf 7822194189957278826520) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 118211661586583) (lf 107761266884616) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 9739988966106397196292) (lf 3473695) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 125905692565637) (lf 1008893184392323102) (lf 125905692565637) (lf 125905692565637)) (node (lf 4228243487) (lf 7822284264148849655836) (lf 4228243487) (lf 4228243487)) (node (lf 6376054815) (lf 11812323342) (lf 6376054815) (lf 6376054815))) (node (node (lf 9731956875) (lf 3539285) (lf 9731956875) (lf 9731956875)) (node (lf 97318390292621) (lf 954863182198366262) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729259987013) (lf 7896071249239915102252) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986815079) (lf 1153035863883120662) (lf 7986815079) (lf 7986815079))) (node (node (lf 117110136316053) (lf 98966985793588) (lf 117110136316053) (lf 117110136316053)) (node (lf 16308953267) (lf 7084261372214724771856) (lf 16308953267) (lf 16308953267)) (node (lf 53331750363153) (lf 10403037198) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577896691) (lf 127557308317776) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 8781713129760258621496) (lf 7158066364012550996100)) (node (lf 1286173) (lf 783712101566103580) (lf 1286173) (lf 1286173)) (node (lf 12416622745) (lf 7084369463003828371480) (lf 12416622745) (lf 12416622745)) (node (lf 48933972287513) (lf 972874285662797832) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 10268844169) (lf 3326251) (lf 10268844169) (lf 10268844169)) (node (lf 15503646887) (lf 954857689941966892) (lf 15503646887) (lf 15503646887)) (node (lf 175926223028280) (lf 8264916051025648255006) (lf 175926223028280) (lf 175926223028280)) (node (lf 140752589652176) (lf 101165002326036) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 9346855575561) (lf 3440993) (lf 9346855575561) (lf 9346855575561)) (node (lf 8707709976289488437388) (lf 1008911876090232867) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729796874249) (lf 7896026214343152943150) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 101166210285606) (lf 15503777959) (lf 15503777959))) (node (node (lf 47830836371475) (lf 819734300642795536) (lf 47830836371475) (lf 47830836371475)) (node (lf 93091568025198314593337380) (lf 7822203192758487072784) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16309199059) (lf 12348489755) (lf 16309199059) (lf 16309199059)) (node (lf 16443547829) (lf 135255768875116) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 10000375941) (lf 3211529) (lf 1153040265150922822) (lf 10000375941)) (node (lf 86441664369572064459407374) (lf 963859940924637212) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1548443) (lf 6641539521041959993372) (lf 1548443) (lf 1548443)) (node (lf 119311307448473) (lf 1153035862943596552) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 24740152582149) (lf 3506487) (lf 24740152582149) (lf 24740152582149)) (node (lf 12416589961) (lf 878307492130979886) (lf 12416589961) (lf 12416589961)) (node (lf 680003) (lf 7822239229252087496734) (lf 680003) (lf 680003)) (node (lf 1876131) (lf 140749300727828) (lf 1876131) (lf 1876131))) (node (node (lf 7674638247921714299016) (lf 3211631) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 96218744414351) (lf 1008922875703066708) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311039013001) (lf 7379562419573154644020) (lf 119311039013001) (lf 119311039013001)) (node (lf 130857723322538) (lf 15570698344) (lf 130857723322538) (lf 130857723322538))) (node (node (lf 100615985488019) (lf 963849490866397200) (lf 100615985488019) (lf 100615985488019)) (node (lf 1499191) (lf 7896071233846752313360) (lf 1499191) (lf 1499191)) (node (lf 119311307530389) (lf 2097307) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023639) (lf 828759099599945766) (lf 2023639) (lf 2023639)))) (node (node (node (lf 4765048839) (lf 3162391) (lf 4765048839) (lf 4765048839)) (node (lf 1351717) (lf 819741998096760862) (lf 1351717) (lf 1351717)) (node (lf 4094009373) (lf 6715398554930970476572) (lf 4094009373) (lf 4094009373)) (node (lf 14765670554) (lf 118756651761676) (lf 14765670554) (lf 14765670554))) (node (node (lf 11611021453) (lf 3547567) (lf 11611021453) (lf 11611021453)) (node (lf 11745468587) (lf 900827139937992756) (lf 11745468587) (lf 11745468587)) (node (lf 8412670170696942895236) (lf 7379481350381815316524) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564549) (lf 135249997512726) (lf 7852564549) (lf 7852564549))) (node (node (lf 46732801155093) (lf 3252619) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953460909) (lf 7895891089861657165840) (lf 12953460909) (lf 12953460909)) (node (lf 129757137731780) (lf 8265096208204882935862) (lf 129757137731780) (lf 129757137731780)) (node (lf 16040911023) (lf 108864805060676) (lf 16040911023) (lf 16040911023))) (node (node (lf 48929945346069) (lf 783709902542848024) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015642742935) (lf 7895909108658213191704) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106488855) (lf 140751448268880) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248985321) (lf 972878686393663544) (lf 17248985321) (lf 17248985321))))) (node (node (node (node (lf 1204357) (lf 17248936127) (lf 140753327489132) (lf 1204357)) (node (lf 828746454143238280) (lf 963859940656201752) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416639157) (lf 6715398552731947221016) (lf 12416639157) (lf 12416639157)) (node (lf 972895731106496662) (lf 127552476479496) (lf 972895731106496662) (lf 972895731106496662))) (node (node (lf 9740205143287027277830) (lf 3195173) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 30239724199943) (lf 783720904101576748) (lf 30239724199943) (lf 30239724199943)) (node (lf 1581247) (lf 7896107269240841109532) (lf 1581247) (lf 1581247)) (node (lf 12986944728738600517712) (lf 114358739402766) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 96217938927759) (lf 3490135) (lf 96217938927759) (lf 96217938927759)) (node (lf 103915728511141) (lf 1008906383028650038) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535120453641) (lf 8265042159511796252716) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927719) (lf 101166076067876) (lf 7449927719) (lf 7449927719))) (node (node (lf 117110136283269) (lf 878285499884830736) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339638579237) (lf 8264852992934283558928) (lf 31339638579237) (lf 31339638579237)) (node (lf 1712329) (lf 747682760227078164) (lf 1712329) (lf 1712329)) (node (lf 16309182643) (lf 17181573200) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 2483101701) (lf 3260675) (lf 8560181070686570725444) (lf 2483101701)) (node (lf 103914386137229) (lf 819740898585133084) (lf 103914386137229) (lf 103914386137229)) (node (lf 1515673) (lf 7379562404179991855128) (lf 1515673) (lf 1515673)) (node (lf 12691792317210304249880) (lf 7305793433487435923464) (lf 12691792317210304249880) (lf 12691792317210304249880))) (node (node (lf 7379382255801213173892) (lf 3359023) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12416508069) (lf 1008900880973791267) (lf 12416508069) (lf 12416508069)) (node (lf 141300197728433) (lf 7379481342685233922078) (lf 141300197728433) (lf 141300197728433)) (node (lf 827459) (lf 118757188632596) (lf 827459) (lf 827459))) (node (node (lf 1224988445433233416) (lf 3539297) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 61026049777679) (lf 954873077803057187) (lf 61026049777679) (lf 61026049777679)) (node (lf 119310502125765) (lf 7896071250339426730030) (lf 119310502125765) (lf 119310502125765)) (node (lf 1621353597059760200) (lf 118758396592166) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 47832446984199) (lf 864770297587589136) (lf 47832446984199) (lf 47832446984199)) (node (lf 103916265447573) (lf 7084360451406527102992) (lf 103916265447573) (lf 103916265447573)) (node (lf 16309182611) (lf 13288128539) (lf 16309182611) (lf 16309182611)) (node (lf 2023543) (lf 17181818990) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221666949) (lf 3326217) (lf 1153055658985029712) (lf 13221666949)) (node (lf 104464276209814) (lf 1008895937198424092) (lf 104464276209814) (lf 104464276209814)) (node (lf 1466539) (lf 7822131141761518780444) (lf 1466539) (lf 1466539)) (node (lf 14564270233) (lf 1153055654153191432) (lf 14564270233) (lf 14564270233))) (node (node (lf 9887652990688889487364) (lf 3359035) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 828759099600830600) (lf 963865988708352046) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1613893) (lf 7822284265248361283614) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 1153040261795479572) (lf 1925315) (lf 1925315))) (node (node (lf 3422740499) (lf 3457393) (lf 3422740499) (lf 3422740499)) (node (lf 7010555477762724118670) (lf 1008923975214694486) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8560262138234951729288) (lf 7822320306140008218676) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 892973) (lf 16510222454) (lf 892973) (lf 892973))) (node (node (lf 118208171532423) (lf 1008885487811190800) (lf 118208171532423) (lf 118208171532423)) (node (lf 65424767508503) (lf 8265042144118633463824) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704738771141) (lf 828753601303609382) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577650871) (lf 140749300875302) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 13355786375) (lf 3408153) (lf 13355786375) (lf 13355786375)) (node (lf 10773348927599370608674) (lf 864777994370547742) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12953559213) (lf 7895990175650529263644) (lf 12953559213) (lf 12953559213)) (node (lf 6510321693) (lf 135249326424076) (lf 6510321693) (lf 6510321693))) (node (node (lf 11611119757) (lf 3342661) (lf 11611119757) (lf 11611119757)) (node (lf 15772016811) (lf 963869282075697204) (lf 15772016811) (lf 15772016811)) (node (lf 98531217821732469624815622) (lf 7084360466799689891884) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443580645) (lf 9076536757075279380502) (lf 16443580645) (lf 16443580645))) (node (node (lf 83418980840614172431630340) (lf 3449251) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 864788446912544912) (lf 6420169578360718196752) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 129757137633420) (lf 8265042170506912530496) (lf 129757137633420) (lf 129757137633420)) (node (lf 7449944145) (lf 134153572876356) (lf 7449944145) (lf 7449944145))) (node (node (lf 31337759285257) (lf 810731500307120152) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653869361651925142) (lf 6641539518842936737816) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426780905495) (lf 76974940848136) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443449529) (lf 936856486444400708) (lf 16443449529) (lf 16443449529))))) (node (node (node (node (lf 1204359) (lf 17181884606) (lf 7969885253729721565240) (lf 1204359)) (node (lf 972878684850667656) (lf 1008895936929988632) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12416639129) (lf 7895990173451506008088) (lf 12416639129) (lf 12416639129)) (node (lf 1777753) (lf 135249057988616) (lf 1777753) (lf 1777753))) (node (node (lf 10268778631) (lf 3326245) (lf 10268778631) (lf 10268778631)) (node (lf 10847144912193109418018) (lf 810742495423397932) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12819226783) (lf 8265105201110486532124) (lf 12819226783) (lf 12819226783)) (node (lf 1585320401323098192) (lf 135249460641806) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 10671480971) (lf 3359067) (lf 10671480971) (lf 10671480971)) (node (lf 130304812916909) (lf 900827140743299136) (lf 130304812916909) (lf 130304812916909)) (node (lf 48933703852101) (lf 6715425586424339398702) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577798375) (lf 118758262374436) (lf 16577798375) (lf 16577798375))) (node (node (lf 7822230218758660702340) (lf 734173610343907344) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 64324987412517) (lf 7084324422609508073488) (lf 64324987412517) (lf 64324987412517)) (node (lf 15101206673) (lf 10403102742) (lf 15101206673) (lf 15101206673)) (node (lf 7852679221) (lf 134154915053656) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 4630618117) (lf 3326211) (lf 8560262135479863541828) (lf 4630618117)) (node (lf 990895282651873428) (lf 878307490923020316) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 516147) (lf 7822320290746845429784) (lf 516147) (lf 516147)) (node (lf 119311441764505) (lf 8781532959386884407304) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 11476770955) (lf 3277107) (lf 11476770955) (lf 11476770955)) (node (lf 11879637129) (lf 810743593928343587) (lf 11879637129) (lf 11879637129)) (node (lf 1153027620231151800) (lf 6715425577628246376478) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 876611) (lf 134150351650836) (lf 876611) (lf 876611))) (node (node (lf 79724190736521) (lf 3309923) (lf 79724190736521) (lf 79724190736521)) (node (lf 11142328850567594852366) (lf 963880277192015939) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 128107132035271) (lf 8265042160611307880494) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908965) (lf 134151559610406) (lf 1908965) (lf 1908965))) (node (node (lf 100615582834835) (lf 900799095143686160) (lf 100615582834835) (lf 100615582834835)) (node (lf 134702859460757) (lf 8264952072126085890064) (lf 134702859460757) (lf 134702859460757)) (node (lf 48933972254741) (lf 14496784472) (lf 48933972254741) (lf 48933972254741)) (node (lf 1684411689229664310) (lf 6789149506826970382372) (lf 1684411689229664310) (lf 1684411689229664310)))) (node (node (node (lf 1543577607) (lf 3244303) (lf 1543577607) (lf 1543577607)) (node (lf 303139) (lf 774706001822973982) (lf 303139) (lf 303139)) (node (lf 1548349) (lf 6641602571436743295004) (lf 1548349) (lf 1548349)) (node (lf 761931) (lf 1153003977374351372) (lf 761931) (lf 761931))) (node (node (lf 95118293049483) (lf 3522875) (lf 95118293049483) (lf 95118293049483)) (node (lf 1044936280432230536) (lf 1008901980485607470) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 14295834821) (lf 7896107270340352737310) (lf 14295834821) (lf 14295834821)) (node (lf 8929278100447367282850) (lf 11812388886) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 12013723795) (lf 3178869) (lf 12013723795) (lf 12013723795)) (node (lf 8781505959783715618958) (lf 5829855753602429288464) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14832771269) (lf 8265105214304626065460) (lf 14832771269) (lf 14832771269)) (node (lf 1957999) (lf 114361557975096) (lf 1957999) (lf 1957999))) (node (node (lf 7895918115861830975622) (lf 878287699444989976) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 65424633159703) (lf 5829873772398985314328) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003002018649834406084) (lf 134152230699035) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577896665) (lf 1153030367398641702) (lf 16577896665) (lf 16577896665)))) (node (node (node (lf 11208417415) (lf 3391773) (lf 11208417415) (lf 11208417415)) (node (lf 12148121765) (lf 900827138461597726) (lf 12148121765) (lf 12148121765)) (node (lf 12684992669) (lf 7822230220953321111580) (lf 12684992669) (lf 12684992669)) (node (lf 15101305045) (lf 972874285931233292) (lf 15101305045) (lf 15101305045))) (node (node (lf 25839664226311) (lf 3293511) (lf 25839664226311) (lf 25839664226311)) (node (lf 59926403964965) (lf 1008905279020490804) (lf 59926403964965) (lf 59926403964965)) (node (lf 13490512007) (lf 8264952087519248678956) (lf 13490512007) (lf 13490512007)) (node (lf 15906676933) (lf 891809493309505558) (lf 15906676933) (lf 15906676933))) (node (node (lf 99516339626131) (lf 3391869) (lf 99516339626131) (lf 99516339626131)) (node (lf 7717953587) (lf 7379400270195359711248) (lf 7717953587) (lf 7717953587)) (node (lf 16040648847) (lf 7896161336625625464904) (lf 16040648847) (lf 16040648847)) (node (lf 202317522337872) (lf 118760544075846) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 10330428896601853558792) (lf 878301993096364056) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1515577) (lf 7822131139562495524888) (lf 1515577) (lf 1515577)) (node (lf 103367511432038389123694614) (lf 1153002877594271752) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 15638143161) (lf 1107994371796418630) (lf 15638143161) (lf 15638143161)))))) (node (node (node (node (node (lf 286727) (lf 1153055660596461752) (lf 1071971072335528016) (lf 286727)) (node (lf 119307280507029) (lf 900809545872900120) (lf 119307280507029) (lf 119307280507029)) (node (lf 1405158271937331252) (lf 6715389545532692463640) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 119311441649815) (lf 91268592222216) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 13745036271623) (lf 3359007) (lf 13745036271623) (lf 13745036271623)) (node (lf 15369281669) (lf 963859941058854942) (lf 15369281669) (lf 15369281669)) (node (lf 4362592287) (lf 7896026204447548293148) (lf 4362592287) (lf 4362592287)) (node (lf 1810589) (lf 82472901722126) (lf 1810589) (lf 1810589))) (node (node (lf 9961448974183116652550) (lf 3244369) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11068532865973856059404) (lf 900819991971561526) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1646665) (lf 8264961094718503436332) (lf 1646665) (lf 1646665)) (node (lf 9003074085041038983332) (lf 7969822184643240591382) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 117108525703317) (lf 3539325) (lf 117108525703317) (lf 117108525703317)) (node (lf 12148170899) (lf 6420178585559972954128) (lf 12148170899) (lf 12148170899)) (node (lf 15973531790) (lf 140747891343368) (lf 15973531790) (lf 15973531790)) (node (lf 7986896947) (lf 135253218738246) (lf 7986896947) (lf 7986896947)))) (node (node (node (lf 1597579) (lf 17248821441) (lf 9076770962947600744504) (lf 1597579)) (node (lf 1302683) (lf 878288799225069596) (lf 1302683) (lf 1302683)) (node (lf 12953526453) (lf 7822230218754297856024) (lf 12953526453) (lf 12953526453)) (node (lf 48934106505241) (lf 828759097586679816) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 10268778629) (lf 3326247) (lf 10268778629) (lf 10268778629)) (node (lf 11745419399) (lf 900814488306286627) (lf 11745419399) (lf 11745419399)) (node (lf 1441187619047702584) (lf 7379472335485979164702) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1153045214430691536) (lf 90169885884436) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 11745353871) (lf 3318163) (lf 11745353871) (lf 11745353871)) (node (lf 8707655931444491223180) (lf 963875884313002048) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729259970569) (lf 7084369475098456277038) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 135250937036836) (lf 16040911015) (lf 16040911015))) (node (node (lf 47830836387863) (lf 783715955024183312) (lf 47830836387863) (lf 47830836387863)) (node (lf 64325524299813) (lf 6641611572038928285712) (lf 64325524299813) (lf 64325524299813)) (node (lf 5839167571) (lf 11007123492) (lf 5839167571) (lf 5839167571)) (node (lf 16443662549) (lf 135255500439656) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 10000343173) (lf 3514795) (lf 8560226107782356140102) (lf 10000343173)) (node (lf 10551960965571011592206) (lf 954848888547205148) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564861) (lf 8265105198911463276568) (lf 1564861) (lf 1564861)) (node (lf 14564384921) (lf 1153030365385375752) (lf 14564384921) (lf 14564384921))) (node (node (lf 24740152582155) (lf 3408183) (lf 24740152582155) (lf 24740152582155)) (node (lf 11879620745) (lf 819750794189783086) (lf 11879620745) (lf 11879620745)) (node (lf 565315) (lf 8264952079822667284510) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 9076545763175022510100) (lf 1925349) (lf 1925349))) (node (node (lf 114910844559497) (lf 3309929) (lf 114910844559497) (lf 114910844559497)) (node (lf 131403519221927) (lf 963886879429279828) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912455598217) (lf 7379517383576880857140) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040960235) (lf 13288996934) (lf 16040960235) (lf 16040960235))) (node (node (lf 100615582834823) (lf 954870333050617872) (lf 100615582834823) (lf 100615582834823)) (node (lf 9002839869819446395028) (lf 8264961079325340647440) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400632852) (lf 16509747227) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880279) (lf 140749300858916) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 4764852231) (lf 3522833) (lf 4764852231) (lf 4764852231)) (node (lf 1368227) (lf 810734798842003486) (lf 1368227) (lf 1368227)) (node (lf 4094074925) (lf 7895981168451274506268) (lf 4094074925) (lf 4094074925)) (node (lf 1810643) (lf 107761535320076) (lf 1810643) (lf 1810643))) (node (node (lf 9731940485) (lf 3473729) (lf 9731940485) (lf 9731940485)) (node (lf 3154468875) (lf 864790088998453300) (lf 3154468875) (lf 3154468875)) (node (lf 14295801989) (lf 6641611587432091074604) (lf 14295801989) (lf 14295801989)) (node (lf 7047258149) (lf 118757322850326) (lf 7047258149) (lf 7047258149))) (node (node (lf 46731190509587) (lf 3162487) (lf 46731190509587) (lf 46731190509587)) (node (lf 12953460911) (lf 7084234350616960499728) (lf 12953460911) (lf 12953460911)) (node (lf 15906611397) (lf 7896107283534492270646) (lf 15906611397) (lf 15906611397)) (node (lf 16040943791) (lf 134152767569976) (lf 16040943791) (lf 16040943791))) (node (node (lf 1253401) (lf 774702703288090648) (lf 1253401) (lf 1253401)) (node (lf 101717107859607) (lf 7084252369413516525592) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002018649834291348) (lf 972885282054144068) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577798361) (lf 882806693846089784) (lf 16577798361) (lf 16577798361))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1711431637323710524) (lf 1044953872617767000) (lf 77978150488493595035746308)) (node (lf 119307280490633) (lf 954846689523949592) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115288719541) (lf 7895981166252251250712) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804116164759) (lf 108860778528776) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 79791760533807327459983364) (lf 3490079) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125906229436549) (lf 1008895937332641822) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575607) (lf 7896071240443822080028) (lf 12953575607) (lf 12953575607)) (node (lf 1843297) (lf 101164599672846) (lf 1843297) (lf 1843297))) (node (node (lf 87420906365063) (lf 3359063) (lf 87420906365063) (lf 87420906365063)) (node (lf 130304007577771) (lf 963870386754863158) (lf 130304007577771) (lf 130304007577771)) (node (lf 40136939708425) (lf 8265006130714777223212) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274567) (lf 1153040261929697302) (lf 7047274567) (lf 7047274567))) (node (node (lf 99516339626117) (lf 684626310546522128) (lf 99516339626117) (lf 99516339626117)) (node (lf 16308920467) (lf 7379409277394614468624) (lf 16308920467) (lf 16308920467)) (node (lf 5436416017) (lf 698140415546802196) (lf 5436416017) (lf 5436416017)) (node (lf 16443662547) (lf 130855843250256) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 1089541) (lf 3195139) (lf 1153051259327840312) (lf 1089541)) (node (lf 10478020865789331144716) (lf 878297595318222876) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953526425) (lf 7379517368183718068248) (lf 12953526425) (lf 12953526425)) (node (lf 53332287234073) (lf 1044931879700856840) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 110511187435657) (lf 3375405) (lf 110511187435657) (lf 110511187435657)) (node (lf 100617059360903) (lf 954857684640227372) (lf 100617059360903) (lf 100617059360903)) (node (lf 175926223011896) (lf 6641611579735509680158) (lf 175926223011896) (lf 175926223011896)) (node (lf 140752589619408) (lf 107762072190996) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 44531361898509) (lf 3473761) (lf 44531361898509) (lf 44531361898509)) (node (lf 1433647) (lf 1008911880586788928) (lf 1433647) (lf 1433647)) (node (lf 57730333745161) (lf 8264961095818015064110) (lf 57730333745161) (lf 57730333745161)) (node (lf 9076870068535266164902) (lf 107763280150566) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 30238650327047) (lf 819744752043212816) (lf 30238650327047) (lf 30238650327047)) (node (lf 93091568025198314593337364) (lf 7895990169053459496976) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916691) (lf 12349300792) (lf 14295916691) (lf 14295916691)) (node (lf 16443416757) (lf 17181802604) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 11074117765) (lf 3227913) (lf 1153049061244076102) (lf 11074117765)) (node (lf 105014031999119) (lf 963856087936163868) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564851) (lf 6715326497336932417564) (lf 1564851) (lf 1564851)) (node (lf 14564368537) (lf 8560262102494514708488) (lf 14564368537) (lf 14564368537))) (node (node (lf 24740957921293) (lf 3178809) (lf 24740957921293) (lf 24740957921293)) (node (lf 15637881009) (lf 900815593925050414) (lf 15637881009) (lf 15637881009)) (node (lf 1614019) (lf 7896026205547059920926) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 7674674278363839266836) (lf 1892547) (lf 1892547))) (node (node (lf 936845489248256136) (lf 3244399) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 131403384971407) (lf 1008922871206674499) (lf 131403384971407) (lf 131403384971407)) (node (lf 8560262142083443769540) (lf 7822284277342989189172) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941613) (lf 15839133804) (lf 1941613) (lf 1941613))) (node (node (lf 118208171532435) (lf 963877532305375248) (lf 118208171532435) (lf 118208171532435)) (node (lf 34638441930791) (lf 8265006115321614434320) (lf 34638441930791) (lf 34638441930791)) (node (lf 134704470319301) (lf 747687708499165220) (lf 134704470319301) (lf 134704470319301)) (node (lf 2023607) (lf 936845490657034278) (lf 2023607) (lf 2023607)))) (node (node (node (lf 9597689991) (lf 3277079) (lf 9597689991) (lf 9597689991)) (node (lf 29140078338053) (lf 878301993499017246) (lf 29140078338053) (lf 29140078338053)) (node (lf 499757) (lf 7084333436405832597532) (lf 499757) (lf 499757)) (node (lf 1810525) (lf 127552744914956) (lf 1810525) (lf 1810525))) (node (node (lf 95118293049477) (lf 3195205) (lf 95118293049477) (lf 95118293049477)) (node (lf 11611234443) (lf 954862087988478004) (lf 11611234443) (lf 11611234443)) (node (lf 1630279) (lf 7822203208151649861676) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 17181098006) (lf 7852564517) (lf 7852564517))) (node (node (lf 29139004465157) (lf 3277175) (lf 29139004465157) (lf 29139004465157)) (node (lf 11879686289) (lf 8264825971336519286800) (lf 11879686289) (lf 11879686289)) (node (lf 120960239304844) (lf 8265105215404137693238) (lf 120960239304844) (lf 120960239304844)) (node (lf 1958063) (lf 114362363281476) (lf 1958063) (lf 1958063))) (node (node (lf 31337759301641) (lf 878297595049787416) (lf 31337759301641) (lf 31337759301641)) (node (lf 135801968320663) (lf 8264843990133075312664) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426915254295) (lf 140751985139800) (lf 65426915254295) (lf 65426915254295)) (node (lf 17248985305) (lf 1062950678941237304) (lf 17248985305) (lf 17248985305))))) (node (node (node (node (lf 1335429) (lf 16577847487) (lf 140753864360052) (lf 1335429)) (node (lf 972861642219094152) (lf 963853888912908312) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953526455) (lf 7084333434206809341976) (lf 12953526455) (lf 12953526455)) (node (lf 1108004270019068054) (lf 129751499767816) (lf 1108004270019068054) (lf 1108004270019068054))) (node (node (lf 9740205143287027277828) (lf 3227941) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 56628540203047) (lf 783720897659125804) (lf 56628540203047) (lf 56628540203047)) (node (lf 12819292335) (lf 8265042150715703230492) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401457348696) (lf 118756785979406) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 10671497359) (lf 3539287) (lf 10671497359) (lf 10671497359)) (node (lf 97318390243469) (lf 1008906378532118582) (lf 97318390243469) (lf 97318390243469)) (node (lf 57730333745223) (lf 7896161321232462676012) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986798663) (lf 107763145932836) (lf 7986798663) (lf 7986798663))) (node (node (lf 6641530511650192507012) (lf 734172510832263184) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339638579221) (lf 6420241635954756255760) (lf 31339638579221) (lf 31339638579221)) (node (lf 1843409) (lf 96766955577364) (lf 1843409) (lf 1843409)) (node (lf 1108019665060905138) (lf 127557845188696) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 4630585349) (lf 3285391) (lf 1153030369411907652) (lf 4630585349)) (node (lf 121506572181645) (lf 878301993364799516) (lf 121506572181645) (lf 121506572181645)) (node (lf 516157) (lf 7822284261949826400280) (lf 516157) (lf 516157)) (node (lf 123709622509781) (lf 7674728314962298044424) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 1006739467) (lf 3408175) (lf 1006739467) (lf 1006739467)) (node (lf 11208532105) (lf 1008900885470511148) (lf 11208532105) (lf 11208532105)) (node (lf 141300197695665) (lf 7822203200455068467230) (lf 141300197695665) (lf 141300197695665)) (node (lf 827427) (lf 127553281785876) (lf 827427) (lf 827427))) (node (node (lf 1225023080250851340) (lf 3162467) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 11142112669538808283150) (lf 954873083104755784) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128106595147973) (lf 8265006131814288850990) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257865) (lf 127554489745446) (lf 15638257865) (lf 15638257865))) (node (node (lf 84022336846697872777953286) (lf 864780748316999696) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101716973625493) (lf 7379508356586416799760) (lf 101716973625493) (lf 101716973625493)) (node (lf 8929188018558074372242) (lf 13288824902) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 65428660084791) (lf 135256305746036) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 13221798021) (lf 3178765) (lf 1153055659521900632) (lf 13221798021)) (node (lf 104464276209806) (lf 1008892084880957468) (lf 104464276209806) (lf 104464276209806)) (node (lf 1466523) (lf 7895918118056491204636) (lf 1466523) (lf 1466523)) (node (lf 8265118743802991411352) (lf 78074720927756) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 86321394720907) (lf 3391803) (lf 86321394720907) (lf 86321394720907)) (node (lf 1044936280432230564) (lf 963865983540813870) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 11953940559313576148996) (lf 7896071241543333707806) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925283) (lf 1153055654958497812) (lf 1925283) (lf 1925283))) (node (node (lf 10134659219) (lf 3482023) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715651750) (lf 1008923970718318659) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8560262142083443769480) (lf 8265042163909842763828) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726061) (lf 2097328) (lf 15906726061) (lf 15906726061))) (node (node (lf 118209782210711) (lf 1008913528579162128) (lf 118209782210711) (lf 118209782210711)) (node (lf 30239992635415) (lf 7896161305839299887120) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311307415701) (lf 140748629696550) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577650871) (lf 7231952430489609371686) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 10134610055) (lf 3424537) (lf 10134610055) (lf 10134610055)) (node (lf 10773348923200854310916) (lf 878307491057238046) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953559197) (lf 8264925057125391384604) (lf 12953559197) (lf 12953559197)) (node (lf 761941) (lf 17181016076) (lf 761941) (lf 761941))) (node (node (lf 6346382602072256233604) (lf 3162439) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8633859947400709554314) (lf 963877534721294388) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12027736550504384708614) (lf 7379508371979579588652) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638241477) (lf 792724803948953622) (lf 15638241477) (lf 15638241477))) (node (node (lf 86321931657363) (lf 3187075) (lf 86321931657363) (lf 86321931657363)) (node (lf 1466419) (lf 6641530507245635469328) (lf 1466419) (lf 1466419)) (node (lf 16040730823) (lf 7896161332227578953792) (lf 16040730823) (lf 16040730823)) (node (lf 7315726417) (lf 135253084520516) (lf 7315726417) (lf 7315726417))) (node (node (lf 48929945329673) (lf 878300893584719896) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076626847213796245654) (lf 6715326495137909162008) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038939215151174) (lf 78074452492296) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17248887001) (lf 972885283463430212) (lf 17248887001) (lf 17248887001))))) (node (node (node (node (lf 1335431) (lf 17181819070) (lf 9076689898154307928120) (lf 1335431)) (node (lf 972878684850651272) (lf 1008889885857701912) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1515703) (lf 8264925054926368129048) (lf 1515703) (lf 1515703)) (node (lf 53332287348821) (lf 17180983304) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 110511187370119) (lf 3162407) (lf 110511187370119) (lf 110511187370119)) (node (lf 10847144907794593103878) (lf 819749701120606252) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1564847) (lf 6420241643651337650206) (lf 1564847) (lf 1564847)) (node (lf 123709890961617) (lf 17181032462) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 11745222795) (lf 3391835) (lf 11745222795) (lf 11745222795)) (node (lf 130304007577741) (lf 954868679756480547) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729796874309) (lf 7084360467899201519662) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 127554355527716) (lf 15638257863) (lf 15638257863))) (node (node (lf 7822230220957683957892) (lf 711647910458277904) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 64324987412501) (lf 7379472327789397770256) (lf 64324987412501) (lf 64324987412501)) (node (lf 15101206729) (lf 738675561106538518) (lf 15101206729) (lf 15101206729)) (node (lf 7852564565) (lf 135254426697816) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 2483200005) (lf 3350935) (lf 8781623064364780814404) (lf 2483200005)) (node (lf 990895282651873420) (lf 900809546141335580) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 516139) (lf 7896107267041817853976) (lf 516139) (lf 516139)) (node (lf 15101272279) (lf 1153029265873731592) (lf 15101272279) (lf 15101272279))) (node (node (lf 11476787339) (lf 3391797) (lf 11476787339) (lf 11476787339)) (node (lf 15637815463) (lf 810743601377476654) (lf 15637815463) (lf 15637815463)) (node (lf 1153027620231151792) (lf 7084360459103108497438) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 942147) (lf 135249863294996) (lf 942147) (lf 942147))) (node (node (lf 97316511015053) (lf 3342691) (lf 97316511015053) (lf 97316511015053)) (node (lf 11142328850567594819598) (lf 963880284506996808) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 128107668906183) (lf 7896161322331974303790) (lf 128107668906183) (lf 128107668906183)) (node (lf 1908937) (lf 135251071254566) (lf 1908937) (lf 1908937))) (node (node (lf 118207768879251) (lf 900827137522073616) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702322458773) (lf 7084369458605781860368) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327403610133) (lf 15570526312) (lf 64327403610133) (lf 64327403610133)) (node (lf 1684411689229533238) (lf 9002758795676143108132) (lf 1684411689229533238) (lf 1684411689229533238)))) (node (node (node (lf 2617319431) (lf 3375377) (lf 2617319431) (lf 2617319431)) (node (lf 319523) (lf 783715955963707422) (lf 319523) (lf 319523)) (node (lf 4362575925) (lf 6715389547731715719196) (lf 4362575925) (lf 4362575925)) (node (lf 761883) (lf 90169349013516) (lf 761883) (lf 761883))) (node (node (lf 10537246859) (lf 3350935) (lf 10537246859) (lf 10537246859)) (node (lf 1044936280432214152) (lf 1008913530592428078) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 15369576645) (lf 8265042151815214858270) (lf 15369576645) (lf 15369576645)) (node (lf 1876069) (lf 101165136543766) (lf 1876069) (lf 1876069))) (node (node (lf 14161207443) (lf 3195253) (lf 14161207443) (lf 14161207443)) (node (lf 8781505959233624260750) (lf 6346364587667236257808) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15906513093) (lf 7379562420672666271798) (lf 15906513093) (lf 15906513093)) (node (lf 7449960495) (lf 118759604551736) (lf 7449960495) (lf 7449960495))) (node (node (lf 7896026205551489900690) (lf 734173610880778264) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 93694038668630720082395158) (lf 6346382606463792283672) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8117540287063797563540) (lf 17181311131) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577896633) (lf 1153035864956862502) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 13355901063) (lf 3440925) (lf 13355901063) (lf 13355901063)) (node (lf 11611185285) (lf 954852741804097566) (lf 11611185285) (lf 11611185285)) (node (lf 864795044384964764) (lf 7896017197248293535772) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1843421) (lf 140749300662284) (lf 1843421) (lf 1843421))) (node (node (lf 25840603766799) (lf 3342663) (lf 25840603766799) (lf 25840603766799)) (node (lf 59926403915789) (lf 1008913530995081268) (lf 59926403915789) (lf 59926403915789)) (node (lf 118210990497927) (lf 7084369473998944649260) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906676901) (lf 972874286602321942) (lf 15906676901) (lf 15906676901))) (node (node (lf 117108525670547) (lf 3416479) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691405331) (lf 7822122127965194256400) (lf 3691405331) (lf 3691405331)) (node (lf 15973613766) (lf 8265096218100487585864) (lf 15973613766) (lf 15973613766)) (node (lf 202317388120144) (lf 127556637229126) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 10330573028832560988180) (lf 864774695634100248) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35737953558581) (lf 7895918115857467949080) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441748167) (lf 82472499068936) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153056760913526968) (lf 140750777352262) (lf 1153056760913526968) (lf 1153056760913526968)))))) (node (node (node (node (node (lf 548871) (lf 208914994790460) (lf 1098992670099800144) (lf 548871)) (node (lf 101715094462601) (lf 900803493190197272) (lf 101715094462601) (lf 101715094462601)) (node (lf 1405154423445291032) (lf 7084324427007554584600) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 135804250415255) (lf 11812274184) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 40133315338247) (lf 3408159) (lf 40133315338247) (lf 40133315338247)) (node (lf 99517413499013) (lf 963857187447791646) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228309039) (lf 8264961085922410414108) (lf 4228309039) (lf 4228309039)) (node (lf 6510338135) (lf 90169483231246) (lf 6510338135) (lf 6510338135))) (node (node (lf 87420906365067) (lf 3391829) (lf 87420906365067) (lf 87420906365067)) (node (lf 11068532865973856010252) (lf 900827140072210486) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 44535120453701) (lf 7379562415175108132908) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 9076626829067826954262) (lf 1892455) (lf 1892455))) (node (node (lf 99516071190661) (lf 3383707) (lf 99516071190661) (lf 99516071190661)) (node (lf 16308936883) (lf 6641539514444890226704) (lf 16308936883) (lf 16308936883)) (node (lf 1712209) (lf 10403020812) (lf 1712209) (lf 1712209)) (node (lf 7718199347) (lf 17181491270) (lf 7718199347) (lf 7718199347)))) (node (node (node (lf 1335443) (lf 17248821441) (lf 8707908139066776682552) (lf 1335443)) (node (lf 1269907) (lf 774708756574732316) (lf 1269907) (lf 1269907)) (node (lf 12416622745) (lf 7896017195049270280216) (lf 12416622745) (lf 12416622745)) (node (lf 53332287332425) (lf 882802293115224072) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 110511187370117) (lf 3162411) (lf 110511187370117) (lf 110511187370117)) (node (lf 15503581351) (lf 900814494413422636) (lf 15503581351) (lf 15503581351)) (node (lf 1441187619047702584) (lf 7822194193255813709854) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 123709823844560) (lf 91269397528596) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 6420178585566483398790) (lf 3375457) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8707709976289488486540) (lf 963875879145463872) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57730333810761) (lf 7379517380278345973806) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577781959) (lf 17181212708) (lf 16577781959) (lf 16577781959))) (node (node (lf 47832447000599) (lf 810727101253836816) (lf 47832447000599) (lf 47832447000599)) (node (lf 64324987297813) (lf 6715398548333900709904) (lf 64324987297813) (lf 64324987297813)) (node (lf 7718232147) (lf 1441819) (lf 7718232147) (lf 7718232147)) (node (lf 16443662517) (lf 17181769832) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 11074084997) (lf 3547567) (lf 1153035867104346182) (lf 11074084997)) (node (lf 10551960982613777399830) (lf 954870333855924252) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548467) (lf 6346391615862070296604) (lf 1548467) (lf 1548467)) (node (lf 15101272277) (lf 7969930263337716285448) (lf 15101272277) (lf 15101272277))) (node (node (lf 24740957888523) (lf 3424567) (lf 24740957888523) (lf 24740957888523)) (node (lf 15637815461) (lf 878301994572759086) (lf 15637815461) (lf 15637815461)) (node (lf 581699) (lf 7084369466302363254814) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 828759098391986196) (lf 1990885) (lf 1990885))) (node (node (lf 792713258540826760) (lf 3342697) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 131404458762415) (lf 963886874261880899) (lf 131404458762415) (lf 131404458762415)) (node (lf 128107668906181) (lf 7896026217641687826484) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726059) (lf 13960085584) (lf 15906726059) (lf 15906726059))) (node (node (lf 118207768879239) (lf 963849490866135056) (lf 118207768879239) (lf 118207768879239)) (node (lf 9002857884217955877012) (lf 7379562399781945344016) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726246480931749908) (lf 16510050422) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577880247) (lf 1153040262869221412) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 2617434119) (lf 3277077) (lf 2617434119) (lf 2617434119)) (node (lf 1400995) (lf 878300893987373086) (lf 1400995) (lf 1400995)) (node (lf 4094074909) (lf 8264916049926136627228) (lf 4094074909) (lf 4094074909)) (node (lf 1810587) (lf 108861046964236) (lf 1810587) (lf 1810587))) (node (node (lf 95118293082253) (lf 3506497) (lf 95118293082253) (lf 95118293082253)) (node (lf 7181033515) (lf 878307492533633076) (lf 7181033515) (lf 7181033515)) (node (lf 15369543813) (lf 6715398563727063498796) (lf 15369543813) (lf 15369543813)) (node (lf 7852630117) (lf 127553416003606) (lf 7852630117) (lf 7852630117))) (node (node (lf 29139004497941) (lf 3211639) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702673) (lf 7379382255796850196496) (lf 11879702673) (lf 11879702673)) (node (lf 14832672909) (lf 8265042165009354391606) (lf 14832672909) (lf 14832672909)) (node (lf 16040943791) (lf 135252279214136) (lf 16040943791) (lf 16040943791))) (node (node (lf 13745439023113) (lf 878296495538143256) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802102669463) (lf 7379400274593406222360) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761367) (lf 972886381565771846) (lf 1761367) (lf 1761367)) (node (lf 16577798329) (lf 891813893100847160) (lf 16577798329) (lf 16577798329))))) (node (node (node (node (lf 1106053) (lf 17249001711) (lf 1108004267401068632) (lf 1106053)) (node (lf 119309428007061) (lf 954870333587488792) (lf 119309428007061) (lf 119309428007061)) (node (lf 12416639157) (lf 8264916047727113371672) (lf 12416639157) (lf 12416639157)) (node (lf 135804116066455) (lf 114358336749576) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 9740205138888510980100) (lf 3522847) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8412526040113556504708) (lf 1008893184392585246) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575599) (lf 8265006121918684200988) (lf 12953575599) (lf 12953575599)) (node (lf 53332690018385) (lf 107761669537806) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 96216999387271) (lf 3408215) (lf 96216999387271) (lf 96216999387271)) (node (lf 95119232770189) (lf 963870381587324982) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933703852103) (lf 7822320301741961707564) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047274535) (lf 91270471270436) (lf 7047274535) (lf 7047274535))) (node (node (lf 117108525670533) (lf 734170311808974864) (lf 117108525670533) (lf 117108525670533)) (node (lf 8929043885775664726162) (lf 7822131135164449013776) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510223377) (lf 9932333076) (lf 6510223377) (lf 6510223377)) (node (lf 16577880275) (lf 134154378182736) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 872488965) (lf 3219847) (lf 7674737355146901635140) (lf 872488965)) (node (lf 10478164998020038606868) (lf 810737553593761820) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1581241) (lf 7822239225953552613400) (lf 1581241) (lf 1581241)) (node (lf 12691760790363645214744) (lf 1071953477465128968) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 13490069641) (lf 3391789) (lf 13490069641) (lf 13490069641)) (node (lf 8486322024707295297670) (lf 963864889196724268) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 141300197744817) (lf 6715398556030482104350) (lf 141300197744817) (lf 141300197744817)) (node (lf 843877) (lf 108861583835156) (lf 843877) (lf 843877))) (node (node (lf 44531361898505) (lf 3490145) (lf 44531361898505) (lf 44531361898505)) (node (lf 25841409253391) (lf 1008911876090257472) (lf 25841409253391) (lf 25841409253391)) (node (lf 99135164195684672269221896) (lf 7379562416274619760686) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1908841) (lf 108862791794726) (lf 1908841) (lf 1908841))) (node (node (lf 47830836371463) (lf 819734301515366416) (lf 47830836371463) (lf 47830836371463)) (node (lf 93091568025196665124454420) (lf 8264925050528321617936) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16309215443) (lf 13153894427) (lf 16309215443) (lf 16309215443)) (node (lf 134705544077493) (lf 134156391448686) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 13221601413) (lf 3260681) (lf 8560262142076933308496) (lf 13221601413)) (node (lf 855771350710796430) (lf 963877533110681628) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564843) (lf 7084261378811794538524) (lf 1564843) (lf 1564843)) (node (lf 15101272265) (lf 1153040260990173192) (lf 15101272265) (lf 15101272265))) (node (node (lf 24740957888517) (lf 3211577) (lf 24740957888517) (lf 24740957888517)) (node (lf 15637815433) (lf 900827139535339566) (lf 15637815433) (lf 15637815433)) (node (lf 1630403) (lf 8264961087021922041886) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 7969930269934786052116) (lf 1892515) (lf 1892515))) (node (node (lf 936845489248239752) (lf 3285391) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 105015105872015) (lf 1008922877850550356) (lf 105015105872015) (lf 105015105872015)) (node (lf 7969930299079227113608) (lf 7896071253637961613364) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 893035) (lf 15973351534) (lf 893035) (lf 893035))) (node (node (lf 118209782145171) (lf 1008885487810928656) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339772698647) (lf 7822320286348798918672) (lf 31339772698647) (lf 31339772698647)) (node (lf 117112149942421) (lf 828752501791981604) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781975) (lf 972874287676063782) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 10134560903) (lf 3293463) (lf 10134560903) (lf 10134560903)) (node (lf 55528894341157) (lf 864777994168983582) (lf 55528894341157) (lf 55528894341157)) (node (lf 499741) (lf 7379481341585722294300) (lf 499741) (lf 499741)) (node (lf 6510321749) (lf 129751768203276) (lf 6510321749) (lf 6510321749))) (node (node (lf 10537246853) (lf 3260741) (lf 10537246853) (lf 10537246853)) (node (lf 15772000427) (lf 954862082686738484) (lf 15772000427) (lf 15772000427)) (node (lf 12027736550504451858498) (lf 7895990184446622285868) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 6778560549) (lf 6125057705276382412822) (lf 6778560549) (lf 6778560549))) (node (node (lf 46731190509573) (lf 3309943) (lf 46731190509573) (lf 46731190509573)) (node (lf 106114751766673) (lf 5829873768000938803216) (lf 106114751766673) (lf 106114751766673)) (node (lf 129756332327052) (lf 7822320312737077985344) (lf 129756332327052) (lf 129756332327052)) (node (lf 7449976937) (lf 118760409858116) (lf 7449976937) (lf 7449976937))) (node (node (lf 48929945346057) (lf 810731499300347928) (lf 48929945346057) (lf 48929945346057)) (node (lf 7010591510958326464662) (lf 6346391613663047041048) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426781003799) (lf 140753326931995) (lf 65426781003799) (lf 65426781003799)) (node (lf 17248985273) (lf 1107986675215024184) (lf 17248985273) (lf 17248985273))))) (node (node (node (node (lf 1597573) (lf 17181884654) (lf 140753998577782) (lf 1597573)) (node (lf 972878684850667668) (lf 963877532842246168) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 106115288719513) (lf 7379481339386699038744) (lf 106115288719513) (lf 106115288719513)) (node (lf 1108004270018969750) (lf 130851011411976) (lf 1108004270018969750) (lf 1108004270018969750))) (node (node (lf 84122371432583) (lf 3260709) (lf 84122371432583) (lf 84122371432583)) (node (lf 56628003266567) (lf 810742494416699427) (lf 56628003266567) (lf 56628003266567)) (node (lf 12819292319) (lf 7896161312436369653788) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457348688) (lf 127552879132686) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 11745239183) (lf 3277145) (lf 11745239183) (lf 11745239183)) (node (lf 130304007577765) (lf 1008913531129298998) (lf 130304007577765) (lf 130304007577765)) (node (lf 48933166964745) (lf 8265096202707324796972) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986798631) (lf 108862657576996) (lf 7986798631) (lf 7986798631))) (node (node (lf 7822122132367603810436) (lf 702640711203520528) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 64325255864371) (lf 6641602564839673528336) (lf 64325255864371) (lf 64325255864371)) (node (lf 1712273) (lf 828747553519894548) (lf 1712273) (lf 1712273)) (node (lf 2007157) (lf 129756868477016) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1409392645) (lf 3293443) (lf 7969930296323065118788) (lf 1409392645)) (node (lf 846763051944411276) (lf 864780749122306076) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 499755) (lf 7896071238244798824472) (lf 499755) (lf 499755)) (node (lf 119311441764553) (lf 7969876220142187741192) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 2885787659) (lf 3457327) (lf 2885787659) (lf 2885787659)) (node (lf 15637733541) (lf 1008900880973979692) (lf 15637733541) (lf 15637733541)) (node (lf 869299194305118384) (lf 7895990176750040891422) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 942183) (lf 129752305074196) (lf 942183) (lf 942183))) (node (node (lf 1225023080250851336) (lf 3195235) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 11142328850567594852390) (lf 954873077803057219) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 110514274869385) (lf 7822320302841473335342) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908967) (lf 129753513033766) (lf 1908967) (lf 1908967))) (node (node (lf 84023517546404981246148614) (lf 864770297789153296) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103915996881045) (lf 7822230214356251344912) (lf 103915996881045) (lf 103915996881045)) (node (lf 1744981) (lf 13959913552) (lf 1744981) (lf 1744981)) (node (lf 65427854778423) (lf 17181868148) (lf 65427854778423) (lf 65427854778423)))) (node (node (node (lf 1105927) (lf 3244301) (lf 1105927) (lf 1105927)) (node (lf 855771350710796430) (lf 1008913529384468508) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1400987) (lf 8264852999531353325596) (lf 1400987) (lf 1400987)) (node (lf 778333) (lf 81373255860236) (lf 778333) (lf 778333))) (node (node (lf 95117487743115) (lf 3473723) (lf 95117487743115) (lf 95117487743115)) (node (lf 1044931881714614408) (lf 963877534318641198) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 97926681115941660810297348) (lf 8265006123018195828766) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 90170020102166) (lf 1990851) (lf 1990851))) (node (node (lf 12013707411) (lf 3539313) (lf 12013707411) (lf 12013707411)) (node (lf 8781442908838841073806) (lf 1008923977362178134) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8560262142083443753096) (lf 7896161325630509187124) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906676909) (lf 107764488110136) (lf 15906676909) (lf 15906676909))) (node (node (lf 118209782145159) (lf 734172511369134104) (lf 118209782145159) (lf 118209782145159)) (node (lf 65424633258023) (lf 8265096187314162008080) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510330671253) (lf 101166881374235) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249001717) (lf 8560118003799113007142) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 11208351879) (lf 3490073) (lf 11208351879) (lf 11208351879)) (node (lf 10773348927598900822020) (lf 900809546275553310) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12685058221) (lf 7084360458003596869660) (lf 12685058221) (lf 12685058221)) (node (lf 6241820701) (lf 1153011673955860492) (lf 6241820701) (lf 6241820701))) (node (node (lf 1171471) (lf 3211591) (lf 1171471) (lf 1171471)) (node (lf 1417261) (lf 1008905279020367907) (lf 1417261) (lf 1417261)) (node (lf 14430052551) (lf 7822230229749414133804) (lf 14430052551) (lf 14430052551)) (node (lf 15638241445) (lf 7969741119849947774998) (lf 15638241445) (lf 15638241445))) (node (node (lf 99516071190675) (lf 3219847) (lf 99516071190675) (lf 99516071190675)) (node (lf 3691421747) (lf 6715317483540607893520) (lf 3691421747) (lf 3691421747)) (node (lf 14027382927) (lf 8265096213702441074752) (lf 14027382927) (lf 14027382927)) (node (lf 202317522370664) (lf 17181474884) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 48932092846101) (lf 819744752580083736) (lf 48932092846101) (lf 48932092846101)) (node (lf 9076653869361651826838) (lf 7084261376612771282968) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103366625961301253300994070) (lf 81372987424776) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17248886969) (lf 140750643134532) (lf 17248886969) (lf 17248886969))))) (node (node (node (node (lf 1597575) (lf 16510730430) (lf 8560226100085774745656) (lf 1597575)) (node (lf 237595) (lf 1008913529116033048) (lf 237595) (lf 237595)) (node (lf 12416639129) (lf 6715425574329711493144) (lf 12416639129) (lf 12416639129)) (node (lf 48934106603545) (lf 1153011673687425032) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 13490004103) (lf 3211559) (lf 13490004103) (lf 13490004103)) (node (lf 10847144912192639614982) (lf 864785690750451747) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1564831) (lf 6641602572536254922782) (lf 1564831) (lf 1564831)) (node (lf 141302345474265) (lf 972874286065451022) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 96217938911367) (lf 3440987) (lf 96217938911367) (lf 96217938911367)) (node (lf 130304812884133) (lf 954868685058244672) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535120437257) (lf 7379508373079091216430) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 129753378816036) (lf 15638257831) (lf 15638257831))) (node (node (lf 7822230220957885309060) (lf 774698303698001936) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 31339638464533) (lf 7822194185559232315408) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027399313) (lf 828747553654112278) (lf 14027399313) (lf 14027399313)) (node (lf 7852564533) (lf 17181638744) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 4630683653) (lf 3416479) (lf 1153040265016705092) (lf 4630683653)) (node (lf 8117414155484147122316) (lf 900805692213452828) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516123) (lf 8265042148516679974936) (lf 516123) (lf 516123)) (node (lf 123709622509721) (lf 7674737322161552801800) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 765696608578928779) (lf 3424565) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 15637880999) (lf 810743594935025710) (lf 15637880999) (lf 15637880999)) (node (lf 1153027620231119024) (lf 7379508364282998194206) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 548899) (lf 17181081620) (lf 548899) (lf 548899))) (node (node (lf 97316511015049) (lf 3178857) (lf 97316511015049) (lf 97316511015049)) (node (lf 97318524510351) (lf 1008916274136809539) (lf 97318524510351) (lf 97318524510351)) (node (lf 128106595147913) (lf 8265096203806836424750) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976939) (lf 17181229094) (lf 7449976939) (lf 7449976939))) (node (node (lf 87421443301511) (lf 954842291477176336) (lf 87421443301511) (lf 87421443301511)) (node (lf 6936804533563976614036) (lf 7379517363785671557136) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327135043605) (lf 15838576667) (lf 64327135043605) (lf 64327135043605)) (node (lf 13798700558169410289718) (lf 9076545771971115532324) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 4764803079) (lf 3408145) (lf 4764803079) (lf 4764803079)) (node (lf 352291) (lf 783713201077731358) (lf 352291) (lf 352291)) (node (lf 4362575917) (lf 7084324429206577840156) (lf 4362575917) (lf 4362575917)) (node (lf 778323) (lf 91268860657676) (lf 778323) (lf 778323))) (node (node (lf 11610988683) (lf 3375425) (lf 11610988683) (lf 11610988683)) (node (lf 1400875) (lf 819754099167117364) (lf 1400875) (lf 1400875)) (node (lf 13490495621) (lf 7896161313535881281566) (lf 13490495621) (lf 13490495621)) (node (lf 7315726437) (lf 107762206408726) (lf 7315726437) (lf 7315726437))) (node (node (lf 7748434236364146507923) (lf 3228021) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702701) (lf 6420151563962208682000) (lf 11879702701) (lf 11879702701)) (node (lf 14027366541) (lf 7822284278442500816950) (lf 14027366541) (lf 14027366541)) (node (lf 7449927727) (lf 127555697705016) (lf 7449927727) (lf 7449927727))) (node (node (lf 7896026202252887867526) (lf 711652308504789016) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104730989123407855654) (lf 6420169582758764707864) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002018649834406036) (lf 1098979474550980664) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17249001705) (lf 8560262118987189125158) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 13356032135) (lf 3473693) (lf 13356032135) (lf 13356032135)) (node (lf 15369347237) (lf 954849988058832926) (lf 15369347237) (lf 15369347237)) (node (lf 1564735) (lf 8264952078723155656732) (lf 1564735) (lf 1564735)) (node (lf 15101304989) (lf 1153040261258608652) (lf 15101304989) (lf 15101304989))) (node (node (lf 25840603750411) (lf 3457353) (lf 25840603750411) (lf 25840603750411)) (node (lf 11068316684945203691532) (lf 864791194952532022) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15503909063) (lf 7379517379178834346028) (lf 15503909063) (lf 15503909063)) (node (lf 16443547845) (lf 1107982275423682582) (lf 16443547845) (lf 16443547845))) (node (node (lf 117110136283283) (lf 3441021) (lf 117110136283283) (lf 117110136283283)) (node (lf 7717969971) (lf 7895909104260166680592) (lf 7717969971) (lf 7717969971)) (node (lf 13960265870) (lf 8265105225299742343240) (lf 13960265870) (lf 13960265870)) (node (lf 1990771) (lf 129755660517446) (lf 1990771) (lf 1990771))) (node (node (lf 10330573028832560988168) (lf 864780748853870616) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 31339772813337) (lf 8264852997332330070040) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804250415315) (lf 792716006916276232) (lf 135804250415315) (lf 135804250415315)) (node (lf 1153056760913395896) (lf 972891880533196880) (lf 1153056760913395896) (lf 1153056760913395896)))))))
set_option maxRecDepth 524288 in
private def p42517 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24fa8bcc4c709e2023c8bbc8f512ea21228bac5c122e725fc484c973121145c63b681270afd45be266854922db0124275516b812e053a8b4c98711a509e612d88f104f125ee24184a4907f25ec41f916792521a528b2c461094d458e231880689ab131426a44ef8e16131c277516192ea23d28afc6670ad9457612d8274a2b701bc059515996d62d8c0d88b5aa2af11a44035155898a1b8c28e84d4912b215c44a478d8f1a19aa8a9c39f0dca00f413b51518dc61484399514f880e22744ba88cca29b0bac05e8126a29705540cb42578386095a8a4c49f1039423e24b908ea28f3b6434a51458d02136c2b651438faa206a8a0c2210912068c123513189261f0c87dc8231035436e241911aa193118c33886871f1b1a5c76cc4a91d3324bc49888e69d1f089412948d1904a21d6249881c906b17e4260c8411111067e10f86950b7a08ba0ccc1990026067a25fc4c1088a12fa417c84b105b0034417882c87cb1f0c40d434186c24322043c97310e9021624e881e800b016c02e805f00b204a404380851db20d047488ee11e8a3cbc1a183e50e0e0012204c6e504e9001615e8f7d000a000415882b91e2e20d47ac43e580ae0af47be8265000a000415c82af1eb20ac41f68f171f0a1b943858408868304c402d805906823b8c2bb8e84868304c402f805906820f9474991011f190f961a080590aee15d474c43419db204c404280870252017402c8057000a00041a08f471d263cc41a182bd21ea3e2c1f282b10e123d6c78c88358dca10263998941128620bc41a889311a209d420482f709420dca1a0c05d00b243ec1a09131057a15dc74b434180ba01641a091310eb6015c87a83ed07d6207a1a0d0fb010e017402c913106860d04395875b099e015c74785030c1e207a747c53121b63a3a434c41f1005206624c8818907320e4434513f8c06140a89ec38b08b144ee3408570a2731eb4400453b899e14ec38e8502a26f0e0c1f8513580a6066a88dc4630951445e89188ce922f25d449f462f906a245c3174f8182aa077a7bfc94f11a13b6602d805d00b2015c1e58f7f22363a1476c8edb068643d27bfc3cb0262021c02e805f00b2015c00280011ef23a447a28f2f0686099415787070e4a1c7c1588f811efa3c5c37290db0e66445c4a0882f112609d417e855d1efd446e098805d00b2446c79891318aee3a2288dc3cb0262016402b90f522363d1c1a18e92a237015c1e590f50e56133c02e80592262446c29885030c1615dc6c591338ab619aa898c3cb00ae43d4043805921f60d141a182bd1d32436c74b50fb8262017c02c90faa2571334895512f899a098c02a802aa25b16a4335512b8b2613aa894c6810cd544968928732a24f182c33551259282448e4bb8892913701441de819a907b20f444d40bf845202fa489c94f122d22164898884a24319f42ca856ca23f09f40154847911e1a5c4238932a217442c442511d924e1a5a88dce8f1e860d0c7965119855e1c94394881ea22f3dac87a8f2ca22b0994157511382b60762888c15503b1419e33f9066a21f0bac1af8358a21b11ec11d510b930e249a884c18f02fa00aa883c179031200aa882c2eb06b108ee341823aa2071a042ee51018af215ec7bc50ffa1ce1a5a87ec42d08e60dac25b50fb9e8e3a2c2bb8f44a1f3164c7a34255844a049412a50e58446439287bc76d103943d6132872b055d43ce2c9856ca1e311cc25d485792d6215a86dc70921b543be329869aa1c7088c87148ef82e623bc433c94f10cd230642388c0a1db25dc47650eb924e24364c3890ca1d321ec49448af92fa22ba873d0791251244e4c38978922324c4489484190822442872c68521c711d411e48f191e2249444c50e18e7a155a834c68520d1437e219821ca1bb0bac85c50db800e000437184d50e66436647689771281435e3a28758a1ab0d9486350d3917e25cc4bf50d185d60d52867d06113054336060874d2181432e0c984e50bc9254e856875313021de4421c84312a542b623590aca19311cc25b50c7885a12da835c42320d54316077823ca187099c1348458a1830bac19350bf8902425a85ec8e110f725f443d4863a1421292422c84510c542ee23b82eb06be09ec85c85630645229e41588a705d142e613d8477064142de0ae8252917b25f445e50b589a219aa859c5a50bf141ee83d877ca16305843cb85dea15f1d4c18250ad8cf242ae3a9880aa1530e0c853c2eb08ee1162852c21f0cf208ba851c16103f9428683c88e0a13f11e40c184aaa13b11dc13d8328a13708f411c84790335426624184811a4d425e1bb83e0a12b106c10d50938cf22022848c18b0439423e11281c104a5423637f84eaa1172244844c9751139421e060813491d3211c4744935905624d436048b792aa22da459c987116542160aa802aa107089412a50818b52177a83fc28105b141f63bc880b20f7254483cc97d12f541de11084850952092483ac8df20e7261c442488d92622232838c0c1064d41be22383f0a0db1084835c471096d41a611180f320cf11ec11e50658906418e230821f09520334473823120c32114440505f843e0334118905d826a12b643d897d10bd08ee1118185047512ae111823a886b12b421a84aaa0b7087c3398461045d41661108689090a091a34dc0b104391a6634d86570d31415e20084810955) (ReplayFast.packedGroup 6 0x8c2116c21f0459136626284d891d70ff485f424b8442092a123c221048d0916110824485430974150429984ba0a62279c4c709e50a7612e829c8537097414d44f5898e13d2447c8eb111d220e475888290cb23ac43248d79262235a46ec931125d21de498887690672374419483b91ba20ea45dc925117520de492883691f7249447d486f924a21ba3a1c9550e8523fe4aa88fe90c3255443048bf92e622fa46ac97d11a922a64be88a891b3261c46c48c3930e230a1c0c94f070124764a7896c8ab325ac2ac490592d62412414c97510511e264ac87888e8725243a146c1927a1b0248dc93b0d81240e49c86c08cc7248c3314901923e198a46cc91b0cc5235e490866291ab247433145599202156245dc9030ab1110e46c84429157235c22148a991aa110a1c0c8bb07010ba645482e8906722ac174400d90660032418c831001920a6414800c906f20dc006483b90760032926c6d10eb148161119204a49719fc35351d58c6a47528ffc06b23fd0abe13282aea373098c8dc42758dd209d28c0c4d123014636035918c84af089412b4341891e0d02833c22320cd057e113815e85eb099c17a4237844608da11cc223047108fe111823e851f098c1474503899e140a1c7c269071d16d626885b484a30894128424f844a093a849c46f212548863939220a28712648a150f580fe43d2924c453089e0fc24bbc1b900550cae2908976853f1c3c12e923b053d0c9619284490655479e0b08216922f14848f3489d8e1a227448b91bca1531254854524782b6077a440c881088624c446c48f58722066a452c8dd1149227612e84c7113a23d414f84f30796179c0ef52458f4e4612921d14b248303a491fc6850ae148f63a2857c881712842054977807e454486c91e690e325dc438523ba2f61cca415c6e30e1a20aa8e0c6852381241e4be8906a3cf131437191e6a473099416c523780ba1ccc429922aa46b42f42515227898e489a919c78d0cd605742da51b782b219aa2ebc5d7236d135e26284d6a463097414f520384ba1c3c90151918e1a4642917c12b011d1ca603d826507da1ca2916c70d09e148ae01881f5012148a608e802aa44f17ac27952258dc246f24a3d0d92379214e4a38852a4471db4042453d80fa14f22e5c5cb0cd54886267807d0c1e140a8eec06723b9487e34085dea43b25b44a788a1012913ae02984eb0bae19aa904c05d2411486e37585bf0f4548661e8914f012925364b5894c8a8f1bd42ea854691a7261c4698442a42f1cec36d521581e6065a909c47908b147ce2f591f2a423237443851f3898e1c648f983cf23fd483e10680450165483639e80b2a417191410b52098e2e02543c087bf12ee22922f2c7d307e917862f086650bc9481e26684eaa3e747cc27952058d0608e2435c97510d51ad635a86af24070f3c14f51e380be23f647e8090812b097404a425384a6400a29ec71d099e14f48f151f3a3e623ea900c5670cd544fe267871b0a7a44fa8c9c7c30db545f647d917d0f7525de46e8970926f25dc49b86c0a2fb24944b7496592ea259204ac7172325024e049800101293e061018f808a8f13342a348ed90f6221a3e0d17d11d91ef63e086b70f79151e0298546a3ff097438c829e8a8f151c27548fd90a6237447e918ca3fb131c38a85e909e547ee24f8e8ea3f3251439951df879e0e8c8a791dea3ef0c641858458a3eb43b447b51f3924a228a36fc6df0e6547c6300866aa3df458449f51ed898a1bac2dc84d6a2db133c29b916ca3d718ec8f4c5a90c29479e2dd84d6a2df1bfc2e9916ea11b133484651e587b6477a428d1bd00be251404883f7924a21421fac3f5089a0fda8a9c25b22a5477e12e91de90b725ac42d51e38c0a140a8f0c013001e07628c1c25d053a460c04851df8e1e019c14f51dd84ba05440f483cf053e06dc450886d929e21b28edc59b0d4d47663e587cd03b90f261408193078b0f2422383c4a3af13dc30851d58cf61a9a8e9c1850d06177a8e8c6c10f7224dc4bb8966a1ef127487b51cf88c611b467941e183c23aac0fa8f5c83c307cc0fc8eb283bb078400d81dc90331f3440c51cd927e472e4ba89650f7547267db8f27074e3afa701cdf71c320e9c70151c7890a1a248a351c5a38a3acc7ae81e91dc947168e28eab03e23a8a8e2c1f703d63b728e1c1550329470601080dd213546fe4c088b192aa22c28dec70d0e6546ee170833aa3731c0c14751b78b9e19aa8dac58f236719c48d651b1817203d28d7c11b00550abe24b849b055d46b63a9907ca35712541f7502382aa076a810c8270d59407e80f90230ede40828d4c3fd1871251e46e8946a34f1bec86b482b8e6620ac49f427584b600e417e8274a34b05540cd51a383220f0a802c4290781400e05c8126a003400c802876f200145a6221916912f142de11290b70cd546760be919ca3430994394c729055d467e1b584bc91b7110c47588da918f25cc463519d8d0612aa12ac49b04a9466e2de8c24847b088c11e5199885e12da8cbc5ab0f2925764bb895ca32b099c176802aa2f3017c8bc519387a20a7a8c8c849105720ac47a84f0a31f007436d518d8e3213c626384f0a317131c03584f2a313225c4b0c94f12c1461e0298196a30b099439286daa3074224424518182ba18042da517f8b9245ba449c89322fb25dc425517ba112)) (q (ReplayFast.packedGroup 6 0x11ac0668230a77b40e4724850d20894eee08885010b014ee615483f4a76f19d43d0880d22e64ec29dad2a90afd4ece31e86a6a763169430f85c4a75f1f349d6c49910354eae10d87e107e94ea60c183c4a74f117c9ac5315889211141529314a74b165c2b646d18df21d6436887b0a7471c0414753a18a0216129cfc76d06ad0d6e3e5881a86af0d6c2278356a73b06f43228614a7370614902537788f24dda9ccc7cb24454e5e060856ca72b1d4c403539385460fd2994d32910154de63ea9378a72306142ee538f854649241aa538d91d2198a9c5c821093a20729c4c67f213d4e1e0748238a70b22cc19a50d5891e43529c1c5010afd4e0641386a8a6fb10c49be537f88624d729bec82709754dee238842309754d469a8897ea6f307241f95377830608da982c161260941ae247906aa6eb123425b537385c24b0a9b8c78f0b694dbe23884baa6db2094355536b91a622b418053698cda08f29b3c8af125d4d9621284baa5bb10bc96e48b9911a22e29b1c82321ed4d8641184bea6bf1124222844705460d5440783f0a6bb11d425d50e581d243929adc365097941ae1b4906aa6b30b84182535790421aa29aac7a121a54d4e055842704394d4648485c4a69f20dc48d534d8c8e476a9a5c11706a54d2623487a110114d1e20a84b6a68b09ac3a68328a687166c355533d81c64cf29a0c2eb06c6045c3b6849d06b14cfe13d83bea67b035c015533b90424c0299cc10b017d4cde1b6827b05a54cd6055821ca66702ac848533187060f0a997d0a110114cb62b6932b8df6481a994c8d713054c9e431880892170eb4460c8c112154c9615483eea6471294990d0a110154c7e075814ea63b062c2ef50d388d2434c404531b918e222298cc67f09554c4623d9310a62f16b40af5315821e0d4a989c88312154c4633f92daa1fb124c87e530f88de19e43a6880aa61b060c1e1530b84f60f02984c8430ef54c1e2d48612a60b1e5c1e15303886212fa980c59b0d594bfe03b802aa5fb260c46e8690a5f7124c8cc52f980fa444297bc753215a4bd68df83008833123420c84baa5c3126c97052f382ce08ba869d0d307594bc62298322a5df16a42ed52ed832212aa2e0c9090b814bae31e86a8a5d3069c1f052e7904e4b7a972c39b11a54b8e1bb88d2a5bf191c96f52e18226420a96fc67b0d5110b621692dd86e212fa439c87303f54b6e073823c90e721ec43952d985460d4a96bc67f04794b56246841709754b4e430888a89e7017428b8719012245dc27950c58a7e4312968d2a30742445a967c041254623c48f644eb8dea13aa842c07521094b3638c829ca4e701dc93952cb88f60672915c6e50066212c42491232112102413b90af08ca0b8491552c981220014049522b8e1e0174857923106ee245e24388ab867622dc45547c1806248ac3e08916a58f04a48bc52c58e1e1cca961c8d3115a0c12960c8d312f2201a4aac84910d64224425825d25260f3c0a886b9053225540da52bf873e09c2955c70325554af6045889304ed23d637788f4a577243c2fa52b98dc24ade01881f310a14ad617a8458a5671d2417a52b1806a0242957c1590b6948be0178059245d0ed60aa83b503354ab6302853312b14aae02a9206a55317f433551f987ee47e2187c30f08b14236029908ca54f241442652a387424a8a952c98510194a8e3768276a5431bbc26a47118e2200bc0989178a53f0e0c1f9529d84ee445e88b8406a5371c4c14e529990524a5e42a80d2a52b08248ad529380ce0f3c918527fa4fe2502948c47721814a3e075856ea51b06f40af528b891e41b2479c8f3107a09da944c5bb09ad4a1e9298890a50b215c418486d90da06da317d2270bd618bc47c52838e1e4a068a986e5224949fe8918276a4fb060c93dc47924f31a1425552778e1e494247ac04109ae09dc2db88f4a4eb22a446283e0a2ab017491549478dc6251c8aa527386a2498e39291148ba300ac0e581268b9717442e541b582a207a40da522780d2489a3a3c74724c549c634a926f91aa24a2936c155226949ae1c59196a4d30bcc36d52678e120caa92ec20d24b949963a4926381760bd2930c4910979497e3d685daa4bb16dc0cb525b89321162318d1fd0bd218c292cc87b20b5495e224823ca407019c901525591b221e2929d1612319494637187329f831b8c14f4fbf9f821f5c7df524f82fe057a919c6e10e65455601d915490b7216c66d81a31ac9216e0d381a51991041642d8104a44b11d425549138922093a318c8f9122618c2904c497049d47ce1c2815ea3071a1411c485b90b620c288cc41f07e9432e37d8570a11b176484650c580e61c72436c86d00193bce1e783d11de5228e41b88a2a17f41cc12350af8e1e0a72837c7230a0512e683784b8a13705544b5505f8e761f943f887950db5035606a802a930f2084356497d8cfe08e24bac8a5053925ce24f908292db219c006496b83b6077c24b908292b31cac281471d8e3a140a4aac0ff1059067e339819e929f42d491944eb899a13aa4a4c05d2305214628c8850927b088c84d493b88d6417a49cc06b23e524c61329118925f11b485749258a2a4892491c3d124111ad603386b48813096c20449218d02432a117c21f045d090e110824284930884124491f8d0a4312139c25b04e509c612d827084ef096c13b4231843e) (q (ReplayFast.packedGroup 6 0x164c2b854e38f76247448154e188f603cc19354d9886643dc6918d5107f610d446f907329b2352424088c3116630a4a6e8cc5093e4524a3e875b0f661f2c6ad81a707c2110419d94df81ee420aa6ec0fd0346090aa6cc7cd29b251f42428cc4a9b71d943a554d98f9a450c20f947d1ab630a4a438cc4a9af125c22c54d58342085a976c47925d9534e0d8868b048d534623b8191299f03cc11f54cd83161782a65c28305b9532633c93bea98f0e0c15183f0a98b1d6c19b54c389ba1c12a60c161297f136c2f054bda15a19e486793bea97710047b454b98ea63eb2a5bc453065152d639e8804860709ac18147d18f8e1f4436d54b39166237aa58c479095552be27b861692ab019c4aa52f788de4bda9f5c46327d5501e02e9406a59300e496447c18a421f024a3c511128d3f062908fc09057142c41551c180224702a0dc7ad2835525e3419496a8ff1a1ca3f5457a866515aa27c6e128155006376944e89e3017c278537989324de29dbc469276d4e762d8939ca72316a49c8530d80625002985c47926194bce23392f2a57f11dc98551558a5a4552944c03d257d00fe01f9288870309841c042e984be0ba2419c25f1065229e12f88a68ab313242ac48bb899222ea8efc1e923bd0a9e1af82a6a8e711bca3954798cfa51e2950c04125414b3603592cca62b0d9c98a53498cea4d2296dc47b25b54bb634192eca55b01f495654ad8922420aa55c86322ad247e111891ea95311d411d5433899e50ca4acc07f12b146e602a91b8a94f12449e842a7893a1dac15390d0a94b12ac11e80b92211528e0c7823ea8370e0c0c8941aa60b11bc33c887b20f208bc9829092a94319d40b4846f045d527e15191aaa93b16542c1549b88be128a47acf551e223d0c3eb87eb0dde23d47a98f4b1282502aa4cc49b024a093a393c7270c12140aa4bc1910f5a177a865d0cb0ad9039e0739376a92b03a49cd5493892e0e0c0e0841129231f341f9548f8d0e19cc34a520983aa4822a46c67d0b2a1a92a45c38308ee4cfa41ac835048d522612492d3026d25b605a803712d9521e34581a5048d52163118698a90703dc1245481822a420aa3fc61d21654b6624a92d8a8fb127c40d531d8f5a4c72a3dc1c1092e0fbaa3bc453088e09ec19152ff86aa0d6405c92fea5e311dc978547588ee10a413d92f1a5e24c2aa39c67904614ed63b487c9102d4da624993691ae61274697849f19a22f1c07e847f28e651d46b8868b0492222c430947b276a1aac2c38134a76b51ec24f849319a211fc24e8d2f178e03f4a3a8d710d160924445886128e64ed44099476a8f7124ca3993b526d235cc06094798b2a15c2a3ac49326d235cc4109474a8ef34bc6688bc701fa04d42c394630ae151d6a39849326d24bac6b9547389264da433e8d72a8e308c4a37c883130a202aa36c7cb102d4ed624993691ae6127424f867d0b2a4ed4a36856d28c6204c3555463a8c6160aa36c4510cd64cac2e488210d494ed62ca867d093a127c2288011001e049c2c1857f102641bc9da86a4a8d7014c2eb932aa8d31a1411e54678e96464a9b4c493178e163c24f849319a211fc24e8d2f178e03f4344824920e6249c9b48c890ce61a5a9b4c49f0926334423f849d1a5e2f1c07e86890492222c4308135018241cc493844526d21a5aa32c7630db5518e80180790af9464e3e49192a8c319ac2ad8582a8bf1594335545d8df21d12a2dc0330dca2142857c05d215d23d6876912311e9516686286f522db51548b654578dea14d403f92070e3a5156340912ca8a7448c13a54519b0e04ac6c5544f874e09daa26c4db0aad512e1e7829ea89336c46dd85091b69135637784d4a31f068c6cd44d580821352478c01f231d135626a88f122b9511ea238b6102d22dd2a23c17102d62d62435c89110d606daa22c6e309a943fe87f880aa887164c2bf494d929a1d82612c5bd07463092a1fc077287d51060e48216a87f08a41128343024d50f609f8da8a877193c3535439832e0f1aa1bc22704521b4c36a802aa8271764a0948939126454aa1ad08b22b913c628684f0a867089c114826500fe00aaa18c1ed012550be33c846f101550b683a84a6a8572384251542991622392388c5130e2125b64b68172a84f249c34954258f961842279c1ef0bd613caa11c4cf0af94ede0b593b6a8431b2c36a8758a83f1bc486b541d8fa60fca44ac89501a5506e20983c2a7bf01449ef5419939a18744e2541780a6470aa0ac227044601440cb5413877a06723a2c74523095046131826505a9503e26684cf0aa550361fb894528171c2c3995409850e0c82a03c1f9012150163788758a8070e841e88ade907b20f436052c9a59209d2a00c05b03ce022a964c89907ee4b229ffc68927814ff62678584a7f715e42b853f9815e15429fbc485094d4fd629b853505ad4fce3869178a7e3027c15482daa7df062c2138218a7db13442678612a7d719c499153e989020f749f3c4a727cb231c47153e38ce64bca9f0c1cd03a600aa9efc3bd27454f761788358a7b713342b553d9892e075474753d78ce64efa9eac4970382093a9e9c1c304a14f460e18e8ea79f125c0e8824ea79b19cc9df90e90d294f2e33993bf279343a434b53c78d3204d49e2c86512654f0e077823ea7830924183d10b0d290c0e183843706054e4631d9390a77f) (ReplayFast.packedGroup 6 0x23a486d8cf115ba1d4ca5e86db1b8231d43a4921291eb204c40788f50e7a118c3ad95130952238483c932f11ca210c23b88010c821924329827b257e554c1e28455070e0e142da921506521d34a2f880b0ef219b42c3856ca42b012c90a53ad818251ca997c7972a76201c404874d0cda53a247ac47707060fcc1f8807b04f64afc39e83bf0f5a1e9c3f69013281e0aec10088f4a0271c94132945d0db60bbc22c8329009650da47ac1550e7a141416e80a9032e088c22c9195099a23d2479c73d10011b160b0939687cb14141f286dd0d921b2c36287390f561ff4a8087cd0ca613541b98ff12a721d4c80984dd0dfa23ca26ac2890eae530a1f2d4fd0e7a0bdc28283e5100a1924329827b257e0f14793838509aa41a48c38f7687cb0f943d393ad102a372c99753ad900619043298fb91ed24eb40ee954b1dd90f9623b8225093e51f486183e50e421f2c3e6932f100a194c3b188f10db600a458b8b57143e077c20081a71e114e5e13d83c4a65f1c8423b90c308c61e5c3b186db15ba42d486d866d265d49a67d98fa70ede3eb219fcd051a325484655411d8eda027ca91846321ee488c3eb87df0f9a1f8412a951d09522384472907910c2047414184dd2986164c2ab874d0b06020c40580f7026619b49cb411d84aa43dc3f087c30f921f7c24e9269023a0cfc9fe8456823b508c87b87d70fbe1f8412a92690f921f0c3e684632a3a12a44709079023a02c4a079557078a0b64a8f82650db5555e13191932a3e1a6a08ec7c90f861f34231951d0952238483c88df20e654d408e83c52a3e1d64a9f87532aae3704aadc80b2326556633690b4aaaf2a345a994871435547e231874b0e9a202c2c986570cf219d42c180f720ee315c0c88ce0823b1f3424e826305020b14158940f06ba464c091811d286e00ac3a583850e9a116440584792a3d49a63e187c92a6a1274aab80b1281e0b7416d845704c60a041528359023a00ac0bb869a88af114c224845724d1555e3e691d91e823d2476d81f11862555662281b117fd554e22984490781554608c802aaa9f3a3c85b81deaa9b07747a08f531db6552e1e99549986235b40d28cceaa871e5c3d69542aa8f19d44055545870e1e52aa1c80710121d4c33a8d16aa831204254553f956a2ae436d48f39f8a3fdc950804111e521de43b88e6aa7334142008c0eaa632ad486194bd08f2294aa11c76d21ee54c43aa8757284554c6a9882eb29b643dca11c5932446508c3eb87c92a7154f62b985410ae154ee3cb87ad1012424c33a8c98aa7311dc24e952d2326115413183c0aa6f1274092910eaa6b1f2c0425533870a00aaa98c2890e721eaca61552fa61223923fec7ab0ff954b623b90a721860e1c36d54eb8d0253aaa95c33507aa090aa37c46d0cf251bca64551f8cae19e4a8f8c86aa53062ca60552782f600aaa92c5a30bf1211642288e6aa4710a404f55218362091a934d0c324d21162a8fcbed2282315aa8ec4850902333a843d087047d546e02691b0aa27120ca895519a17a10d28f5d1eb1af1545e7308f47025a3a2aa8ad14d200642e2a89c4811a5954460988e60a20b1274882550f817242e2a86c38708b1542ea5b83c6aa13116486182ef0db5541ea169140aa0b00840ef55038d0a3e4c2b1823c8f1f1e3c36d54ff8d0a08f42b18f46a9fb0dcc7aa54eb89b615aaa60c4db0c961782a52c75b21e7127c40f50ab8cea42aa81ec191047d38563b586da813f530404f44ed8d06529204fcd51013e13b4691874d1aa2118c86d88e1115e41e4405866d0cf219d463f8d5909b641a467d9359018243ca276c74d08c6385467d94bd18fe488c3d987cb0f9a356c6a484810952237c47088e3121a41e4043880b100e195c32c86750f2e356432484db0bc205840c28c290802069c2fd81fb09da020c39e85529c2b2be457e87550eae464c911409f9aa2385469190db11c241e481e8cfb013e52f463f503d9aa2118c70a8d2321b6238483c887b15f22bf481e8c290ca641a463f86790462424c06087970e7a2014400880f218213748c9935f85de1d2a860c5930add40f623190db11c241e443d94eb29fd38566a88463207a33eca5e8c7f29fa027e3428cfb0ea635442318af915fa202c40386750f2e356432484db0bc20614614857301ba44247cb8f6103f2027c70a503d88c64304470907908c64304470887b05d6536c57c8afd26be194c8348c7f0cf208bc849880b02c21e5ca8092230fbe464c40784dd0bc235642df85bd20761dbc81e5501900a1ffc39c9192a6bf30a49af94ff98fe19e4a50822f212635640b094e18f2e4fc632494bea6bf0bac1af94e0a1832be457e84a9090a12046628d49093a1f3440d82eb0e7a0d7c9c993f125b24d7c86081cb023203c401554fd930a23a425484811a9253ee3e69222a9f3120443154f791d2129aa7ad08b246153ce3458248a9e3121412454c187f63544231843511c222bc83c94c10e9a202c33c867518fe35648348cfb29b2348c9ac94ef818253b62c99144a9b3488c3f190f6a983354423183fb086a238483c88e5108622bca6c87e3298233ec3a9880b0cda19d46ac84db0ae615ac060858726b21de4691875b010953062198d5129b21fe43f7846307f610d4470887b185253ac63f8679294208bca608d58a9d71a14a74c0f329c9539e1618328a9cb)))) (q (q (ReplayFast.packedGroup 6 0x1db4a9b552b9b5242a2a6fd07910f6429484981610f2e4e5a99fc183267d503e336909ea7530bbc22c530b88ee0a243d583c092ef088483988b32a56234a422c845026d1b160df897686071b14181838326f21264231908f07ca12a446f88e120e622bc83c93a9044611e40c1930b08b20efc3cb82df04d620243368657047e0304a0782ff049203f4678540f925e32aa9d4d57d2a75421ea59953a8607503ca8986c508c612a4470887b115e41e484394df08f2060ca988cf10ea61a14403823f0f2e030418193a8aa6303f465587532afe4e9aa6fd57901fa54ea843d51308c612a4472886111c241e4457940f0d8a04a41c8811d29be11e40c190870ea6202c3368657047e41dc06093591971421e689858d0d0a421aa6fd51308c612a4470887b11be41cc09483732af2555c7a082432a760f4cabe87cb1ea5503e24f94df24fa544c23184a911c221ec24f82250d8a54eca98940f02c205dc0c39083214a295c8d7553b99e252f463a540f88c6544c25488e120f21b1443d953b078a09ac13188e510c204a41c8811d2aea163409b8083108622bc24f83732b1e2ae4633954b0cf20a0c1e1880b08921d34a33875b281e1dec39782daa8cf519c879558f8ea60b84180554b870a098c24f8ab90502533e8d790828d8b1b14909838326f20f9423b84630952237c470907320f24c14ab881832616533caa55571aae231d2909c49907060704a4846c5ab1e484c23b86c52b2b060cac9c0f3046d1b16a8984630952238483c887b2a761b14ac8cc5701fa31d2909d51308ee118c25488e120f2484c0c194cf10121e5c13d93a8a427544c23184a911ca2184470887b11be41ccac78129072204749098d3b197231d42c68243214a04dc0d081610106084a909d51308c612a4470887b20f2563c46f90732ada20243cb92130eb6202c37388b32b2252cc19d825d05ce562c0b0818b214a326462b8c8714aa1e64121955d052a47441e78f66a427544c23184a911c241e446f90732ada20243cb9213103e1f2cac88d4129e632e2909c44d24255646470887b11be41cc23187cb2ae21b1636290a4ab1f49f424f8477044a430ca8984632b1605840bb8187210646bc52b958da9b64292ac5d51308c612a4470907908c654ec9cb54b389060cf4a5990daab13127ca6f558788ee11641df82872329561614487ab078955f646f88e120e621ecabe55838f9a43caac0c74d101955fe0608236aafb55e4ab8955d2af7532468c55799956532462b5557aaae3412abbc1b9262d46be09091aeaaeb3254a648d12aae70f14a3b87970e9a201aab8cc572aba326aab7c7970c7616a48e954cf8cda533aab6c6570cf2092462b5523818244ea914c6791015027e08e809f2a4648a2ab5c48b049155a633a955fa0f2202a914d229295f34343a9946f24fa323a914d4af19ae48a4a7d924587064de46bc868b093234d407e848b0492222c45b87cd07e20a4419e875b103d48a6922876d248a488c24e9501165a2cc487b87d72ac6443c091c123245154061138385214d4916598955f0ec6540413d9244aac319e4237955b045d491605886530e7a200416c87ab2489557e23b955f103e113432980b104f64afc39e83bf0f5a1eac16c818721ea15f48958552aabf52bc66b8d631a6a03f424484772abe207422680b104f64afc1df879702c2060c0c58c8f1aee19e4237822f10f221f483989090492090c32f81a10b8a186c10d555f8f6612243e587df1af21a2c0d882491116222445b88c707c60a44aaf43e3866a11041f154afa11e2cb459894af0eda5592a57c49f295e503cab05501965a2cc440786532a02464aa57c49f229243cca5787df2abd559e39c87ab100154063d59500aacb089424f90a7070a452487987d72ac6443caa8c11f2aa1558e14381870789558639e955f816209ec16c53c3831a4f0aaaec0fd091653caaadd0cf2125555ea648c86aa9b03b4015554b8f2e2022a90c33111a54e1624190db05c24e1446f551f82f6063401554dba17a12a2a2ec1c12931508e83a84a8a34711e48d1532fa0ea092290ac45729b547360d88edc8a9702c40d0821887cb120c2428cb8823b0474a91809f07ca152c90a8373265e1f7c8e6521588c64cbc3e695130952238483c87d70fbe1f8423b945d257e09ec2298385078a485405882d90e52086a90ac81121861f7c3eb942306521d2ca619215232653a634090b4a95f1ca4498807704a1517622a9212a8471d343ab87552ab54ff6498807721054cbe47a881f089a484c1b9873d2399484e23195130952238483c92bf20d254ea8e6cf4b1e9e1dcc87c48f58932207a40cc641295d152e23191491032544c25488e120f2207440b844d088a4c14a7e854b0e7a194c99788048a971f2c8ec90691dda321c62b81b119350f9608e84632a46027c28283e5101e152c36387390f56200432086490ca613541b984dd0b2623d4a89954d09520894470907927fa19ac2b585b50dfa05641e248f58796473226ac7ab0e7213522a5c09f2a4604741f28813101e23d41b990d724261cf423195130952238483c954310021904329954d27fa503c16d85490a9615aaa07d273126201ec12753fd88c619b440587532a723d02909c3730a0a0f2c1c183f104ca1c9439e9213239b3d447a98f4b0f021c2c8e6944ea427118c3d39543130a) (q (ReplayFast.packedGroup 6 0x51c68d7824ea34309ec23b846f23424afc1df879702c2424c86790a4a34319e4237845328ee42e43a694709d2f13dc2be478b90f651ca054d013015211dc74b878b055212dc69a8b2d166204a48d08cd72a2a03f46c595d8a34311dc80984b7165a2cc411295d89d2f09ec3c58477096e34d474b82dd0e3e445403b807b049e335c07e8e8a9d2f11dc25b8d6304f61e2c69a8b2d166204a40388e971872468466b951501fa068c74295bf03b14686747947504f611dcadf95e12342420aa3ac27b08ee011402195c8a3434f848ca950e9d2f1e2c03891a1058243d423b84b71ac634d409480a5016235ccafa8cd72a2a03f47488e9b1d2e3a341e985151d0a082474a478b88ee12dc5968b3104f60b4c16a94751ac60e0c1f883ef257e0efc38d95bf00de1e2c379804500561b6c11493a8a8eb11dc25b9474abef010c05955f5965a2cc4a1f547584f60b5439e8d730b1a3d047948f4707a23d4c3ec94752aa6158c85c40a9885202a2a68c68329a157ce2bd8f86abe3004409355ef904612eaaf5c5b50cd551963ad8874895b51cc2568132a76b4ed4a32881cabd33e5c7cc876f1f2921ce2378873214957961d88458abc7163409b55ad82c20862a1fce8f2b5a420a922c477050e06341df40a9a0260dac13d8d3501520af415d95e319ae03f4a1f81e5248a43d449880771d2e3a44743945b1be950fe1b590131a6a578c66b80a901fa2cb4598812918725794aec943f1b15579669a80fd1ac6068c498807700f63a12af1c0a920260dac1128b2d166257649fe558783da393a054d01306d602a4ac38d632ba70e0cad7c7cd07e1561e8098d3519ae122c07e83910252427404f8d730b1a561c64794df10be221c09b955d0486020c6bc81a10c8a086aacac75b1039561e23b9594a13b404c69a8cd7091630e4a6e95e9110d02a6809836b044a2cb4598827b08ee3a3c84180752b7e03dc05495e32b5e561c647845329be217c4a88137026a020c06082d9213a1cbcae955e3a0260dac13d908308ee3a3cadf80a901ee30e4af295ea8153163405495e2abdb1cf416c55eba02604dc42f95e9a9be579e8348c8eabcb020c04495e385b21cf46b940a9965a2cc42c68d73015246baaf0c06f03bd537e23794de92af217c09b4865826e1dec4328956abbf124c25d558788ee1164ac381872329453603a914ca5e30a24978554d86d641b274fd0b901b6553273dce7b1c5604ac74f55dd8a0a1ccaaecc383257e11dc98587a72bb1468603891a0a4c701c493155db808a0f12aecd3a90db61f4415583f0a64b074499250138942404a3b2c49d0ec9575e3e6947cabab16f440455d38e9a1df2ae8c0f30d0a1d342b85013a0d2404a859c61f2165573e3e981d507e557360d183e0ab97068474755c9a172114c1df503d8d0640f291fc0f3247d571e2408401094d57160d18edaab87230c45990831d1e03dc0d0833508820f72a9bd5bf03bd53668c487a2a027404ca6c9013093a54dc1c1952b0f9a02141a283f0aa6f404c18182552a3a56f447095372b76562e1af8f40aa6f118ca9b50138852404a9fec49f27f9404e23b83032b1609ecae183830f9a126498592bf077e0fcc1f887ad0f4e055403d8197002e404c40f55c387ca0c0cade88df11c241cc23194df17da31d464394dd18ad570647090daab1709ec112830308ee127c74790c32b7e562c1c187cd08b24c2c95f83bf21e60fc417787ad0f4e1c9436d8017032d562e23b827b0606127c74795bf210601d4a8995bd03be1f2cac555bf870a05541df558b893e3a3c0d090832b1643caadec43509521184add558b86062384ac595bb08c2537aaddcbed0802321aac5c8e3010e238409483030722118c08e94df0af6562c5f68c951eb205840fe851703f556e62318808ab6f1f5440f55b5889a0e14a6755b3a4e615f2ad8c6450386085aa96c7ad03160f123b2c76b0eca54b2ad7c49f26ee3a3c84180ed2b5b06e48d755ab8f560a0c1e255a98c9a0872ad3c57329ca4aaa19fcd190d160cfa179c2f30e955696148875b0679568e3b1874aa74f50a49d355a189ee153aacfcdab115156763459076ab370334730559984d60f02acbc7b3244555fe173875d067555ce0c383bea42b03f44bb430388560c0a85dc12d1f250f26036807504290c0e93e83c9070642ec18184630546527ca3d81a103922ae424284a911be2384839887b048e1a2cab94ab9995652f462b43c982520e4408e90bb0606118c55c957b090212a4470887b20f2532424e939921ee1db4911875314ae294c3f087c30fae1f24405866d0cea32640c583c90bbe17842d684e30246115c2c2895906b92ae62318ab9156a3414633849d21ee488c24086790f861f5c3e484a911c221ec83c822f101605843a683c5050648548c9557ba97a321a2c0c4f70b0155e60d083eeaaeb19942b95573aaf6326aaa5c2692a6554de1af9290a17742ec0c18303093a088c85390a908c654dc12a951d0952238483c954aa8e30304a385565a19e51ca85dc1290722047418190bb29f6120424e82eb08ee118ca8e8b13190e2c5c6b382250cf255942c690a70eb61dac3b2838720fa1b6c3a6828906460d2484150bb88c612a44708129072204741819537252232542c690bb1e8d4a4683c887b0cf251cc40580c10e9a4a42aa5c27b2ae554de1af8302aa63) (ReplayFast.packedGroup 6 0x4d3ab3cc29107b920ee0b1816d107559de1c591978f4a465ab3ac0f101be00ac883838903764c5a19ec16710e50ce619e843d067159ce04f8c7f297a33eab38c32705be22a2b37c46f0cf2087c443888d20f2202c849874d073a0c9c16f8442acdb1d342b7566b90f641e485283a3212559a63ef87d72326138c38253e7a7ce23aab33cb31165a35dc8c9966589c6456ab31c6f30f61595633c9654acc30e9c849565f8f522012b29c16725e621e443e888311a622fc4c282df2ca55976233867702e208ba1d8cd171aee0ec4a64565b8e96596a9a2c469100e4d141d5565b8f86464c1c784e302ae17829aac67902e24d52b2cc8e12caf120425350cd88de19e443d90792199595697994c9181d594e1d4880b2ca309ac3a68322a9a71224a6950cda8e64334405564f873a03043a688d305be0c9ab00c87b045d57d643e88bf07514c6e0d8868b07c24c6c12355ef85c211b4afa94c8ab771ea436d52a58cf211bc9529472ab33134426685daaae704bc703556999ae30e40d18d62aa8f117c180554388be0c12a7fc3c300a20f023a3c2812ae5027e3a38255013d47360448136a2b71a042b9409f8e8e53ec04f4ab9a97a343243bc8df273241cc19f43b1a17a526a181c87703fd027e214809f2bde0c0c6828d6308da54743a995f909524bb447095691ad50c0eaf7830322b611b455c92ed0762335c5ff8ce12a3a10043a9867526450ec655c92ed08f2088c8ad846d013e57bc1818747093a088424491cd0952237c470907320f2550c342823d09560304acc82df08b20ec4a7f8f1305f6202c32b86752282310aa7fc46d08021d4caa38c42a39b12242368c391aee1d4c33a880b12f241cca4393991af12ae68ad809f2bde0c0c3a38ab92c9a53fc911939923b24734b2754ffa97a56ea8adc3032bde027c1c881291a1a047409494ff181e32acb0081a31c123b748f0915a86070c0caf7c747093a11c4af7564f993652f468c564da97a323ab25c5830b0a164c910564985e2037405f56478c4a35e2b22c2fb100d590e60794bd17d9590637b86f307895806b008c0eac7f069c0d18ce2a5a74b4c121563d89b6440a37cc6f90eb158ee133826506a94f7609193dcac7311b43a9892f2c6f46fc4035631a6360f7270ac7671c29588e2d486370d02136c2ed561383a2072c01553dd86ae4f74156802aac231a04b0c5539809601341e2474788521d1a959c0bd25654e9e9d394aea7871a1423c93c2aa4f16c433554ffaa723432a67d0b5299d52be22f84a8a83b41cc4598243066a068414883ee91eb164c4ac474791ea11e41118747093e430ca3b88adac56549a3a3c129013e58c41b996132c4623d423c822306063d046d3941d05c211b43a98f4d29fe1a142c3823d28c603043a38813125e1164456837507065844a8e92c2a83b027c6868cab21b654e446f8383093241cca0e4303860652bab1ac8892c67021c0fe5527a5da11e4111868524fa247c8e09526a83b122c07e955d048634640d0941cac2723d423c809f072204a467887532c620dcc69a8f4d023a584ca7f56319046588ab17c91f2a4f549ca58562d8f2e05849d855cf892e573ab15c2230d0a42d28d1c7ad234558863d686832c4158a61df87010785588eb11809f025253f2a57c09f295d589e24b83f0ac4b01f40ef5325892e4c92a6bc38329ad566645795991151588e47a84792bbd58860c89618ac2f1be486b5615911a110ab05c2d505ba01c488a5607a5a604ca47ac09f025223d46338c752c2a323c18183731e8256ecb05938509320a44ae955a58e760b6247ad6072c2e19e483281292c0e1284181809f06e63d04b0b848308c254e425488df11661264b0587cd2ba6569447a5607813e5854b03534f852a0a4c9a7561f80ea0762b0ec17f0785586e41195d6ab330dd4acc82feac2b11c4b0a56198c7242028d8c04f2361585e04f953aac2b124caf756138b1a34eab08c3750706234c2438d62aaf70b84abd848711a5583e249937b90464deab06d0a10951582e07b80fd12e62ae2b04d0a12125581e69a95fd1a1957ee17080cd2bf55816340856aac07163409c56018112344aafec0cd05c257f2acac48b1166565419d55ff87064de2417c82f012157f6a6495fb90fe22c4497555baab65322afcd57b1a094a9644192a4abeb121c10f8880906b1a2c41a55e785d60d7c19150a78cee429aaf0c1bf04a14a4633b8461214f05a4117509d802e00a40cb40a9892212ea04fc0a9093a027a809c0db017d027e21490130152124c24f84991ac6113423b827b257e0efc3cb809f213912b63e58d78813f058480980a9092634d424f8cd701fa11fc2278477072204a404f818b0306429c6b98d77191e21e443e88830cea11bc8398909130a0924406865f0e9a171c2e283290a46030425651a1a35e0942853c1610306323c74fc46f21490d062d787c50f4e5512054c4292bc202a4a9580a90eda404c05483412bea578417583591d3e335c6b184892a6a35e434592909d3f2cb45988225214e0a9474f91a1191d4a4666b80f70492221c94895e6abeb02a4af0876d21a157861af80a8abb345243f190f2ab933cfc1e88f68ab7f191430b55158a1638fa1a0c4250681543e2bd8616a52311bc9484341868202a621480a89d3f114c1c28e9ea8ef3a3c03a9082a8eb11dc0c680ed046d))) (q (ReplayFast.packedGroup 6 0xc2eb5580c528fa119c10f809f2d020b7c18682ef0616590c43d906111c25a3c1bb844309025a8ab21d68308ce087c85296672a2612a446f88e111a641e4b2156b390f221ec83088c311c25a3c1bb88eb08865a8e2438d34ad1f34b486d8d6295734524a3e8721093e51dc747835b0f86077c3b1802902aa1b6c75f827f15721ea48e45681a8fa1f0c24f822508b25a3c1c74ea5843e127c11290c3018a5aac04f81291d4a2bf46918d5108de120c08e84a91aaa237c47088e50b1a22cc43d907910c25a4491480c10e9a10743e690f30eb64ba446982df06520ac413e83f52c26070405f8c29239b03dc8e64ea5818a127c3e690f3083a5a0c75281c107ea0fcc158845307120e2c3b1849f044a430cb5186c90eae5a02752c679018a5aac24f87cd21e61d6c20e83cb013e25cc74780f703965ac495988e123864bcc44189851d49470e60e90db18713a96747947708ce48a4849874d07460e848e18579023615c42b78681226a44bc75251c3862a03c48e18ea4ad6319e42338f672d624bcc60e8c391432287424190db2966237c4708717116641e4abf922921261d44a71c79b29c55ac6233887910f6220c45988e1130a10d491490931a6a2cac59787510e9e1e6c19c871729c55abe249919f88e6467ab56c3ff07c15aae06296a988e60dac97d56a78e9a0c92971c48725c55a9623381672bea4bcab51d6a129d22d3ab50c6db0fa21da440f569f85221d6c19c569d88b20c841c4827d03295a6e3c985b1071d46a69c291a8ad330e2c1f843ab86ee0eaab4bc5b30f295a4e3f09692ad2b1e846c053e986ee4fa2b49c7ed0f295a46a398c7ea41b483416953e987fa4fa2b47c15b1d1d434e3d0867502d6434a0fdc1a103f55a362338ab921495936233964d18615a2e9a48d6aa89b1cf4324944ca68f12349a35651a56656062198f68875f2034b2883ae872b41e42338679214a0e541d19580a6eb1074239836b26e95a263408789a14a424c0b08788ad0f569c194568582d63262b41d65d219e4d22b40d673065159fe201923525e559c663f8c8f08062fb2a7bd2b329ed0e5610f846910f651cc85280c1072a59c2b3ec579049d59ee95995c0a5d311041ba92e8ace703c406f961328e1431e24890c6a33311cc8cc566b87120fcab2ac63923d159360b390a4ac870e74849563388e612f219fc4c7067d57ee1678800ab6f1f54911557d81620862aafc4331e8151961fe8f40a74716346b948f5868a161447a8582a6c305c472b404785aa011c16d535ba2920d244b941fb811207ea966c48f26b54b0e24c95b6a12f128c84b8d629573059c0b88c42914751540cc43b187320bfa19fc06b11464b32062c09f067e31fc2348c670762315c06294fb190e122455c964d0952237c9cc9073242b534c64d4ab987620cfc9b180c483531cf416d40c598ce1d4c04f8c7f08d2315c1108a5514a231d4ac882e1091621dc647957b190e0ddc90a844311524dac9618979111a22d4137826d018a55b4121957f066a20340d4967a90ef436c83b88e10cae557a19fc33f076252f465595fb1a0a12242378ab91a1a21dc2544ab9a6c60cfa3dac42f26c11e263cb9618867f0ec4a5e95fb19e2027c67d8d0506ee04a419f93a306e62ae49aa8da92afa515468b433f892632ac07e809f19f634141bb8489156e2acc2378679043e208ca32835b067e3464443888b111a21ec83c88a9116e51cc85282e505ce0ce40648163052a0a4c41b85a70f3e1e6c48d45a7901a1d4448d87b50b4e1e22afdc3b1297a57eca7d8cab090a027c67d8129094211bc1b995fd8952238420e92b31e8157eea5e957b1a1912e61b282a3082a123441187cd097157e666283fd199d57be14880f706a555ee24c87cd21f5555eb19887ca74734141fe8d0ca70b0ffc2018d62a56711bcb3550878c361782319c389293d0ec631983b1191e319c3a9967308d2421cafc837707fa595c46f88e120f2202c32e957b04aa31d2843c3b1191e319cb398129092e10743e6881f210e0704128939307ea03dc63a82912709421e6478bed2106100c7a0834906e52ae621a8ab8876359cc84393a308de087c04f847d044a4acc24f8ab92bf2120421a837711be23849aa88d310f641e41d882df214a424c326868108b205843cb85df2a7716b42d5838ea7472ae41fe95f8a56711bc55c95f92ce60ff4b2b90bd2ca90d361a692b2a10f125c20e93a303821f34128881f27260fd407b8ab90eb60a4484353a3957259ccb2a887b11c210d420196428c67586c3194047808e4e8a974c3f112330a4419b48c985c224ba319c42f04aa54ec4118d0519e2121c04f8cfb18ce124497484bf27fa4524a3e89731d1e1ecc07b81a10c662324441898521264d243cb83a11a2e3c9c32682c71009232623390a52cba05841cf8d170c9a1a6c10e8d130af60b141678f171e36145478e463383ca121c04f8cfb06ee119c10f8ab715663cac1f08293118a232443d88a910c24294b2e82e502c220ec68b89190c9a3d7410e86330106578a974c09f19f60ddc6338c0f2caa0ffc43c88c328fa0d6c3d992e91a3154ee12a809f2a76348cafe8c7eaa77208c2368255085e555c1bb953b18ea0b842438753229225cc3ad80f7067622d445790791152567cac7865d07422032a9dc3772bde54eaaabcd2d190e57ecaab567b8f36) (q (ReplayFast.packedGroup 6 0x221caae84ad11190e5643d83949c43059c0ca8ea8962f34d466b848b013e354423386792d0635dc4a89473214a4bcc0608c392cde2234aae94e292a3027c6a896831aee122c07e887920e655741218d7903421f54b2a48bfad560c2c0629589013e35447108d6306ee34d424383af1aee4ff49c288bf29ce0fec959885f12a247ac16d87df0fd643cc3ad8b16a9cf027c6a88d351ac6121caaf88bf8cf2358c1bb8467043e46a4b298c38875f19e4233821f0f4259740b8887910fa220c46988bf130a0b7c1d753859c421a048a4875b1a6a358c243809f1aa20ddc24f822508ce087c9c288aa9c43562471054e38faa35e2710c49f044a2cb4598809f1aa234d420e87cd29ba43cc959875b116a0ce442882910382492461c8e2102ce5a7475454dd883a3d029d1c0df06514d16011801d024d491e24c96a10ec6207a428c25101ee21428f5c08301624e8c09b5097901e4d7c3e84851a1e65a7c1fa430bad56027c185885118fe323c62b959107ca118c254907711be2384345907320f2326c7eac2432692068464c886d8f965952428c86d2d5604a418580c5013e11bc4288cc51a4635446a480fd091621dc08e874d1aaa12a42c688df11c22394839897710f62184a6e824305be5a4485281371852068406081610106539c10948518cf211bc436821f2d560c2c06283e307ca12a4b3f88df11c221ec83c92b328e642949149093018203243a6879f073a234c16f8329058a0b1c1618e091ebe04ac09888511d1a3d6c2bb8f5887c719e4237821f1a6a2cac5978d6319ae0ddc24480fd2d0635dc34083e30b4e10cc326888d110e222443d9079256622a44639473214a1e2491490931ece3d7417282e70192058c6bc87510f3617b49a783dc911b03f4121955d034247aa2d3ccd71ac61224ab48c39048623b497943e381fa358c2448377165e2cac33c846f043e1ecc3e58d792aba06c4443888b111241cc446887b20f222a445b88c711be51cc85282e505ce0f8c84b80c902c60e8c14a8293106e169a436c3cb06165aac04f812908de3f5457b8afb198a348c6a880fd091604746aa84a920ee163446f88e111ca1a2c839887b10c2090cb4890a5026e054402d80c30192079c4364fd58cf211bc24c821f061603143a083e5095259fc46f88e110f641e49599473214a48a484980c101921d343cf839d11a60b7c19482c5058e0b0c7048f5f025604c44288e8d220220f63e6881e8e8319e423796ab1a6a335c07e848b2d0635dc20e87cd0e82429497981611872193410b869b043a07246b980831af2163434594888e83107469a848b01fa21e44419073130a090caae9093034235e43cb83f50c720af4400430b818a5aac04f830b14ae31fc63a8c8f08c6120c25488df11c222cc4619079269232647ea8c870e8220f487991cd8eb6110e340849f044a110c4b94fd5991e31d404f841d0f9a43cc3ad8fd5038209441fa80f71fc30a44a594fd5893e31d46478463090612a446f88b321e61d6c97483cb11c241e445e8c7f14aa294452b8225218659c44b98f672b3e03dc16f82e729661c5c71093450f3e538a752c91d0f75388674781cb2ce50c2e06296ab013e04a475293fd06162bdc57d8d231aa235242378487023a12a46aa88e111ca163443d907910c2210cb4890a52452424c06180c90ea21d3c3cb8e211faa43cc3ad877b0e5e1cc47eb8433100219346ac81650f324d3c48d94b301f620da7ebc09f185247344b94fd58e9e1d446a48afb15ee2bf440787e1107a1f7c6ac81650b7a1e649a78fdf0ede3f82710c46f013e35446a48d23090e12a4470907924521d3c3a888df11662bec57b821f22921d6cb4082df11a60cdc1bf837d269d20f624f8225218620f422c93a9061a0c24b34483d8d02491a3a0c681090e127c112914928fa1d6c3d988eb03420944221c0f7270a0cea185c0c52d563a9423393fd043e027cb41830b107a10cc22190f30eb621cca3990a50182030c06481632c86544c25488df11c241e4959922921261d343cb879f0f360e74469825f05be1d0419482c5058e2004329864d2d1634fc5a692ab1afa4d3c7ea8fd70a4a3882b21c43308ce4ff410f849f044a34d45958b2f1aee358c243864d06ee1a048e1897911a64e1616f8459248f54ec33551c382c6119c91490930ea21d3c3cb879b07460e9c9a78801058e3eea439c87f10f6220c42188e1130a424c3cb8873162f10cc6bb864d10021cbc39e93a30ef5110e219968308ce027c3d9880f0fc21f5c2219473214a03040b08b172386544c1bb8467043e12a446f88e11186234c83c88eb05be48a40d0874d04320b1419451c3893e08948618b31238635da58bc49f044a430c04f8b171ad6470e2f0921f09c654ec9d4919288875a0c233887b1106418447089852d1e48a41bb874d088634d4439d5130951110e10f849f044a430c04f90db090e2cc46bb844305be596c22c483d8cf2119c10f849f044a5aac06282f712e651dc74780f70342590c879875b07525934979968d06ee30748e18681090e237c47088d320f20b7c3c4924708b10ea6233887910fa21ec44188b3117e23844c291c32d1e48a4849938502ce415c1bb879f0f3621cc1d48d3516562cbc01983390e9e457414a883cac870684233821f093e08943d987cb03be056c22c93a923ee0b7c18696b32c85) (ReplayFast.packedGroup 6 0x4d24850897a884310849b7556d88f6564aa51c68308f603b4a5155698d025392aafc4911d1d522607e9488aa43059cb4254e7a1961d62960c46505f20e841c992c0a9c71f4c0ed54cfa8f60d0c9ea43ad88ba0eb2a62c70f0e261ddaa59c0ef0471519e22e845f19f5519618e8372a7cf348c1fe8d2ca7cb118c40553b18f8a16bc3085385a35e57840155261921a17da905c16b276147ae44488c72351473617084651151470e23a9260a3530ddc1ff95cc901b11a440650d18d861bf4b054fd787fe0eb27eac0110042066a598d079100e2ae645788a907360c024a8c75308da41e448f865d1015247e170846d115e22a41c9958e90e710bc25d47418446430c342891f216e533a08ec4032a324bca062c0c52d56047443987410eda254423194fb06be027c882953501ee2ae4afc8b3107fa56746ad4b31ab3a35b255cd51d08c6129c46f88e120e641e4ab6880b1e823d3c3fb876f1e952546a7d835f013e35446478cd71ac61db42448377093a54d48688d790522534c0d8888711124acc46383dc911b0ddc240965727ca0f7a439c0c52a6204723a0d0f7023912b61fe942c875341d4b2b430b883651ea08ed6ab013e047463f8c75191e120c1858c572b22436c46f88e120e641e4256430b823a0314b55830b0752027c63f8c75191e436c47090792692326446f88b30906294c52a8a5114ae116c22289731d1e03dc0d0957f0e8221cc9fe8c871e520ff41ca82951e82557c3fb87f90fde2fb47a58f491ea21e7c3cd893523a224fc312940a90e7423c20e96711e811d064b9868108920c64189831b15724fec87943e3883a0fc21d4d47d0f66323c63a8483013e31fc22d84452bae321cae58394823b0c2c225845b2d56027c08e83a9198a348c6a880fd0916436c46f88e120e621ecaae8243214a356c0d0816128aa35648538c290866482a1d4d6ab023a031418583a907c60f9422d843316610f8eb55811d07c65aac18596831aee34d408e8cd709160ea43a087cd2abe2234428d2b3110d0ea6225845b088a111c1d4885107ca56f446f88e120e621ec83c968d2c9a19e4340967f0f122ffca698c4490a30ea41f287cd083a12a41f983f111c20aa443d968d0d0251540ed85a782ba19aa1d4cd351872335c33c80fd25e625442d3411d818a0c2c22d96ab013e04a44b980f70752348c6a8811d21b6355447088e520f2218442192290e9a214409b8fd70106423c9fe8af915fa11242198fd490a316346aa43a98752423c42880c50616116cb55843310e6544c598c4a911c221ec83c92b31e820c4c56ecf131157598485248738866423c9fe8b31165a358c439955f15ba3ca41e88f5290e75a0c6bb864d1a6a423c6b1848706ee2cb45988b2f165610cc9fe897301ee087c224845b06260c6c55c90f30eb621cc4559473214a0b940648161238608744c0886123d50ea61858445088e5aac8e684451d1e06844b980f7018a116cb5582f70752544cade88e110f641e4b26947327d2030c064825d0cf2429491490932cfe058c3a8874f0f36307450e934e87533a3c0d0821f1a6a358c61c867906ee121c8d492f310f20ea446983312b8547361e5897301ee1f3420e90f307e21d6c14891cd2d6252cc2018c1ca39b34d419c96b1256622d27eacfd505b6425e18982d89fab1cbc39d877b0eb6519a58bd2b310bd2b76224880f0f921f7cb05827f063e519a55cc80f0e9659a2428cf550616111440e875b018a116cb55809f02520c4c4288d231aa2120c08e84a91aaa2384472858d20f22184421877b21263f5caeb872f0f2e4ff421982d9100a22fe1048e8e90a30c2c062845b088a5aac4288e8f0342206c3d995d72a260e54589968f1572594447048518616031418d8319088a5aac59695d715722cb4598881b0f8625cc40e8579276a50fc273856e872b0ff49f3430bad56027c1ca8c7f18ea323c241845d0952237c470907320f20c2c62b9591095b3f54ab8430bad560e5418580c5013e31fc6478c7508ba120c25488e120f24d2464c88df116612b4b388f412bb210748e644ad813e31fc647845d18ea120c25488e120f24d2464c8a57086622fca328c8688873d1c1d7c57912e50e56185809f072a11841d783e50886331469180fd1b5212a446f88e120e621ec83c955d0492356c32b9455045e35640b48c29212616f43228f4888870e541d7830b018a0f9423084ad09510ebe1ca830b018a0ebc04f84431a92348c2418225093e430c230821f0952237c47088b310f641e4b4890932452030406180c90dce1d34193832505be0bbc13f88d306fe0df457d8af715fa464c3a790f3269e5312221c09f1a46120c04f8afd044a127c86184612bae12a446f88e1116621ec83c9691245203043a68327064a114c176827f04fa425cb09885105660fe21d7c39508c20c2c06283af2a26110c69683fd095a595a221c395075e0c2c23095130952238443d88df013e4accaaf8442895b238483c887b11be087ca3990a52126593c914444391664ff410f964d2d1a3ca41bb952108850ebe1ca830b018a0ebc56e96831a7e12b445fc7cd08360704112849f218643cc1fa83f30552114c1c59675064e1d5c3a244ad983a100ca6e43af88c2120cafe4395813e5aac6a88d350616031445f8cd701fa2c5c33c85a72abe027c6a8848b1ac60ddc1d78d77072a))))) (q (q (q (ReplayFast.packedGroup 6 0x3e1aba0c7df1c39453e8a791fea08f5d04823904b0a264142823c5170a52411aba0ce4f1c96143c722573fae7e393c0fb8dfaae7f07e40f98ed2ae7b0e7c1d08ed4ae77148c808573980664b42b9bd7371c9e143481f57378a12145c71e478f8d021e3c3a5844f10395cd6019808eae671f7c3f38f68a3171c648c557318f461adc9495189a31209da766c3a71d995cbea6d905aae5b1874a47572ba0c2416ab94c67d25d55c9e34085da84f309e426c572581d60dbc19257238a1a07b482592211e1952ae22e8753295542060d184892d6d18d633d86352101542e23b827b2a155c8633c869121ce424a810c65120415c7e494971d90f641e4a39942f2cdb0304b36571b9d3e23b41235719a5e623b4a43571788c61d4c99094aeae2b1de4421892cae273a6434c5711844a5152b4bc7690af94d469a487a126a1574e233822eaaef23a421a541b8826574a8e0c2232381092e244824a8c67106c319417982f255daa00c47928354f8e01e94008ecf119c9f1438d871a5a5a179c76705e55c3e0198f18913b01ac44e52ffac764bfa994c4632651174603a85d0a0bf1cdc82f50ff8ce243fab86ca850c462772b85d70b1ade18a4619570b8c5a189c61a56ff88c25bfa9f5c48127d556d630295b4ae131bd429a92069c6f38dc28e8e4cae0f11ac118570588c6471ab81c45b10155c06b808b3d0c3a2ce2a96c42b2a595c06310862716915bfe91a8230a51b05dc94656fd8ce21a52b73c0fd2d155b962429486a0e34c14a39845320e145962429164ad835b045c2567581fa55aaadac07d0a05006600c800f01e9402672a8696a00f56d45b3862317a13fa6b7296749f9b40c471b96e71c99248e7f48e291f9a40244919006adf7113422283c0adf31a64b7bce9908695bd60ac8196add3098cb7456e38c961552b0ec6530aa956d631696e2850f07e4968419388ee0a1c1e083c504d2064cada428788ee048408d8263050e46bcaa5961ca07b11e481e524f8b5a493ab79c08903fd40de2929036a9af0894a6b56f1a5560c542b756ef81e25ac42b75675acea2d9ab76ce0f12463cc2b75c461046140c6818903b0a1a4122b74c26706455b9e2858e40a06314642929030adcb18b43138b689057017c41556e38c422daa946c5b125191bce37986f707815b8637a9206adbf19c4b6b56dd8502014c1e256dbadb630d43118d74adb718a430e8c36adb343d416c56d788c6451ab58c0552d615b565ad8629171d5b4e3f683c4ada30e141c395eaad9f11e4aa583c30782098ca8f56cd88c64fdab65c7290c215b260d096b6a473098c91c56bb84c65aeab63d4d316490396072802aad8b12641f7524f870a493a946c38525190c1e344830704895b0e24284a8ad832e9ca698bac802300440078126ad7f43cc24f92211d1d542623b9508ad7b111440f56bb84ca0b4a821d043209e1464723510b9e260bf47b04e9387f6129a734c445077d37d66fa8e93221639a2b5cc1b12d6d442e0958e0e9d2704b40978df29cab442c1234df59d2639540988df4aae73a2cab98f46ad6f1a241838246a4b70e0c92d56b58d0e1a52a25c06728955ace0c38177235d5ac623b804f00a6542aa88cf472a22381ab55c3fb04355a9e23c82232a67430ca998458a143428421a56a3889a207ab4fc7972c1b118cb0695b8a8d303a4a3453eb88024faab4ec689090a5a4634b968fa2160922b46d42d04915a2e24593fe9f9f3f3c1e78efcad0b1c4c8ee53c18d1212149e04ec99d8e38ac0f98ec8ad03237434c4ec79fd638940fa8ec6aceb18a45e756738c5a02242c5852e908b211421a56718d0e17d2b37c46d19d1541600c9504accf0db405581470af2053ab30d65d11da534ab2dc11527a5595600d800f0339593624582212c99092e34581b1049556ee3d295baaca703ac2cb913aaca3125ca4055a5822a25ca914c4451035470e2459486a33f066475450a588de21ec83c947324520304b534873a5ba43dcafc8baf23864ebc5e28bbb092621cc5c98b81233e2e8c17084670442121c1bb86790ea6234c9b5887912f220341d390a4a3874ebc5e28bbb2b4a5944054c0a9238556964ea89d110ea1d8c249881b07fe2db4ad29192aca32eec5c093af178a10bc87b8baf13aa2744249881b0f6621d43b1835b23262f64b288b6d2b4b5694142943eaca3087c2438377034e0f8446291cd21e22e8ab27c4912901593683988c311a6090c19783dcac87433c856534b85464d2aaaac1c5055a0fd2aa4d5552a9147ae24491eaac7f118c83b53918d064e421c7d345071e1b6aaf8c06d2be202ca96cc41d0546492496c55f9abf23d52b19c07b22294bee23a92faabf343dcafc812906e641a406255fdab7a587aafcc0c510e711d42498872aaab58fcaaa55ab885256aaaf0c6830bb93e060768181046d0e5624f95d706b6077a0adc481072902a6a3e84750152127c74783e728ee25cc8a4822302b611641a691f7046e0d6c7c055a5a8fa1f0c219908f229225cc939849f287e4ed405295a4ab9b3984703812b1d15570e2499632ab7b008400d81268f1f42d43c7866a871f23c4012812682b7056c1c74791884e0a0405282d2871f1e441c7491785c2245aacfc73b014a0a1416c559386ee4c6e244931aab2310cc10d5571843e088462b54b38d0a0604a594633837618ca9b7c46307fa) (q (ReplayFast.packedGroup 6 0x411c5a086a30cf23f7459c85e31e1624a480786970b0e3c32825d0cf285d403e34495a514f5178e82589290d02178a7eed04716821a8c33c84cd1fba3dbc8288929201d414643d90791d3e16fc849504ba08e2d0433c900f8d321a542c3900e9fbb16dc8238b410d46133c2688f0b0c525c047ee88871412161c347857f0c26596c07b81a1048a29ea823c67d0b2a3f6a81fc79702c25582351c61b2015178e26684d110f641e474f909302c21e5c2f1469d8d46372c34e500ba016403c2c3903f14f6089434e8b410d0e1a6459e89291266095443d88e9159e515474f90db167205a458d94a7141140fe34485951681403e2378679099e13347ed867d16821a2453d857d0afe04543ad80f7137a163c83e966d278d402e33c900f0b0e402c823869d16821a54b90903f12521a0443d8b390b7e3a7a34ec69d2169411e2c38667207e2d043518dcaa07f19e426684d10d2a5c84494879710f63a7c0b085bf0bc62ce2805d00b201f19e42668fdb0cfa2d04b8f8694a017402c5a086a31f8d402e2c3846f0cf2133434c9721124e24a43cb907310f641e474f9473285e0584060874d22b62ce4b4190a715d62824322842b167a402c53d94d3160e0e0c1e18471238e2c6a805c46f0b0e1a64494887b099a41e4a17874d28e603048ad8b39214e2824b418aeb08563d5c7bb908f0fc22c1c7ba83d11e5a43cc93989729fc713347b74fdd8b6e19c478586292e0224a450486970d124fb40e18a7a9fb713349ed856d0e9a3f6606085bbaaca50ba2dcc5b90b7655827e3c4cd1eed3c3626684d10d02176cb02856d0f2e1d3406092a49e1741e443d84cd21263a7c3cb81610b7a178459c4ed39e325c3c9514ed1a01e17cc77e4da38dda01048c48da29d0304ac0454e7f80b204bc295808e9cfb016c01981ed012139e623687530ce2202a73bc47509d9394e7298f951f1214447bd4e5b8c9a1782729ce531f1614547bc4e538a4e143c7be44d78082135a727c46f10c650ba725d1ed21b24542711c0652459257e49f916109e31c34278485780be00c40f980908013256c4af893510ae00240694e1f80b607b46ee43b580a20ed2700c9411bf743b4a224df18aba3eaa205c40b06e537b602a94129bd700bc098808e9bbb14949584dd58f9e18426e8c475046d368e2dc86eb0f4536662f487150f7d01a603485f309e93626242845d06ee128cb2688de9b0b3a64b2b4d4782d2555c8534437890612a421b833a984b163c07e878e92bb12143448f8c919b11b43a990fe8f1f1a2433896908e372384473887b20f2237435ac19f21251a9624f937a8c1305a474f90e92e5914ee24990fa89d7068c8a083ff2c6909e63778278880f1f7c20384eb05823cfa275c7df0fca13ac203853b0c120af47f185231c4518263ef84eb080e1f9429d973b1c3914ee7ec82bd1fed101e3ef84eb1eee1f7c3f287d92e6613ac29d85050a12101c9108f86880f1f7c3f287d92e6613ac29d85230c12101c1648e1c8c131f7c3f287d92e6613ac29d85231ca60b3c80a44078fbe1f943ec973309d614ec2dc85230c120e842038e01059e3c02304c7df1c3e0b3c7e2453b8a0a40fc82a853b2e6e393c82580352e46488478683cf2e764b441638fc68a770b3c80844ebae661f9c3ec87e50fbe14ec27586091fc60af480846098c12141428785290f1e1c6c46692210d4a07c435a48cd85920adc711478fa08e0b047ed46b58d6a0b046ea94588d6b14a42828e231c3e2564a2b83a12dba014c6128dfb043218d48cd46099fba0af480544eb8a761f7c2758f92880f07c420344eb8fbe1f947cf87df09d6143c7c344eb8a761f643f287df0e3618242758deb1bda374429482c91b0913ae3ef87e50fb214ec38d86090a0a4884352973328b21ad47278fc703da4aac2db8407074613ac76946b58fbe1f943ec853b0e36182428292210d4a5ccc0f886b50a523c6495585b7080e0e8c2758ed08d6b51643ef87e50fb214ec38d86090a0a488435297331c3e4aac2db8407074637ec275c5cf09d5101e1e78407119a1e3c84486b48e3741548298df10a5251647294609ae661f7c3f2853b0a0a488435283cf0e760e8437686090896516438d92070b6e1e3c20381f12b0d1e3e46788cd12ba4224b9846a59e163c346d1852928b23802304c7d90fce1cec282829104d65ccc35283cf0c111a96b6e83c50782481c2e7845522511826b9983a10a0a488429d873b0fce1f943ef8609218a1c6c903948d0d4a1e3c61285d708aa11441f74c25ae7e08642c48c288f1f414472581f12e711a966a38d490b1218848284609ae660e8429d85050e761f643f287df0fa6182435294590e36481c2eb921e8e3700b4029973f25a11a963338deb0d4a16246a4453b8f1e5d0428292212e661f9c3ec87e50fbe14ec6f88da31bda07c438d94571baa30946c282cf1b5130961e7802f25a237741638dd08e3737b46d181f11be2199c33496dd00a6012410c8d990bbe309229dc5052e8214ecba085050aee1c6c00785750a061824a30478f8abe1f7c3c78e79057a39f23c7c55f0fca1f7c73f97330a0a5d049108e5b03e236243ec8e81079e14ec016805525a239da29dc73b0fb21c6c3ef92070aba156c2eb96190a7600742ba878eae835d0416797438fbe3d52ba0d7432e811ade35b87a2ae871f7c3f28f9f0a2e) (ReplayFast.packedGroup 6 0x28b6516803b1476088c85a4aeb9f363d741d08f1a943f36dc50f88ef15d5287e7e380c511de13342688b4100763f8c5208a1f0ce2368c59c8e53925241e49a446a391de368c26784cd0d2a1a5c2c386a30a9d36de93e803b11de3f1c52046a38d465c026d1cb3d2e025ad217ac27b05460bd26ccc49928352bae7e38aea9b0b068482c4a2d8d0a28b25a7c67d26ad2bf62bc86ac950300ec5204a4f9da23fe2516c03b1475266601d8998943f0614af048ef91de28b428a8a1f099a36647b84a2d899a287c2678f6a943f23bc2848521099e36647be49d58cfe1aa24c4c2f70eb123be4778d991f2923be47784cd0a163dba477c4cf1ef5219675288a080d31c54034479d8346069c54446eba062145c296852320651b5e28485151c7109e602082788d4300ec527469f8a42390a34ecf6f1ef6143470845b98d121224804459d86b63f8c411861b0c8228ec52085890802118c6c286988987194c2db87f5099a130c7b885bf0b3a3ad2261c653098616dc26784cd1ed616fc757859d8d0a4272261c70d0f321e74282803b09861d3c3428989126a24fc36f44d98d0a050a108c4cf099a1664057854e8287164c01d80c514ae050c26784cd0a9e15343978083099e15f42bf875b01ee02bc4328998828719b426784cd0b0e163c2a789990d02510c05686d7022e291c07b89db144a28b4314968a818b19f401d80c50286165410884d90c9e4d5a26cc0c5148219fc7ed86a6842303140a184d10d5a193c520867f0cd5050e1118a410b3a199ca1d40c5899e1334062403b899e13342dc803b018b03140a194491b6a141c34e41438286134410884d90d3e19aa26cc4cf1b32394a108c4d10d4219aa0a1c0c5099e3e1c6db85090d3a3e7a062ca81099e13347bb8f6b1b62143c7ed8f6e8077133401d84cf1ed616e47868d991ee214540628699125221ec74f85191c163dbc2828f6d20f2424c0a182111eae082476f91df1e5a0aec7a14143899a007c00b81430165031601d84cd099e3dac2dc8f0d1b323dc428c8e0b1eda031457e8143828a3d0a062c03b099a133c7b585b91b323dc428a8f6f0a32382c11583912d062d3c0a180c51d59050e0148017041a0652062c1670c9a287a01dc5b91e1a3664282801f1b461434284850b1f163e547098f171ebe00ec060814328e6483c43d88831d6a24a44c2869921260e8c57e403b8b72368c2858f0d1b3214147c585091f2a14347098f171ebe007c00b8e6d00761bac907929501663ad477381e502a213644948699018a275226cd051256623bc26c46eb8b72368c2858f0d1b32165c7c544d9a0f2414484986eb09b13c5e00f8017042202cc0a28f4a9b4716e42678d991efa3e1c2928e0d0a423dec26787e10ff21fb47c28f591f061e04371822b099e368c78b82c51e89368e2678029002e01041d092a3112e258490d87a324ba3aba6ccc4cf1b32403c7c387eb080e1fd43fb8f831f0a3dec7ac87810a4638341648f170742368a807cd990a1a14248078f9f1c3a101c3f887fb1f723edc7b482c905823c9c79f95c9008247fc84592a2a01f3664284850d080e1fac3fa87f71c223e6c7ce8f5d0e2a0b241608f1b1e66010403583d129ea4a8a6ccc4cf099a3ddc7b587eb080e1fd43fb8f731eea3dbc7ab87810e2a145c70582c11e5a01ac1e88d9924613c362dc84cf099a36dc76787f51e1a3dac2878f6e9e1b146c2838f7a9d9f133c2668ecf1ed614447b84ecf8a0e14747be4db7899e13347bb85071f0d3666450891d1b3130962929514818b08ac0624b57a0963a7a366c25f04c222a2364cac714c2208ca69835b15ad178e2458c248b73178c3648b571e1a403c3668b4f2d0616e457e90531b6e2d3c11584cf0052005c266854f015a287c0cb81691d9d414e8078f0d0d9a1b242f1822b1b6e414c75886532139414e5a781690ca6287a6dbcf0d0d9a403c5a7968315fa16642f1469d8d3a36dc7ed8f928d9b1b342f1500f8bc619248075047899a1a042cf856ca01f13342689103207e3f727f1c4cf09a25092786cb570d92178c33c8fe30d321a5c30d85b90d0e403c2c98f0ca01f186c26784d1284a2d227f1c5e3099a24a443d907928e650bc060874d21811b5e2cc86d696af178c2c98b569fbb1a04acc4fc7899e133439e80b10aa52a065408fc7099a1a846d890b49e17058474f4b578d922a062668f6c8d9b167478546c98bc611bc33c8fdd0d921b3430d86410c9e194c3248b57143e2d3c2d28a809fb71a7c85a46d7899e1b5a540d0a702d2271643e89090b851b5e08a857e8d9b3f7430d86790d9a24a43208a0e8d9b161c266971c897b11c425e46c98bc63f742c38679099a1b2436b86cd2e3e186c2c384cf0d2a283c3448637150215fc08a858f13891b5e2c38f0a8d9b2d3c3408fda8d93178c7ee861b0b0e11bc33c86d30d9a1b2436b84cd2d0641444948fe30c82194c5078afd143e429c4418985285e1d3494787532a7d283e50786949fc7193c7eec587099a133c39e854c9e1719f47ed4afd93aa027c57e4a0f8d0e1a242c384cf151215fc08a858f13991a8e5078b490c52163c3518a16941f18743118a0f0b1e1a8e05694188bc7411c5a085e3137a163c8238b410d4619e426784d11e161a5c343942516793c2e35184cd125221ec83c8f0b1d3e424c0b087970bc22ce48288fe28bc7))) (q (ReplayFast.packedGroup 6 0x39e22cec5110a5638ca26cc6750b4a05ac9a844d18f423b52267cda30ecd0bd671e82f51c89130e41086aa872b1214a5742f58a1639420a1c483095103163ac856a807721ec9d64029ae2a1a62012d2c522f60a6a00fc47521a9005e0628a570052007c3508017093e00944118394804b28b4b158017004a23bc87d814315010096b158017004a43ec340801721f619b430d89bd125241e4350846310122d0434090790cda1a3432a803b148e118c40484c31015009600b849f0d42133c26887cb0c320754b1582f50076167451a40178d4200a400f86c90bf2005c01281d913da1a8c36984d914051b4e3518689099e264c4459073116e237c2cb857f0afa03dc08b875b0f3a1b4c5818437158d1e76573843715811b4e1ff8af508ba595a351c9e114da299c53a83ff08ba595c470887b0ece58ac51244d993f627d450b83a987fa11741d494d2804b00949d744cdadca41d49fb4211883a4e4a012c025002e1a842fc94fb042227845308a6714ea2a24338846909061a1c311914684231a343508029003e00940ed87cd09321b2426784cd09b208443fc87f507e61154a7490090ca9084647782111412069459e44d98d1217e4a7d86a10052007c01281db0f9a126436484cf09b241cc49386d311de1e7433886970d46161c2bf8947136228224a3c587099e13342a7813b208d1e766d095590d291b4e30d87f90d2a0fcc3368455216913663449059048e122c56540259fc61fd432086c92c562a042cb8ecf099e13347b68f790a163e2a00bc6a10d9200a400f8017004a111423c84d90f9a104c7c1913703b63f8c8a186390c821fd43f6819715020f1476782b50b2e47b226cc6a1004a11e417a8029003e07644f684d916210bd601d89da804b1a844e6802509b200ecb1589da804b1b4c014801f004a12643e684131f0644dc1c181db1fc618e43f683c30782505417a925a89b31a8436484cf0052007c26681d913da1e7426c87f5128e279c7708edf0a163b9a4a3c4cf099a16642a8857f027639647708edf1dce251c77144d9899e133447789e70b32153c2bf943d09b242d24f3cb0714f62b5c59e49cd88521a84014801f13ce290424c81d9139a27b626784d11671279e35085f90d92133c014801f09a227b423f849903b2279c58d8af516731f2c30c4b1b963652ec5364b1b8d1219c423191472c1a186c31486230f2e3f8c7ee8b4893cf11fc2668a0313c219c4507960d2e2e161c3cb89e72df60c5c94749ed8d4200a400f835b03b63e0c2fc90f71636280c4f08a1713f627b4a698b29a0ea436a58dc35b0d4200a400f81db1f062c463ce8eec95eb29d45948b0315af188c567c671210129061ad801f0d4200a40ed8f83139b27343ce8029003e076c77649cd8052007c0ed89e1142e27ec0d88f008f3b1e7458881a514d9264e8a08993090a2c0a2fcc01f0d4200a4411849306b6076cabd85f913c229b43ce8eec8bf3208c87b957b09260d6c35089cd0bf2122486049cd942e27ec32cc1b11dd917e6344853b0f66208c249835b1326222483988c71082249c21089cd0c4606942fc86590d29273658891a915e926c63118b3c93274504a438b108d931a8459c8689159e45c45208493104621d4abd853b06b615e43d986c909162c6c4c989b1139a45040d18623106a41cc32c94268d93290429d87b3104643dc249835b2af62b3c59c86890d421b244f68ad7158e41cc31181a50912249c349865910692c6e567868901fa122c1249073124e007c01481d9099e362c7488e85216a19b434985eb142e1e745884a41959e29045164acf8b0e45c2520ca0f1671287e339846112b9283e338846312b91b2624993af21ee1b224deca0f0d311a863508a1e9333124c90d48bf904610b2350c6a120a6569445f90530ca6162430d900b148122fe3268acf0d42186c8c484cf0b2e15f42bf876d01ee22fc3438693124e41cc58d94d30492122c2428ac72af62b2a45fca8915ae1a24245968f0d251a86329864d231226f445f962b159e1a84343861b13321a4a567c6730cde291a4ccd62b124e41cc59c94d3159e26628b8c4cf003e00948b8857c967358ac58dc03b14492b3e49988e9124e41cc567955d14da55ec86d8a74959f2b3c3f087cd21ee2b1a567d2230a7629845658485219122fe3298973254a15e491689bd093e22fc8cd8125159e462459e86870c9a2ce487d866d0c363a3c84781a1160e121c58d947d0f6651fc420892b0d252c6e41190c916354a968a487e121e526f62c785891379466e26784cd23364ef4285925d8a3238d2916c7f50fca51f290dc82326fd47b626784cd1ef23db42868e0ea337133c266902f184a41121cac3951d1d46263228fe2a2a30e548fd4e999d32129a87dc2252169436624f835aa183122c56350bd89165c6284ec48b2911422e3d6864d29991716b2e93130b8941563d08ebaa0a7133434280e927494146074903ca0971d342b94a57807658ac52b503183463a8a807c2e125ed40262cc93f89ff311e47edc68501d208fa768c4711da13f1e24f93d09f371a149c34f8387061264a484f6f9eb2382428c8f5e9e2f118c993486388d2218c9a44f0da17a08ba768c383081a0f0a756c383081a12341f74ea589224d926dbc429272d368e8748698968313347bb8029002e065c01d8a470b7e3afa51dc58f0d2d) (q (ReplayFast.packedGroup 6 0xf2c093841d0a7e370c09484450d9e1b2c1328015003a1b6401180b3284e3d941fa82170bca1f6484685031f82399407a81830f61399672f8e631cd6399c72c8e6d1cca148449c4f65a83604a400a801d016607941e58127083a370c24b8495088a1b3c1348263040207241df85031d123c3c7318e571cce39741cf914e9e1f0054011927901e93a26094934504ca098c7958f0f1d123d94753542784ca00543ed929507e9506e0948dc3091a125420e873d06e650428ffd70d15193f061328015003a008c059823b040203d472c8e5f1cd639940338fc11cc20b3c736511786e60b4a7b2c39f283139c61cf915303ee445a6e1c265083a47fa29fcf510046005420e801d0252049c73880f5216a14fc7b2837304c63c8c6e186d50d96099c134849508b21d641198fa91d760e7c3a98a98a833298c07e8abca17f237c32b90bea2172a644f18167144d14fe1119418824f53ec29f80cd287a030401386d904d251240938a290d0a50b4335939b08364de42da4127818250f4a7d94490a7e0334094812712e6442c20a841b283603f4a168a20a83704a4a13510b92e612640608265003a009c13483f107de3a343ea812b01fa076c704941b1441049e36a86cb04c6442c24c801d0046049c74786cb04c610541f390f306e6435ca1d5449825208949a28da91b5a51441658d82a2171d64885542d8daa1b2c3429183285a175c3ac85728a7f1074a1e81290a7e2a4ca24849714b24d1407e8e8ca89309948ffc2692b5d14fe131943d1e26099479586d50d9609a41e5832d092a527c1f8853f113e448c13a87591ec114fe8ff829b05323d64387800524423d7c29f8e08a88b0fbca7183f0a87f03dc3b6835ca87b0fec13282690f9a12641f8543b9e9a50d617e8f10a85b005401386851279509e1b98e8aa84b099413496c4a83709941348685230608f4100844507dd506624684752185505e4eb80cd13c550561bb96aca827029413e82d2a7f30d643a28352a78b04dc9e28696a7db027c5e94e338dae38ca9f0c3592c762cf29eec4f728854f6eaab8e9ea76b50b41234635831618d29d6c67511a94e5e24294232ce94e4e4109728a48f205c9ab86ad0cca491a9c3c5970ae14e162c58698a6ff069431196b6a6f7045412853518cfe4d5a9a1c48f06ca41b299ed3c5026d4c9e3118694a64319048eb52d78b2a1aaa93fc4750cfe4b5c93f84aaa627420ca3b84eca5ff1a1c88f52f78b62073430a52b18c46523a93fd55f22f652b2406cab9101949b6231932109511d062488740a4b313dc309524b8856085a923c5750c2148ee4128493103544163b69104a45b21ec83c8788a437058443d8e9e8bb7177ca0b85daa42f1cf489c51f9a0e641628f7c535100147b62d491d6a35f117433c967ea16321ec83c8e9f216220228d0c44d1035171633b81710b89466e3b487630db54656019805d286a48c2188c311063e11628c9d2a30f0222444b287be9fa30f4c1e78fd09deb3bfc1e88ef4814f57e44e8409d814e027401551898636430a8c2c7d3039256fa8bdc0b90096005a8bcd083088a08f28b8d519277d45b67c88e9b025e386a434c7cd10d1447e3378694a21325e44c1907320c209244b6ce9f12da51ca85bc49f216d441e26f80ef0ad925f62ca924b044619f4327863d0ca225f433590830afe09440ae84972c4943eea39942f01821d34a3c50c78cfa4d0a72ac6891caa1a4a842c7630b05214e0488853289d005e00b90849cef005c73b50c1802e58ba85ac0172d9d41d600b9508a0bf005caa54193802e064a829c0172d65412e00b9532a08f005cb53500b802e547a804c0172b753f8e00b96129fbb005c9c246c5802e1b12770c0172d413b3e00b92469ca3005c8d04e45802e4f7270ac0171c2938f600b96689c1b005c9da4da1802e51c25a4c017287d048e00b81229683005c8d74b3d802e55423b2c0170ec9115e00b845689db005c2764b39802e4bfa58dc01723251d1600b87448fa3005c3e84b11802e4f82583c017220d2c0e00b910895eb005c99e45d1802e1742573c01720bd2b5e00b91949597005c8c246db802e1b6a015c01700552b1e387805d0dca00cc5639231159602441ff927f25892b2e37291f8958f1c3c372923a958301749158a40951301cc29b916d0a051ade37086b724652a060979178840b055410286052c4a01f48118497255a2a0420991368a132a2470685091c152a2629185171ed52a062ea820524d929ee2ea913494eb1694536c67526a1299e1fe965694af005cb5d8a5694c3314465f968319b1295e39b9216948f1bfc400463180be145c3184a4180ba5cd2195c70b065528d61cd8a2da39a238226bc04121da448c26b87a104ed24968f78924944b01140378201016525f600b85950cfe088c335897d01de46bc50bc159216e1114255497d8cfe088c2b8856d28d625f24fdc67f044603a44fd8f9a94131214230867329b608c2501c403099927ee2cb89f58ae227b6a35856c93cf163c7c64323802e0c9c19180b9223d2786249881e93b7114c22483be81cb005c06c80e481ab005c07080d4939b5b6c6bb8d790c3e30e24dec5990aad26c62c796f89327163c34c4947a4b224a2477c45d0806129a3cec0f320951b4e239836b218d1b2679e8fb106663a6a351c46b214d1a86324855286af045c1ab45f9a5fa) (ReplayFast.packedGroup 6 0x275ca0b936114151ab626888272919031626888271b3e0054133801d004e09a420c86ad14ee0654555866708b212440ec842f238a0312555c6ad2702134253bc4d1104e378a356cd9f002a009c3238a7703364c622b1c4d1104e378c268882708e6099c1318aab14ee1ab41b596e90ac60c8253bc0271b3e00540ca84d1104e1064365801d0db2098c323863d0c9e1ec434e81df240e02ccaaf8e0314ee02248e489f094ef13444138d9f1352263c53b899a955713442f2c82725b913466cf8015004e13442f2819b1f36367c2688df3155517962688df31b3e1794555caab131d1796268867f269913466cf86cb002a009c36c81951c321ec42f28e5f145e2bb40b48e0b09a1397e72f816b1cc7059c5214e5f803a009c75d87a110424ebc6f081d9161240c453e4e5d935226544e0816720a9386633d864726ad2abe132801d004e09a40ed962703bd2aae33f8015004e367c5a78647033612ac23d863d0c36386454c8aab09b22aba70cc7531f3626a44e093b71391382e4108de09c07098c7058df71c0638642df8aec8d3b0054013819b0d961b643d88a0515d22cd40b590548a13142434e4df382521aac5a78d9f002a00743fc864f0fea02cc91c4de38cfe4bac11180270db24b7caf546ab8b2a19f435545e59b3e17945054de1803a009c8a84ddf9e4e3da43f2c39f0fc92b7643d907925662b726cbc3fd1b2d00961328263004a3d547a08f291e221fac3ef8f5128063d4a6e9c75314b1373e3a98a269b9b10cc99a4dc3886636ae05596ba9b3f19445a74d9d8ca24cea062c0c513ed365e85296589b2721ec83c90fa9b1b12042418ac2959b099400a801d04c64834a084a779392265433c971909124ebc4d64a3590424362479c37726a90fe61328269092e07543e983f891931074479485d8aea185a093c12726911f961d0956089a320842f286cb0db216dc3d88027002a06543f284d1145d1f963f28ae314c61184948848510f623849d78adf067e128a3f2c7a10d961b642db87b11da917964f8968313ad14fe0b4816b145d140eb638afe891b07242f243cd8d16099413494d3048e55e456f413388ce59fa093c98511d223ba062c0c52186049c0998265003a009c24f881103b23b7479583db1ecd04ce7b48127804e03e4062801d024e04cc0ec433f867e0ffc1fe89fe867f27c42008ae2824f009c00a80f9032a03141338269024e116419f89f108022b8c248903114c50cfe0138015032a3a8c1ff83fd13fe1244247826504c60f3c1e98ec11d8a0e8476187d928220dc4744898e824f031407c81270267099c134833f13e210040998ae2867f099c13483ff07fa27fc099c49108b1049e07c826504c6049c1e783d303d227c41d1839f1f7e3ef2093c0f9018a0994133826904c604cc7778459073e11fc4f88a63145e07dc0b48ef715da191c093867315f104ce07c826302660ffc1fe83a3073e275c4ff8ef11de61f643eb9411259a0dac4f4900f221504ce1e680f913e2298c51781f702d22bb433c8ee5024f27c431c864715e24dfc57c40c5802a00740138225044603e40ca80c503b2049c09989f1231e298a099c027003a089406281d904ca098c0998dd31b9e367c6cb83db074e37846ef87d71bc504ce132826302660e7c6ce83cf1b9904ce6c983cf1b19049e01380c5002a088c07c819513ee28c456f81671b2103162288225018903e600a802704d2098c1e083bf0f5a065a062c265003a009c1349444804b04a41328015003a09a413180230796049c20e853f0f2e1f9424c83ef018a0f0485a83c508e203d41008e5d1cbe02cc37685051cc20b3c1b98e6d065a1c3c01240c584ca1074134849907de03143f28083024e2a6407c93d928f60cfc246813310be22bc54c88c91579123620e80c50932049c3f280831532095407c433f803a009c07b896a81f3099413483ef03420fc41338a6301f250fcb0382450d161f5457840f994c609a455e941905c2122c099941d10b903163f2853f0f2e10740938129002a009c1318023072203e4058833f01ea1a14062848d0a061114787819b09b64bba281c26504d21f4c1f8448d84ca005401382690c6e066c787844507e2181c1f740c58252098c093841d0a7e0cfc3f280f90f2e02c4132801d004e09a42c980c5091a09040ed91ab07ea518c40794b4818b008c00a859301ea1a1436a86cb0a920312246c015004603d4111826315d62d3c24682332186125c8ff448d8046005407a86850446009c36c866b297e16d219fce5d0742398a07cc129003a107413282690fca0054059947b0a7e03e494a81c9067e107413482651b850cfe131879715d604a49a28df3067e03f453b8a850c422d3c546433f959a2b4c3108b4f15b103e620e826504d21f940948015003a02cca3d853f0d9e096413183ef235612349a28df3146a03f407c8a930bca140c5698dab074209b47958edd1eb206ac19f4dab84c636aa51ac263083a14fc094826504d246ac1f7848d08fe29645388a5d146a0e846d5c3731e2128d67898dab146a526a6f9ce8d07423a1a3f2c53f083a049c094826304ca0b4c16c82690e7a1f941b98dc3892a56ba3f2c265002a09a41318023079612341f883ef0fbe1f94910841908ea03d472e8e5f1cc639ac6f98e67074207e48a7453f883a04a413282631b86123424a91172836)))) (q (q (ReplayFast.packedGroup 6 0x221c4948b09091a51ec5a28a7d291e188482c861b0a962cd250dd68308c209941348a1b27ee595c53e947b1611286e230826309a32b7447043bb81f2135c57c9683169503e625084d11436292c07c8445077620841ad4a1b8942286a529d0a12159289e33c84610952289cb064a4b877618fe31f88210f96491a521c461284528f62419716945f11dc51047db890a5c5a354c46111d2220c9fb8e9f13ba059c53143bb89ae128400a802704d2098c2688821275e28f4517881b07761aa41fd87dd25be065c1e384771cce19e423097171cca2962354c4d710424ebc51e83bb1cce19e425084d1002a009c13192df032e5a7c1e243bb9042135c51e8a2f094213443ed8027003a4ebc0f186a92602128426884770856099410d8217077620141678f411db63ca41e786ee8d53430c33386a8945f12842688445145e10ac5104a2f888a128451784d08fb7208432887db2452290a3edc015004e098c3288647032e1f6a521c0f9002a009c13482630c8e1fcca1c47db8fd21f6c1e24a3d904245246f089730ca22bf2516c40f298d289e3cb88e124360f12510c26904c6278e1e0903f077d275e3a98e4e89af135c2508a2d09a2278c513843511c241e42d0867d13ae373c9f286751486191c35349d7944e10d4470907911be41cc4eb826704c611dc07580f90652104c3a68a3127ca195c8a08563144128be21480f8945b294c33884d713c6275c5168a2f0806049c21a8a4311c241e49f2874d2ca6373a516ca530ce2135c4f1826704c6289c21a88e120f24f943a68dcf01d611dc1944a2793ae09942008d991461278e26b89d704ca26545138a5313c624cc4749057086a28c42018d99145d289e26b8a2709421b5436580150046134407c84770eb203d4a3c4a27932a275c25083fb086a239c46e89e314a6286e21484d093c7163c34c94850c3618b43148a4b147a290c440c7cb23d9135e26b8a311102286c5218675090209a413189e32c19286e3d9848108c6098ca968a2f07fa0ddc25288df11860f840d087cb149606c48fd8a209103135c518848108c6128413188812a5a19342688a2f14a60ff43388a1b0f2e129447088e520f2210c9f28a2708662004397873d147a373c2c4836d06be1dec4ca8a290eb6178c8798a20944f098ca968a2f07fa1b5413286d904c610cca088a571f861ab41d382011d51286e25084d114a619c451789f787fa118ca7c880893d357247dc4881948619d426b8a31090209a4131888113c71e5c3d08a2f08560f0423b9717144d2206521867509ae28c42318809130a23a4aa047d98d124ed226bc265083e1234525826928f628843458463284a068424283efa846091a17dc753153901063658265002a0074134826300460bec0f284331b565044b5d873d09ae0e44a969207008242d4b7d83c50402483c1f786ef0d5a1f7cb9984071f8a40547fb92cf20211bbe00a802301ea28c44d6959b1539010613282630fd61f647e98fc51fe2405c7fb83d10dde010494e44d785f610cca0897431d860bec2198dab28225aec13284d704020fd435680251359135e17d843328221cf4b5d826309ae27a44f144d783ca2aac4fb82090ffd0bee7aa84d711020bea4f4c7f90fea504217dc2fb1ea122063f587ef28210bee08987b5004e00540ca8ea90a7e16dc8858da904c63c446d38e5d0dda0e9c9f18a2f112e25843d194210f0611f47a6943b21860beca39847f1101278e7888f511ea63d2475486ed0f0216f41d394d927c5135e08987b50daa1b2c132842901f2504422287591e823d547a687df226e1d4c53b42d7a87639847374113822610a423c94691599044e1328015003a009c1318ec102262b347aa8f291ea23c443f187f70dda3d4c16b8f4b01661414a278941127e135c8448f4323ca4fd476d889d1e89044e3da84d113c6286c57c840329ba1ed42688af91436100c55a8e5d162638641bb811315b23b2cb2b8da71459278e72e86711daa2a9c4f18eef27ca261447494af090a120c4f489dc9ddf098c0748e61a86a3982765c4810906399c0898ac2954f100c36a86cb04ca098c3ac8eef28220b5c20e80af1d962a7455396570c5a1624b894eef9e821fdc7aa4ed595325084765c7531e9927a608989e8824f049c21d90d29d8b0ddc86943e384ca09a424c83e29d833b04a088ec38fd63d52760c7ef1ea93a3634491409d1319c4adc4e87ac12129a2b1c2250ac539b623092352521399e242848114d1397e23c8e5e9ccb4fdc731cd9311c1397e134826303220f1a089c26504ce126c0894e5d88ba117c54c4e1995f22c4c50d951d151a117447783771406068c46f8b530f9659349118ad89c171fa4a3e4e038b1e43226f9c629223d378e338960c8ac7127c861453f8a7e158c505453f8a7e398c5764aab9fe209941318f011fa63f147658067079e0e7c01e921925a2405c3ec901493ef098cb99840715d25cf47e2433f867e27da53bcaa113c6100454e49f795be2bfc20189f68d5b1ab453b8ef51df129de1ed8fd11f951ab67f78fd11dfd1a7623687530b1243fa1a9c6892ce9082e00a802704160652089c11306a517963a98ab48ac727c40b889d6818b13442f2856309a2367c3658015003a009c36c80c508ea065435686470c9e1ec4059869d240e380c53b80891cb929de00a802301ea009c0ca89f1131e) (q (ReplayFast.packedGroup 6 0x2c363cb89792b712c262319422960b118446f88e120e621ec82c81eb045d223622e888c951b12545464afd8d0a441a578c45d14052bb62388ea48daf145c36b4ae98a3a309252ec49514b90ed62098f828407080c1da4adf8a22388a22bc44f08ad2b4e41093ae95871d549af4ab988ca2ae255ec2fd25811e262378788955709749a74977890e25da553d4772a9d2a7602e922a887710ec974488d87fa2232455c46711552a36b1d8e44950b120c9d34a7d88f2430253bc4552da129a618b96f094bb0d9c9a5415b88ba056a47ac45d27d10d0e1a188f49463126477046f18de24342514c46d2b1d27a6326931c93bb12248d44747884e1d1a450c59728aa15fc11482270a02039401584e522bd214e2cb8582902b16a431b92589023237c47747858926208c1ad47839d321a52358c26704d2124c22c44af893a1162197c33f135909ce2308d96814f120c250832d04e60cbca4082671b9609a422c8f5504c63c9c25086cf0d961b641b9907508f6031412c84d71316029a1eac26308f2289c26b408f9036023c40b432f84ca3cfc00e802704e60d6c9d781e31dda0cbc5428a69034e0f3cac089dc865f0cbc344868b16a603e433f92d6865f118c86d88e120f2237c8398f5504ca3cfc6e4848304924e5c19788d307aa26b4863836d162639e454e433184ce372c134845904c611d423887b514522af42588dde84e706543ad801d004e09cc24f849928da29c457f8b2503c61962139c2651e7e065410583331d3a0cc46e4875b08fe0074013846321b6237c47088d320f209cc776824d093251b40f1427388c606541328f3f0e26098c793806707aa054c918889f1142448c48e87851f7212bc1c983810d621e0c9ca82728f0b1e143dd420b832a1d6c10544af832a1d6c23f84452e663e9c93487730ede540c72784d6868f1dbc936420b893a127c24c946d1586297400e802703c619645694195811e3ecc0ca84af0f69065624e8195011e11147a7906928d20dca0cac08f088a20447d8849904c63c841328f3908fe06547b183d115fe28c407c8a211626262c12c41958fee1fbc3fc8fa11f5e3e6421482631e42099479c8015004e09641d38eb90416065470b81e500ba00cc2968852811f204c047431d88520312047c6d50d9609940478fa71eaa126440a831d0eb23eb416689e905f50c761328f3f068e20547dc87170932127c0478fa704c63c9c17b831d1f5a1ba416782cd1c3a27a48ca431d863a39d453e8e1d06da09949a282cd1d3a27a409589ac811f3d541318f2704ca3cfc1a38493093e126440a8fb914fa38740198a77011e04a41b9934505ee3a74204812f11223e4c92985751f0d29f61328a7d268a0b2c74e89e9135a2b0c07e8a6894fb099436a86cb06da0b2c3ac89e905f63eb2047c2631e4e1b9402e803314ee50340474a778a3214ac7c385751f25225601c889522b9298e51b8ae3002a009c71089fe895b121425694d2875b0ff41bb83ac94af11842428689143e12a4096932e94372b640949345151a03f4aae8d8b28aa2d4a509c4612e5d140e2818a70941719cc8324a0595fe121c56449f188c212a446f88e120e621ec11886570ce62a3456c967513a126e626b8a36931711bc338972f074e583212cc25915c514fe29f8aa08fb311bc25488e110f651cc06088e711ba19c4936874d0d0e152c4f3956913711aa60b393da8a7f098c85289290a7e2c94958854b13fe2c6421980b12d7514fe13190a512522384237822b094e0fec517941104b20ff429f854b067e2c3229fc33f0e7a2c12246c79f0f361b021e6c4611cce0fec253843311c241e443d88ab003a009c13181d9079a3c9c2d486390fc618521fcc4850fb10f8e43d892925610f3633988e111ce21ec46e876728e6284c0608687291e1a5c3108587228a281219fc7cd07c509661dd85b701f2135c132826915f20cfc1e68927125224cc839887b11d20fe4578825913e25b9453184970f9a0fc41fd843484b31a1c4c5825903ca0c2c53184850492416403081ab12d90f3619f85b7079a14fc3cb95610d523a221e6c265002a009c0b0819520b6107c1858879091a298c8398af1090a12641e6453f867e282c43c907307f22bc4958853f13e10fe61fc85a90c721f4c5318d850c29282e19f85b708c2416c50586a99316099412c897920e61aa40f2841f061612345318af1090a1a24124905900c206ac88446a992f241cc4c289f125622bc41fc8a630d5207a482c4a0b943627c4958968915e10cfe339846109422b7c2408a0b067e5834254972f0f2e2384473816110f641e446e8a1bad1214fc5784a0b890219cc23096571c9e5bfc47088e70e9a030446e868122b6136c9168ae915e2152e310948e8a7f523c31094c115d10eee36586d90f62135c1dd8027002a06742a58aed141614fc4f8905b0c1221ec57888e11252415c6f98adf0d120fe45314a0b88c2282c531830b15be1204b978a0b14c60c2c56f848108c2286c253871b0d0e3f1c5784a4baa1e43ca50dca0b14c60c2c56f84810ce6118413283fb0952239c46e960d2e5a16f4578864503861f2c7e795fb0431282e23084850d121c6c254454b804e00540ce96830a96282a185c26504d20c2a505c6730a7e282c82d813310f61214240892914fa2c2495883f91689152eb41826504d210cc50d92b307fa) (ReplayFast.packedGroup 6 0x29ec0cb83b30abe156c11e4031811a3e1402f805b1dd6096c01e8f671ea600c47d28ebd0b923ed495b91df0e22386a2e4c05f011a3e1401e8f670d5e00c47d28ebd22de174c70d92ab0a32215c4498f2480bf02347c2803d1ece1abc0188fa51d7a14142a48e1b00be37c202dc05b04b71abc0188fa50dca1b84792825b1f69016e0468f85007a3d9c35780311f4a3af42e48f2522a622641fb805b1f6a45bc70d851910ad016e01e8f6700623e9475e85c91e4a454c8918941011a3e1402d86af1ea64adc9198e1b0a22012494a81451f2117260468f85007a3d9c7a980311f4a3af495b82c51c3502363578dc70a66023479292ab0b9244a217ec7731f2102363578533007a3d9c7a980311f4a3af40468e1b009245bc7da82fd1dd6477c388c2bb1e790bf694a95b5028a1c8c7c881e78ee63ec2046c05b007a3d9c0188fa5011a3cf47408ac6811b00f47b38ebd010600c47d2915311320fdc35785331b8e4ab44ac8eeb0bfa39f4986808d22da15d4a30405b807a3d9c3578f5300623e9475e870d0e1e1c247c28f3d1f6214cc15892ad12b20aec1a28f251dd6179c70d90f522a6016c0f38151079621aa01ecf5300623e947328f5311fa3af44aa8f251d323b5470d805d007a013c73982fd1f6a4f8c448889907ee37ac9178f911d36494c76042fd8fe61aba01ec9551e4a00c47d28e991daa386c02e8ebd007a1abc6e28ee11ce60bf47da86ff0ba6481c29985411f0a3e443888a81153a37aa17ec05d1d7a4f8c448889907ee37ac7c882fd1ddd3b864aa8f2500623e9474c8ed51c361b9475e8ee11f6a44949f14ee180623e9475e803d0d5e1bfc2e992070abe14cc7c88f8512722a0474d4ed585963d4a74cc9551e4a3d4c74082cb1c353a060188fa500ba14642958f851f220bf62ae8fab1d020bf42af8e729d0300c47d28ebd007a0a44204889121120a742ba85770d9125561618f528dbf01cc7c885111f091abe7a986df1ece25540188fa51ea61b7c7b38e651f3a1abc70d852d1d7a1b9474092371e793a067a986df1ce30ae47b34e658e1e23f615c8f3c8dbf23f47c280311f4a3e743578e1b0a5a3d4c75e86df1e4a2b1c9408e711e7a1c241e58fb1068a43d236fc0311f4a3e743578e1b0a5a3d4c75e82b11e7a1c3c8aa83f7128a1b7c7d583170aba3e443b991a71f6123f675e8f9d0d5e386c0188fa50a5a017c47e8f671be3464442b48fd80623e9475e8f9d0d5e386c7a988fd12ab0b0c79248fd83ea516a357cf9d073e3c943578f5300623e9475e82bb05963cf49418f668d5f00c47d285150a4e3e147c8855d0aea3eac3b78fb0873f0b147a9425b8ba64aaa046c52b0aee3e42036d45512b100c67a9825b1d7a01b404688fd1f223a6c097803100b20b3416382bd1ece3c9479e8ed5073e022c425895522463bac13b853d0d5e3e14540c513150123f62af87fb1ce63d9c01b82cf1c363b5416388fd1e490236046825b859e386a046cf9d00da3a6c75e808300b200c40fa82cd058e3d9c10e8f25073e23f47c8916d0a52023412d884b1f0a448c29a827716ce1ba474c814891fb3a6c02c855f1ce63a04425912304ea37c212dc059011a21248b0918d057a3cf2036cebd04b601d4036807900ee3bac70d8f851e7a00c427988fc84b7096c47ecf9d0fea3ee212dcdc704b63c9438e88fd1f0925261638f528e3b14d438e9455255523f612d8f250592386c15b8f3d1d7a07d4018805d0a2e23f212dcebd04b63cf4427c2bd1ea5096e7a982cf1c36096c7c285350e3a15ec2bb85e71f623e4438982cd1ece3b848ee85291c463baa12dcf53059e386c01e825b0dea371c263871908163e442af85431ce615e47d8884f23c6145c7ce87fb1ece15747d586e905fa09d439f9195112224d41e7877f1dd6369c27291812265213e0f981f51cca3d9a205c7191ea60b3c70d840b0a264b1a205cf5312723e941678e1b059a3d9c20585050a2614a47c28f9d0e3a15ec2a386050bce3ec475e96851dd5102e49c8fa51ea60b3c70d82cd1ece3b54019805d0122212c424912325463ed42058ebd211a14d4777440b92723e947a982cd1ece0b3c70d803300ba3b54048884f1efe212c891839f251209dc17b86af12920cb42054eefa4a63e12770cf53059e386c019805d1daa0244425912325463ed442491612112371c2f3918b1f0a14d4846857b1d7a3ec41cf871304ee4a4c3748eeb1f56182ca2f4ed583f207cc7ce85471d7924e649c8e730ad22b063ba8faa927303dc6e289391c3614ac0988773158124e638786e51ea601b409f8ed51f0a144477085491f3a02c41658f6712724a047758ebd02aa2272770c0491ea602cc1658f671dc23e748b79295241e3ed477591df1d793b86387893925023b8276ac0491ea604fc036870f0dca371c2bd85371f6202cc3b882cb1f563d9c37d85651daa3e74293928128963b8675e82011dd53b568bf866a9d8315dc7c24ea58af63a6a74cc5691f5539963fd8f9c9cc315d47c84e5d8aea3ec2722d2a30fe23ed2711c6051f3938868bd8ebc9c331f1c1c583f29c2f16ac8944de18e76597a6d5c2230b5248049c84da7a40e156c2e4866a9b2f004c00781de9b0b05441e981e9036d309623690a110152d4e24294af217e5c5a5a5c36d263d2d169a48c5287c70f8c3b34b35ae56260a589c461228d))) (q (ReplayFast.packedGroup 6 0x18142bb896a80bb00f47d2802f1eea01642928ed51c3501660178f75007a3e9402f8e1b006a0a7401e802f00be017402c85511f22386c7d28091041e079a048c03d00ba00bc02f80590aa2155c70d82051ece3dd47d28e1f1dd6181401a8f911cfe3a6c0488deb03ca07cc7398aaf1c41081601e802f00be3dd470d80351f4a380401e802f1ea608147ba92511f49016602f8e1b005e3dd401e8fa50dc6016442483f722c22514278825a80b3017c70d805d007a3e940178f7504f214e42bb84f709f63e7474d80590f82377475e81e503de426c7754279805e3dd402f8e1b007a0bf47d2420f80b23a9202ec02f1eea00f47d286e304f201743998e651ea501761578f85005e3dd402f8e1b006a00f47d2894507ee017414c8f9080bb017c70d893f21120abc7c282791ea601742bb85750572083a157c02f1eea017c70d803d10563e9213cc05f1c3600f47d2802f1eea0abc13c82fd90563e12157c02f1eea017c70d8035007a3e9414ecdfb109509e613c8f91005e3dd402f8e1b006a00f47d282999cfe3a6c2bd81e684f33d9c0178f7500be386c01e8fa504f224fc4a2895f21123e141fb8e1f1dd615d42bb8e9b00b2377410781f91c46256213cc02f1eea00f47d286e3237a096e3998f8504a700f47d287091cb9017602e88fc840b00f47328fa480bf3d4c388805f04070e7c792405f807a3e941028941005e49dc7ba403d807a017c7b382cd1ea5017e02f89491e49017e02f8203109608168768204841f3cf47d886c92535081601792a11ee9080e4278f3d005e3dd402f8035280e39f47ce8eeb0a7a3e144278f3d250e391202fc84f1e7a01740178f75006a1434291851f1f0a3e747c8853d0aee3bac3f883cf1f6a4a8c4489089053215d4364405b8ca60872018c5bf04f100be0188fa5005e00f670d82cf1ea500c60188f25005e386c01e85451f22016c7c2805f127e458456f8e9b127202361028f3c80bf00c479286e5007a141402d91bd1f0900c601e802f1c3600c402f8fb50bb24f7c1de90690162066202fc03d0a0a016c7c2870d005e386c2a48f9d00be3bac492922680bf00bc70d805f056a3cf202fc02f1c3600f401881550402017c7da86e100de141402d889d1f09017e2ec889a80b700bc70d8dc728b214dc01e8fa4805f016c792802f12923e9202dc031005e3e9437a80531b8e016c7c2853500bd016e02d8f3d005e213c7d2405b806200bc7d286f500a6371c02d8f910a86017e2eb920680b700cc018802f1f4a151c7ce84f30e323bac5408e9b00ea102a017c02f1e7a016c7c2803d0a0a020c0468f9104063c9402f82b300ee01ec7b38e9b22da3bac56f91772861080e0178f3d00b63e14386803315023a6c03b805e811b00f428280310a82157c2ae8f9d1ce63eac0468f252592079412d408d8ab6157c01e854109b600bc79e80830062014c02f82b3003601ec10d893d032d00be01e850500621c3c017820f10962124891916109b602342a085310abe15747ce8f851ce63eac91382751dd6080c792408d805e02347c8820f10924224857832d1096448c01780830066102449c8f5305ee1dd47dc8fab096a15a40a48372841f017401e8505010600c41078f250066290404881e504a615047ce825b83de3bac0aa805309b6157c2ad893d2295094e7c8893922d9083e4aa802f8e1e00f428280311ece2b1c7a98f2504c6083c0178e73062a4f7c7da86e12466512c49f8eeb22c245ec2af8505010645b48c680931f0a07e42998f9c841f1c3c01e8505006221241fb9089128a480c9198eeb1f6a05549ef90691bd900be017805d0a0a37aca038f910a823e7202fcf5300b63e143868265007a14140188dc7041e3ec4392834505720ac47b38f2500be00cc7ce85411f222a0474d825b025204c4739917b04a60abc801425b80664fca107c05b1f0a083c7ce805f1ce1083e01e854105f9017e0fc945b05623c9202dc03d0a623e440f3805b00be3d9a02dc03d0a623e442998f9d1b8e07e47a982b1068a3c9487a803307964b447da8ac10dfe1d142b2878c807b00c4029908d1f6a1b8401e805b1c36083c79280332546448c4a0825b26563eac3b78fb1073646f43ba829c87371464295829d9cc23e1212dc20f1e4a00f4018908d1f6a016c70d80332546448c4a0889712c20e842db85d50d6e14b47ce420f8062423401e83fb0e5e4aac2ea880080b7016c102c2bb1ea5016e018908d1f6a00f43708f3d04b617549558f25040a512c5638eeb1c36080402d42058062096c2ea92ab1e4a3cf401e908d1f6a083c70d851900663e14951820511223bac8449202841f3cf4018825b0baa00f4106805b1dd6480c44f9123041d016e02992070d960554037805b0055083e018825b041a17549558f251ea6014c9958fab007a42347da8275041e39cc059855f0dbd096e01e83fb0e5e00c48468800841f0b140a08f251ce600e4951403d9ece00f4046c9551e4900f67b3803d1e7a017e15c8f5280b7014c8e0914a807b3d9c02f8031211a3ed43708dc50e1e3d4c1658e1b0066017401e8f9d258a0a7c4a0893f128a448c84483f7081209dc14e809107360e9424382e103de49d201ec03100a6371c10785d526563eac01e805a80bf00c46e38f530596386c296852b1f3a3e44107803d807a0564899405b8eea3e4201ec0530baa) (q (ReplayFast.packedGroup 6 0x28120cac08f0daa1b2c00a826300464b844d080f50eb20b5a0a0c1950282083c19f8afe841f023c23f801504ce009c2438489159229c49f0808f04ca3d54794880f07b200ba0cac08f08fe46620a0c47f011e135c25086cf0d961b641348263214a3c446d488e120ea10d43f28258827b023c3da40f988f251a2048c0c5271203e2047c1410d5602442cb827902521b54365826504c60db43ac82991e7e3c9c7c98fad0bca1dd42c48fa7059a0b3c7b48e1d011e290409e884b28a639d2047c2631e4e00cc36586d50eb23eb43748f9304ca3cfc6e5801d1d3a018c3b881952186023c23e857f072244fc7cf81f9257908360748685022a45e20a0c09106da02441b3820d04f2024436586d50eb20a644dc846f0b2e050410780c12b4a0cfc73384a90f162382106c27901221b2c36a8759053226e45508753041a50ba14cc5972481083e36580150ae215bc3408685240e0eec39e8429247108364c288e904f2083455090db1525083636586d50eb2370413c80910b2e0504132801504c611b410785710ade0834340868508fa481c21495ec841f26144748981116203041829359087a12a4564420d930a23a44bc907304f202442cb86cb002a15c42b78681041a158c107920708fe204c74b84a90a050516240971682830a640488141027e04a436a86cb04c605146d28d8b1b0e0b3c05a8dbd0dca262444a41458532024409f81450daa1b2c2c187591026462214cc091028204fc0a286cf0d9615c42b78667151215fa13cc3710121096e23191b484a703e451b8aa1297a26d2119c845162e04da107c4992185083633390c284171a249cb42098b1e2332102c67125fa4d22082c61d228d029e23b925a812308241af820d04120414053833f09ae19e407c84630122099c13182051cce290c93684a913e21d3447080c1065211dc12c83bb15ba0f3450d420589ae118c04886cf0d96005400e80270db209a413182250ac6127c4b991fb23ee41d418d80f704b20eec340912d2ad244a42b8857327f6077c2c38da70b9e576410e8add0106255a053c20d0412041404886cf0d96005436c826904c628dc56480a7165a178c53882250ac6127c4b991f720ea0c6c12c9683163e1a048969569225215c42b993fb164a2c642e68da72bb2188457540a7820a024456482090daa1b3c36586d9014e082c538838f01fa081418d831928f1082e13482250416158a053c0a70daa1b3c36586d91026127c1c7949c841747dc18d9478814f08240828091041a1aacafc858f1f26029c1af8ac90bc629c41d79148814f098c7938dcb04ca3cfc36786cb0db209a426b80a70416430c8fb9075063639d412c8fad04ea377c4c5889107f61204844843505362394387871326110836834820984121aac104810506e61b2c36a87590122083c2318fad0ea60832107d4b9154108261048223020a0dcc36586d50eb20244107849d2186116c1198aa1165a1d4c338858f20fa1d6ca9a8b250d0e2332119c223093a430c22d833f0122083411982551ccd08ce3a98223093a430c1338023003a0054823845b04c63c7c6df84a924da2384338907915f2201c55c83a705f23adc1198e6e841b2ad4338858f0419083e1048015003a008c0628429216a1fb45a74209820a0dcc048820901f2083a104c209041f2a84a5e8a368413135ca5e8ab50b1e287c104420d92ba0822101c58f1f250416082847308ea11c425984b10d961b543ac82631f5a1d4c6e78ddf1531041635886d50d9604146e0836b0eb1041611282030209082612a8a5884070d94120849301221b5436786cb0db20e3c10180fd040b362c861420384062b642c78689119a0dac5494203904a0cc2082c36b1ba502460828091136a12c41024091820a0fec0488481090612144d689a5133625cc8fd834907ce0212048c463094a238483c820309ae03e4856809113a226842258477077651543ec89c8840741a44d087531cf24f944e8867513824bb4062409188c6129447090790406201c9f280911c9e1e5c33a89951cbe2702101c87b04ce098c3a6875313420ca483480c128e6135a082c263040626d42318209020a26a4106809109521d4c47089a115ba41a44ca420d890a158c4cd410584d2098c1df8a21132a088c0c889c1020a11fc861420984ce008c222801d002a080c104820d208e26a44d0875306e61b2c36a8759136a09a47b0809107fa100c24289ad131e533c4cd420d936a098c26b847d144e12041974209840626d4231826306be11ec23b89a509ae26a426890da8407080c25982058daa1b2c1b5875913421d4c6e086b08407080c23895de84071b543658263135211a41b2836b134a1d644d082e10ea603144e88e79205a37bc7e489790726234c24584871336586c4d641e788f2060c7879376820b118c25488e120f209a41318675269258344d4879708520f541e04091818a2744046c67124d9017e2d4863909fe375202ec3eb07d2116202cc15100c220a201ec061016a0412017c03d1f4a00bc7ba80590a4a386c101805d1ece01640178f75007a3e9428e8f910a163e1412985211f3a149470d805f041208347758ebd22a6224484492930119017e02e8f6700b214140178f75007a3e9428e8f910a163e1412985251c3601cc2908f9d1ea60aec0a28f3d241e02cc75e801322a6224484492931dd6) (ReplayFast.packedGroup 6 0x132c26385f70a8e2104110892b13be1a44ad2858f13211abe21c89de898312d424b8683049e072c06a83bb0e1d12d608693ce8873132c264822124e101e626081a500f2288c0d38a33092e572a182c463060901e62f384b50d0e130421c81a5034e01e438884c509961324338846324e20c143578daf1b7207a42ea8d8e8e2306845398b01092e3a3a367c6cf22510c1626584c90f0610fc938407988ea06940d0807909561a0c38840798342069403c818f0e2101e60d081a508ea069c3438079122629fc5358683233a438c06e80252dfa132c2638927121a59c43d98415277101e60d08079060a1c46aaf8a7e80f3068400d807900ee1c440cd8ead16151c4626284c71ed617547bd44c1898212d2367c5ad041d13ae3678972898319c426384cb0d0e17dc420892b0d2912d621c865f14aa2d3434192ed15f61c4454784c10d1612d4597891521c64894447804b02c205f487289d309d6557458a8adb06ca1db454647118cbe127c18d847b156e4bb457d86ef165e100c8fd81a10996131c3a98435184a237c32b92608e1f024490246cf821a1b3a377c47509220c6a357c65f098a131c6dc8db30d5e36ba29acaed015110e629a86750cbe132c2638439151e1a1c2ec92ff14ca249c48685f70342069c1da8a6a8d5f14cc32a4439887251f43d986750bb21abc26584c72ce243ac97f4439904619d42ec84c5099610e42e1890712524bfc357c65f0dde2bea21cc6750bb2197c26584c7099210e45728afb08c61a1c88f9271124e24cc21f890d11d21aba21cc6ef0d0e10e488f46ef8cbe027cad289d28873132c26384c9124e24cc48688d911d217dc21f84390342069c0f484a7076a2c02374c7e926b9173626584c70b991b8e41286aa8dc3069441a45e5890e068c07e85e48dbf3a7c33c92548db7265c51c964f1445151e26584c70a8d1b664b9857b2d7d1b566d5939a8d9f041c0488f9a8d971b2ca2a45dda25a16a411482270bba071c28093068bbb031401284e50bb91b2e1138229098a131c6f38de50a021b2627280248d8b2b1456a95ff157d1ade2d0867d09851ac6a3485d908f22bca357c5f703d2129a33bce630951174e2e98b368cbf2084355464f893e08da2f2d2d3026d176626284cb26921e848ba45d3947e16fc50345d18906121452f45cf91d2436a2e6c3e72575172651185c913bd01ce02480730165130634584b509825b922e4c5bf14fd170633f847b20ce0c8c25545bf898a132c33b8169138a4a422b1c3832b9d10461c1841126f11526a75874d1fb245122a3c3e7121e17da2a2d481132d14e629c880a8a8719e426284cb02d22714a5045358d16088426584c90c3e4eb429a453f8442132c2648663111e091a29cc74d29d514d648784b48a071f2c8eb44f38c9e2d3a278c0ad029113b62638a4d09ae16a46f3866a89af13dc52644d18b82240225ac4cb098e06942fb44b38706104cb14813d253d12c63cb90791d11112e0f3824e8817102c820850d2099102e2928519206910265a28c4a880f46dc89a43f78d06088c89643e78992132c46a43d9892a4e3a1eac46f21fd0f3e314934914da260c32f83cd91ba37ca1ddc0d524ae02fa1d9c685041e088c50b866a875f11d43a043a7a94218a46d143a58b2e03ac11182992ada1a144f6439f8b2a15fa1cdc5ed0bd23c0a1c7d3ed1aa90d267818f070bd23c1219fc33f06922f9c0b88c3a8693059c0b58c90867f31e461181691aa50cc6a6c8276865f1b843d14015802a2282191c01522f5027600a809c863b00548cd431b802a4c4a18cc01512f90c5600a927e8617005419140d5802a0352072c01501c9005e00a8016860b005473b42fd802a29f217dc01520a50be600a900a85af005480442cd802a3f8a157c0151fb90a7600a86c4853700545184279802a3b3a134c0151ca1099e00a8e1484cb005471e4263802a22b212cc0151c19094e00a8da0846f00545a44123802a048a107c0151681079e00a8b3c832b00542764141802a2c6a09ec0150fa1044e00a8b10818b00545834091802a2c0a047c01515e9010600a85d0805700545734027802a1b6a012c0150055008e11b84451d1d00763e590f2802b00540138090802b0244012804120d204f4550825515920b84236808f0daa1b2c00a8267003a008c24f833f208e083c57f8ae30eb20ddc3a98e791bb245a2020c091008219fc047826504d2098c062831d08f24e241e082d5159a1fc48ed4041827a2cb4013c08f20d20102012c091004a41a409e808f0daa1b2c00e80270eb23d3419f811303b20bec53895c513fd0096048813d011e09941318dc308660b5483481e7008200944da4091811e1ed404889b881eb3c4475483a71ea1024604880f508c2023c13184a911c242940478040812328dc048808f0daa1b2c1318141146e023c5318429145d050655087590ea650ec2dd40918282024451b8141011e370c062831d145e094a0a0c08f04c606546e189b902822cb453889b50ce61a24a5e858f15421a5c8528928832b03d4047826504c6370c219830b05aa26e439e8141165a26d457f8b19297a101c29f81c30d590506047826504c610cc16a826900823c447a08ec31ea24afc1d0825881eb0504047833f01ea120476586ee81eb023c3da820f002a008c5508a3715fe122453892e1032a03d4acd420f9b1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x372420c868907ce2c3c4439140815311d43c28823142a372405484190d0e0f9c4ef89f9110e534a21fc6710996132434d87331402127c1fb831b142a11ec34389e52e2e1d4c21f93288e674bb43388623093e0c6c23d83f7164e2bcc558871988061c4e3a98c248e231f2c2d486d90c211a6e97683f70ce2132c26486b104421a2446c83e711be221c34d8a01142a4164a6985ed13f21b6e3e6802e8d63277c3118a868d37188c5938af308065b322e1c58f0b86272a347c4632d85176641c89630f45116e22d80788a6f131426587a1269245cc2e3445b88b61ac433884cb099214dc8348aad0bb22d1c3438e7912f2236421f97168bb319c47e387db14fd14de338861b098a132c313861d0a6e2cec93e8af30f424d244bf89090b8e0584219869a8a6f116c358861d0c4e19c430d86bd0d72131c7e387cb005e1ee44b892110a6e1a243478a7909ee164c7bc453788c6079426284cb098e13240db8a7924fa29949a4897911b236cc6d785370bb106de005800709961324110848511b214fc46f81b707a6129a358c6b11f8e1b6c344878514e51b6e7e38671099613243c28b2114e641a493e822115462b9446c846d0f4225e440446b193321a4222dd10d29524e6c22d8aa31b56525459389b70d0e082222dc23b08b60614338861b0996132435882210d12121429f88d90342237c74982168d631b5411d84450d621a1c54386c9a96608da358c1850ce2186c35886c9292a136c4e5862113751b2611d845b099613242c789e70d2e10fc93746b1898a132c2648daf0bc2236458643bb9f3603a434294b302ea0eea357ca870c3a29fa348cb270c3a2c82336c67113cd0f263d089f6808702e410a83c9008600922fac183251a4ddc06a81c7012e08522ecc4c50996088453293490f4225fc48485c702c2437a2e1c58f28aa270a2a3c8d9223914d63cb8ed089d71314265866f0b8510e632f840307fa28748478b14882f0c8c74743a5a8aa2bba03cc41700f2197c1d2843916aa1e1459744398ce210e4593882309da14d454344398f0a19c426584c9087229cc110868911b225e473c9069154510e63e590f30eb6127c3c295a5136e163c014874d0ea619b455143a58cbe151c21c8b5513a6197c2758a8f0bb228741d2865f0342068c4368b15169a0ed42fa45d98cbe525493e8690874b197c5a98ab7074a4d0456d43a58cbe2d4c55b848521b6237c83983a50486173607b93dc89d71f2c231865f093e47ec87993d103aa4b844b9875b143a2c54a898adb01ee10044bd88df11660cec1709069156d10e621c867109d617344ce83f714fe176407c8a648b9b56942e6466d81e655b423d868504460fdc91f95a70cd615ccb3e83290b62014c0e98ad68b9b41a47e393d9134626444d7875327d513ae54389cb09d61ac45a345478a8e1734303c439150e264c494893320f223a473c90db156254c456a45cd8f96181c87992230b9a1d6c338846321b61a142c7825b20fa12a454a874d090203cc56293fb2411181e21c8993125241e473c906914b5173647388dd1325151e111865f16aa151632f809f15f61abca2a8b4c89db132c26482210d1249c226bc5b1039a05ec8f944d1a8aa005411482271b620444364441780f2293420b8785147110e63448712882f105c51184850cbe29543448079149a134434c892720e6092407b8439132e59d49cc8a2a8873105c511865f14aa1a2403c8a4d087219bc00a8a4489a3105c5118079149a197c52a8589147e4f7407b93c10cda19bc522863709d9105e03c865f14aa105c2c3858f0b12265c51f811509ae15fa20bc4171472127c03c8a4d0cbe295434c8927126622cc474897301ee049451584370eb61f2c40f4417848252b48fd84a100f2293432f8a55098e1b6c2c7910113c2181c3078f7a80f3131c2688545147201e451191fb12e606842a388231bd215ec8a4407989a2151451c849304421c6432f8a550d0e01e42a381a1036228cc20b85cd0f660fcc223882325a9151e26887190cbe295434385468a8b134432f8a550d0e151438c84388a8b134451184d1093e151426887190cbe1c4452a472390de25bc3dd471989a2197c3388a548e231a1c26584c908c649c421f89e68d232d342fac6af15f5134603c865f0d0a17d4a4a80e9213e3e6ca59817507761c445478691169a2bec11084d08e23058438c8710877708f4222810d049e06fc1dd829c821b043408380248e23132c53f8a6d14c917d603c85f50d0e1c44389c2210e251c4639194a90bea1a1c3888a7308c61d12388c185047652cc38847238bea1a1c391874114fe49f4a598aef08d21d143998b208e8b19c426584c924e210fc8a347418bea1c8c343906924fa52cc3a086af15ca1ccc53247418ce2132c26496fd0bb249c44998a9b087e23a4a574733892208da391c5f50e33088434387138992132c33892708beb197c4e986910e262a3c11085f5169a134493e8afa8beb1a4432f84cb098e52a48868b2f156e118c2429397295e2b6c46f890d2b2e17d2389c65f24fa52cc57d86af169a061411d8711a736111c06e8179053a0094222864d09370f24127444b8936112a357c6750bb11a46342865f0d162a3c4b994b3216e083a268c4c50996132433a87a109a101e632f8079143a19c432f8a1d0d0e1a4435781a123f51a4632f8a1d0d0e) (q (ReplayFast.packedGroup 6 0x19cc276824d0d1201e4339821f099613243da846f0cc6235c1f38883130624a411890930d2e03040cf8759164211d42c3824d00f242b42c78589155a270c0c78b368fa31bd418e47c1834221b23dac07908de01e410f84c909960934339868911ae260c9878079049a19cc34484c90996087c3318883046203041f389290d2e1e2e2c3913a8eb301e410f84c90996093433986890cc623a4b61445788ae0d7236fc6650ae118ae055821888eb11d412645dd84620304405874d2275171e3d6962289d705a427545bfa262378412c454790fa24242754545849a01e431485be8a6f03043a69386893701e410f84cb09921b7a21cc46103621a2c9da44178b5e55121d6c63b0469093632f841713a6027c57d83ad04aa2b6c1268b2f0906127c11280790cf2436c936968311c21d345a6887b0d02385c89496eb0b5a03042b9842189c6139418e86cf04a6592c8794417ab4a0eb632f8a8f049a2cbc24280790cf20eb4345878b16aa2adc3e5939915b6436c93688e10e9a21ecb758e9f0182108440f8445089e105c193442182c2197c9cc8adb00f21da43b184210ae21a045a6965d02d22bec50e842b0682561401344218cbe2a3c26385970af215d44e980fd1d21105e32f83ad0d162d541268b2f00f21e2c55b8679090a4e6456d926d0e9a436c470887b2dd6030420b8e9f2c1a1114227845110260ca4a2a810d169a29a42de85970a8a274a20bc7cb0cbe0d6cafc8445089e11444e98329064e51542cb938714d2199499043ad80f2197c1268b2f0cf21324265821f11b2121446f846f0951093632f8823092610843ac42358d0217720c7c0ad06de053a086c4f70b2615f2054c17504d101e632f80a914aa063c5a68079046a2d5430f8a1d13322cbc0868a8f0442132426586750d1623644bc934927ca2bec3a981832ada2ada11ac65f0152063c5a68a5500f2093450e862b046a2cfc57d809f13a606463428190849b197c054818f169a19d403c861b0f0a2cbc1268afb0a6e05849cc843315b64dbca208b14849b197c0548a5500f2186c2fa809f13a508d633a816b0a6d06462cf822327ba2bf4335810b022216c4012418d8446164c9ee866b15fa16c4107410d8cbe02a452a82352306197c0548a55046a063c5a6807902c20434227849b15f6060c0bd818d143a09a430f824d16aa02fc089410d82c2197c05483ad165e063c5a68a550cea14dc57d818302f6063450e9083032204344e943ad8152197c52a8235031e2d342488dd1210651dc0b086750cbe02a452a853715f6046c17c42358cbe02a421c8235165e124420b94ac846b197c0548235143a02a432f8a55032203a44e942358cbe02a452a8439046a05840c78b4d098a132c84f8afb211e2c5433a87a10b8e23041d6449b8cea14da21cc65f0152063c5a68a550cea1a1407780dd095652c42228afb0a6e05ac50e829d1d1d064632f80a9031e2d3404f8afb0872049a0c7c65f015229540c78191151e01e430d8547143a08ec2238445273605e60bc94b301ba116c14e849a8a8f02a432f8191151e063c52a80790c36151c5aa8625167e1a0cb1e84db0b2616b42b68afd08b6083c27d857e8a8f197c05483f714a906460c780a90cbe295434185470f6a197c054818f14aa1a0c242819113a6027c2558afb08f6100c55b949b0f82237a0c8c4850f6a02a432f8a55032240f457d88110f83197c0548a55044641ccb72945516a91ed6054865f143a197c0548a5529522cbc0c7822300f2186c976939b15f651545aa83a9162a107c10b81bb038a116a3c5c4850e8b195cb8b4547a44a2cba0c8c65f015203a452a418f8cbe02a452a818f02fa0644547820f12e50646054865f14aa064457d8469030a28743a28adb0a8e2c540d1837707fe593446f875921b62cba3acc82310e5151e32f80a914aa064457d8185143a55ec2a38b2e8e8b197c0548a5503222bec2348185143a197c87b939910462d545018b2e8ddf044c127454795e20fdc5aa40a98ce202a229fc59329d502a60548745149a1a1c2a38a230a7e163c34b892d1266218442188e901521bbc12a8a2a8ddf02a403c8621147e1874522858f0dde1d648a4882321b628e23acc75b0ef61cbc4b980f70af215ec09b80832dc51d16054854714461bbc03c861b03861f2c3a0ca4b04a1151e29f858f0996132411086890a8d14fe05486ef00f2186c29f8a3909261e1421888232262293412c861d1bc2291229fc0a9132e56945118689044214fc52683e7090a1a2405488871252092434b80f70b124f7451f453f81521bbc4cb95a514461214344822100f2186c26584c90c4228fc05688d50a7e23840d096ab08691cce2d493dd2c7a0c8c8a246ef815201e430d89d90c5a18a43118a3f148a2204526443f8dde18a421f46ef941a188c5a3469b964218a4500445b81ba03bc01241b78d0a164c9ee8afd1d2e01d4012831d0172432a054c07908b602a40db847588ea18a43118785168d11d65068785087f187450a41b7815219c435e86b9087e280450684630c3a28543e5847513be1a2401787b910e206da23ac49f27b251dc4fc848104c627cc1fe8862887f19c4314862316422d1c21f8a7f27b22c2c240971720d22ab221fc671099613241108689090a236429f88df03e25b32054d2ed0ce210fc23a80a90c461bbc3c28823150e) (ReplayFast.packedGroup 6 0x2eb421fc82121ed108e1708a851572030481e8bb8881b2e840688bcb073312140a9c6712e2d03462068ba1049a08ac4e386e317b21a2400182e1091611b41108e7912f2260483988d3116209241238a29125e018407f815300724a14068424d96fe2e8433c824d0fb62f2a126cb7f174211ac211824d177242b44c08983130a22c48308e9f081a088424582e114520e6446d442397421a245ec867d11a216543b187530b760304a739478849b2dfc23590ad12f226044c188b120c23a7c0b0824d081b4d8c5d6424da0e611c4110848b05c228a412388d304d60dd41df8423081a09321b0d14116d50c16001846f0cf23a7c118825782a200dc94c424d9786068c5b541b5804a063e56b80be80f32f442a48bd480170d849454009848200245dc938916d62b4c4108bc303ba068c20084291e1100262318ad310422f0c1fe93f711c241e49a492df17a9001e0da90f28007001c0058003031e002459090db04aa2b42004c003000e01e42a28009000e3f1c182407980f2001c18287cb21e611bc0c7849f049a070c12b86452a1d0e961e593fd0d590936005824d00f2280434d90a702d2151a182c3a50f660c140c780030016093403c846f087e1a1c5939541161d10fe03c846f00160934339821f0996131c264849b24e2236446a81610c361a4421f8879124e25e44879093033e2d1c58586210bf6595c59b81a107f655f21d2c305031e000c003800b00f20934339821f09961324879846f074a49c446c869110f2249c4bc9093033e550458543a5801609343438b270eda0e92182c305031e000c003800b049a01e41e587cd21e611d43438b47164e28543b69683083e436c362447580f2001c0c7824d0ce6087c26584c924e2423c21f4305831e000c003849f001601e412686730996131c0f28305087e249c494890d10f6241c97984eb15de2c845a384750d0e59c458585f70f66104c0d0929e831f063cb88800688eb01e420bc4612b8d063e0018007001609340c78687164e09541d2d0db15a9063e03c846f049a19cc10f84cb0992236443c892712f2170a004d0db04aa27aa001c007044a01e41268673043e132c26488df031e0e9400188d90d0e515450a400391c221ec03c824d0ce64bcc47388dd2562105cb7580c108c20e942db88e511fe41e435f86bd098a000c35c86b30d76131c849880b0f461d3423a90ad001255a4b398b3a88eb1ae435e824d00f2239c46e92b10d660e942db88e110f619cc979907921261e8c4ad89650f721f2c0174417874a063c47388dd11c241e443d800b049a01e450092b1164e1a043c443a5831e238443d800b00f211bc1d28b21214e28021d2c24d00f219cc0c7800711ce237418288e110f63a7c0b09473018241e4237880b0e9a424c3cb8225082e283497990ad074a542c5564417849a01e4339818f000e239c46e830511c241e4237880b0e9a424c3cb887b1d3e1f2c879822b0a8a59742de89f30d320d048568589063a27942e987390512530a182c00b049a01e421f948f168e2c9c2a28a14836b15ec128418f831e238483c887b11be001c24f8079049a19cc10f84cb0992424c74f88d90d0e4f44003800b049a2d1c59385bd2b4a181c4e5418f91c241e443d8007093e089403c864d21263a7c3cb81610bc244a4a6084e309ca385c2d6820f063a094c2c2922121e5001e0c78079049a19cc10f84cb09920c145438687271a063c1268007060a2a1c3108a790d5e1ac403c800b14e611840da8a6b2cae0ff453287ad2a5106d60c7800b14e61f3491181b4860b0c1403c818f001629cc23093990ba212a2182c8e1031e002c5398079049a21ec82d9079000e118484985bd14fe1a04916400780f2063c0058a7308c20934339822b000e2a1c18288e111ce21ec83c88dd2dd6202c34c80c10e9a161c2b8913b0cca172432287cb23ae162453c4305831e001c543800b14e64e640dad0db14bd001e03c818f001629cc12686730d7a001c26586b9098e1a1ca478305124e24a4486887b0bee59c482d83d30e4606d21f3c417004d002e1f3824d00f219cc26584c9043e150c3c2800b031e2a1c1f3c4932106131c41195f32291002e30d807907ce07941268673043e1af4005800309961acc26486870c3a126c46b898321261e5c2188823100a1ffcb9983a30bb205ca1f3c4cf08ea01e4237824d0ce6087c26584c909da198c46b83e71106260c49485c3a8e6202c34b80c10e9a1e2a276c4cf08ea093403c868709da18b43c286cb1675133e267824d00f219cc26584c9043e150e9388687031e1e1454344cf8b86093403c86730996132410f92710d0e593c3ac84cf0f0a2852267c24d00f219cc23785430b1e52f42678699155a2bbc49487e590f641e4a398e9f2126202c3ecc0c102c21ed63cb874d2a151d6612680790ce6132c264821f24e21a1c3c289ca8d97164c2a445c3849a01e433984cb0992087c9388687031e13b42e18a87031e131426394550d96134431b899d14f236d46d8808900e6360a2e1c24d00f219cc26584c9043e49c4343846f098a131c3ac87850d02170c34c8929125a21ec83c88ff28e6202cb3980c10e9a539459d4759849a01e433984cb0992087c9388687044a593ca2a89ca8b87093411285b70d0e593c2e144ed849a1a1c0c78a152e22277a275c24d09d601e20c7c079049a))) (q (ReplayFast.packedGroup 6 0x436c6f1808d2e5e2384473874d10f62374b758993018216f4620915b09ca1b3a09ec13304aa0c3c099800912e603dc8fd8671044a174c09e85f703ea163c1d3811d1a7a348436787ad1b2e104c0c941f582660024187897301ee174c09e846f0906436cb9788e511ce218446e858f026e07d44c945f7801252f41b989730ce20894677858f09060e9c08e8f471bc6345467c85790f2e1b3c9528920827b25cc24f82250012163ca5e83a71a1635d434086cf154e03c4272856d0ae615e43aa8757027a43ca2e9cc8d18e6163c86d8483011a2394473874d10c2237409b8135132602240608629192655a464b44cf84aa306a187c009099e04cc00483af061e2faca5e96a918190c3e004882322921d6c29d87c92c3644c43388491044a163c2e9830f04b21d8c39d96a9297a11bc67c8d032d060ddc1ff907d1a2a5a943a682d709c609ac382430f8b1e1d6c29d87c92262208c3388c8518fa11a41bb83ff20fa434cb9982590ec61d343a98c9718ca0b5c894868109c611cca9d8705061e15ca2e9c82315d917462c3854886d751cc74f90930fb250ba099c00906d617446228d7919c6027c2428d5b0266350447788df1186488ca7d87b313ba35b2099cc45013e356c201846319c6121425188df20e659d432b813319365c5c8348d188ba30dac00485d10ce217dc34485d30c0d194620095068c0f00241b585d10bee1a243388c370b1e1a5c4939073228253ec6b045fb8d1208222fbc67119aa2ff43b6922321ee53ec66687e30fbe10042408f63068e3d7a2ecc4811999174600486710ba21a242e085d3890a170a2e8c671001233545fe8cb721b6120c473926d11ba1d344c986290c5a337c29f8cda8b935c5c65445c388c6279a2e0c5e31a65082e231820a8a6b15246b8436b86d60024267c8232bf10dae9b1800906d6133c8348542899f133c34486710bc631cc2c7846f0d2e249c494907310f641e48a0822f25e6424c69581610a6a34821b5c5c118aa170c1b592fa8b87208c26445c1a97a5aa465445478926208c9b2454587064c122a1c6890bc6082467744cf8bc6306a264c58f0ce232a4236875310ea1d6c83e4475aac608da1b0c67f0ca24d5a18ad47526ee02e414e42af90464c0a0a2d475213e4ddc0c1866501b60a74747844d02be0aba03cd1eb2281002618a8bcb0012051423a8b7e801305145bf8009172201e45ec8255175a0c545e584c91742436c470887b28e6030432b848324da1d3450981611bc61e5c46f836116d611843308225099e13b45dc9683073a2f544698e1705be0c743a5814121e513b643d94730182542a275c81b0f860962267c4cb17725a0cb328bd4899710acac244c9862a2f2c241874500f10d860a28b7f00f22f640048b91062a2f2c32b822512e609545d6848302662ee486d97171bc6284c93688e117421e5c0b4874d10f651cc5ea80c10d021b3cb588572828b01e418a8bcb0cae05145d684832e2e0d820a2c079062a2f2c32b8009172254c4a7d8ba1028a2f0a263c47704f60e0c4f1431580122e4418a83af16fd0c560048b9104aa11bc03c8009172212443308bad062a2dac84782371786121c87e8ba1215a0b844bc88d306ea0ddc5dc84710e8d0c5623780790cae00245c882252d522e848568753130616ec83080c129422f543408e17062a208c8a443158eb60c7483e858721950936b40898280f301e45ec824d16fe10fc0048b91062a47ec4b985c106e620847aa4361a0d22e82126c07917b209345e58361174200245c895311b2657045d643618cf201e45ec971709022b4c5e1424d80f21b8c5ec419f81ba0a7203cc67100f200245c8819f1796118c12a8bad09060344b8b808d0b0e57445d0419f80122e441d7807881a3120c7c6407996fe11bc0688ba10ce200245c89531175a01e45e590db09060d8438d960d142616245ea879702c24fc45e84079904609340cf8bcb06c2161c5bf846f21b6162438d807886c3120c5bf846f0ce23e320cfc19f06d6570c0cfcba101a32dfc0048b910ea639e446685bb130626142c38589018241844748bd104aa2eb48a290db17aa2f2cb4194a117721a945b5400981a2067c3448bd906c22dfc00496a917950d860cf868917b20d845e58475884611d21b0d6a901a1067e0cf8bd906c200245e584c58926209491d86e913a90d865bf8361179612142118bad1486092424dc0f70eda5272211ce6321b50d865bf83611b26221a1b0c0d108e6124c569937d06c22f0a0cfc0d108462eb40cf8bcb090a2c2412480f706be4412211c0d10916126c5bf819f0845126e24580d105ee271c0cf8bcb1612436c82c824911c20c1603080ff04ad067e411819e84af21ec182419f849a067c068848b04ae108e5e58a0f011a10362c395d084af067c4cc819f0ce203445b58257124e1a5c34a8df30b0e401c5ea80f32289095e83991410819067e1268b7f08de19c406882f7138e122c12b874d0846067c5e59073143e284c86d8de3238e41642c4816103d61c6c3cb8bd116d653045ea4423ad5e0342206d3af1785067e237867110f2249c4bc94730d2e424c0608587033e44ec5ea42578006122c2dd942f12f2260c83990610492091c74f806101fe095a126d0f7175903465d080d11796117c242824d044210345ec94af0ea65c5c470867520f22f54403842308eb) (q (ReplayFast.packedGroup 6 0xc3e002800908c60c3c35784a911c241e42a184630d5e12a447388dd11c221ec046874d1bc61b9c3cb9069101e51cc74f80c114ae058454189930e9e186c2de8cdf22b6487c27185ab063a2b0c0a08027005e1c1c3c086b8861f00140048059044a0c3c8478315033e20ba18ac4830cc50c3e18a800500b247ec84781a10842127c1128009061e31cc5248c8518fa436c241858f02b623946f1808d0f02210c373874f09d9108624f823708f63e0218ac00500b247ec4b98315093e10ac2108c730906378c3cb84748a8739e42a18ca8905f19c42318de309521e5c47088e720f2237441790632e5e05844c9861b0b7a20c468a482f9cf23192187c0090ce2118c417848309023484695858f2d0607043e68d3d049e43cc34080f70eb60c3c83e80c10e9a4fea417c00908c6378cb9784a90f2e058447388dd1326186c2de8837106a20c44178d68906f20c469e48358012118c25488e110f651cc06480c311ce2374472884311be230cb978161011a378c37387970b1e1d3c4c9861b0b7a20c45a18d570f360e740b183a309da20b2418c23b0bc120be0e0841f2bae1f3470c8811100120b63a283de89db1ae43af870b0ef51086215842109da12049098d2a89db118c6f1808d2e5e12a43cb874d02c213b4470442188c6436c24188e11bc60234b9787970e9a0584276423ba25216b470b849f084105e6326823b030a4e6c2238178905742b4264d1bf125d00160029363099120a665494bd18a91e3e91193710cd51d6645d86e48d931af437244c99af219c45918005065a0164004858f04aa3354110868904121a5c6858929126621ec8348c8d08de0f54a398e9f0e9e030c06486c9083e10ac6b08d4f091216e41bb81630f1e236c03084c88d9319c434486971252342c19686c91a9e4accac546c98ce21a2434b892920f2424c3cb887b1d3e05841ea874f08de24cc6858221164611dc982933106ea358424485b90f1e236c030815109931af417443b390f641c20cfd4b30d0a0ecc128819f22f112ce23b82250706070424b93d527520bec2594005800a1b2402c84310012124c41195f921e2150c264473191da4f5a364c0590b8310c4248908f04cb208c9fe84eb2b3e08da002cd79001201642e08cd5093e1b2464694bd1a16163c0028973211e08dc7a393fd0af25764a0940059af200242e08cd5093e1b2464694bd1a1610cc4b9908f046e03dc9fe80a504fa001416c873b09d5001621980090b82335424f86c9191a52f468582250b1e001434c861b0e62353cb418d752252385c40882650f9a09e43d4880084cb353cb418d75061e030c0648225093e34cc6b093fd2a76121c3ac885f116a04dc1328083212d20463ef873b063a43ca132c225093e11649d482df061a0c2419d826529491d661bb848708de087c43d9079256622a474f909311560b7c17381630f361e7c22c874506263eea398c43304f654b46ba86271ae21cf405882d929264ff2002c009061e030c06494bd1a1634cc59181e5125224b443d907910c2210c74f9093285e04dc0b087970e9a1d3c00284ed1a9e1d1c0b1848d0eb21d7c398877a901f31cc2f18c548fd316343bc47d98e8e12323d1c1a316a51b163d189610d89176624285d88f171d4c35846b3a1b6238445782e12e2e1d4c49781fb0cea1ac435940598cbe04ca001c00300b100f6001803c891b000c2464789800625b23acc003105d1d1e001883a8e8b000c5554723800620c2006c00300191ba600188288dcb000c48d46cb800624da360c0030d811b1600189028d7f000c49a46bd800620da35dc00310591ae600191d08d67030466f903d19851ac623180fd10ed1abe2428483196d1a6e04495e28bef51e499591208bcb05a4b8d44a38112580a187d05d28e505f623690aa827b02242c685e4826704cc12a813d188a0c3c6bc8009013e356c20184631a82120c25188e110f605f464d84cf8cf24bca0bec13d061e31140048d4102fa04ca0fdd07927ca133c8b1417d9af2118c241809f1ab6100c25188e3010e127c0938d810ba63464ab6817d03f5174e231848309462384b8b875305c252ac267c65d157107eeab694a30ba6058412981fb1afd04f61878133001204f42fb8c37044a133c338848321b60234b8b88e70e9a303446e80f32ada264c34294e50ae6175c61e86271881198e2408d2a8bef00242c785f70cc6002412dc6712e2e1c4c12d8e790ea610f42018981130622c442188dd2a86551c3be899301961b9413b87090c5a4492331c5f7027a0c3c09982550cc51a4631484011361198e33180090d360dcc67c8403136218b4348469b8d36348420189b1024e18b469e85d31a711a6e1128483011a1d34079956d0d0a15cc2eb84068cc7198c8348cee8cc7002424190db011a239c3a688dd132618a4316866306e61a4687c8d108cc703cc34294d129ca35ea2fbc13304aa04cc18780090ce234cc2c785f71a9e11a43318d0b06e639e43a9898120fa22c4421875b14521df487995d904d61cbc3e487cd2c15198e834813c8c0f121ca0a45f7861e34cc004858f027a181c1708e791302260c45888dd125e17dc34c4607861e04f48348d0a83cf079cb2445f7adb6030481e45d381e653b20c9c7d721e504f61878133001204f461b8beb12e6064c26741f5925224cc9599576832719c423182250906) (ReplayFast.packedGroup 6 0x92015c02b09ee1f2c32093991032475c9d8815d27ba57f4879820f0af21d8c18e84e10e6a1532015d0690332179c3e59399005e00ac3388fe900623acc75f87f50fda1fe475a8ebb1d561c2c3c087b912e225bc45288fb012a3a8c03492031d5e43d475340959d66179c0d086050f623abc1e484f527fa01ac7534031a88e2df45b48167176d00ae3e59069033219c42c7884f0666186c34c8929125a21ec83c886111fe210c015815f0c32199404a803101ee15e440f8445089e11fc44b840908de202ca39874d01825a1a040d2ab26560ca2018c19902be02543e586190b6216bc017939905ee179c2c28769063a215c04087f50fe21bdc37a8ebf1eee3c9c8e480311f6d020630d80810182157c13a8083027109d60cc827f0e0a1fb417a833f1d7d020636e875b0cca55d4ad384d309ce1bfc19281b500ae020404182cb24c604e415c852f0e2a13d447b88f9224624743dc87810ef209d479142b983320cfc7518ea71d56512c75a408180ae066439f8081067e0ae47b7831307a6361443887bc86273964742812b1bf902562bf95b30129057e9cc87cb21ea13fc28085fd012a15dc2ba946d103e2b0c3fa87ed089a11440af88352552518442b80270ac21c1414581b4812b3e4c7588f311dc61fd43f687f91f163e3c8ef8f5a80570ccc83481990b1e213c33893990f9657f48f086050c024a542bf85850ec61da4015866b1b9636446da8d830fea0cfc28c8dbc8057478494a95fd0c361a6449988e9005e066433385610ab65734189807b07b61cfc19f80950fea4684015409580ae0b6417a8f6f04fe1fb4478877f0fe61c5c1e8886501291fce79d8f351c0a4ae4797473f913e3a0a1edc7fb07b50c4e0d0861b0d3224cc4749115222600ac1ed82d906260c2422c847f10263954ae482f519910f6e1fd87f30ff20b0c21a82f52392352a199d0690332163c42787cb005e4e642f388810c2a185c2d790f509fe215c450889b1dca3e247998f970aee15d41ed87171d2a3e643de873f066625344b448a1a1ea066419f8eb11d463a9c2bb857507b63a0c75c83331a4d22062c793990f960664afe91e111023a547c48eb3067e2284308815d03b201bc70885090256157c73548a19b7601f489380b30ac238440958e6a910347849cc95fd0342163c33887cb005e06642f3970b1136426419f8eb11d06228475780650e2a47f447c891d0f721ef43c085b9110122866c8807d224e02cc2b0889f9bee04ac72b484f8f9625cc86c811b21e61b648fd8113113a186c3fa87ed0ff215e407b91011d623e2c7c78f5b2572213a44ec0f10ed21f2c9d88611063a215c27395749137189c3168bfb0bc63062257c2eb095d1f4627b8e972b421f442aa487d90fa55b23d8d6b7090a122c5d443c987922e2a361c6c30f6220020c6c6850319226603a9110912f1a24b48489388fe4da4b4e8892912b02346694893811a3342440cde319a121f6111868501e627d2195cf891eda3ac41958f8a90ef2e343138b8e90df104c2b143c9971e2e241e48b8690d7199430a48578eae1d54013484fa67a1a62424c7ed0ff20f0a423d30b20e920ee2268429261520e69de8ae924ba40ba0c7c1d3031e044a3e7d527041d1cd639a8739004d102e27f87cf0c2d0f3e0b583ce85eb102c17a483789c65c9a41ac5af2d2618523e9c5af0f2908463e981c9042120be2d791d6905311745334727838e1c9a407c5a90d0227a23ecc5010c2d1c9e0de80248aa713dc2a946b38c8a492a357c0510651135e1ff8ec484d3135ca3a8269041e074c0898ad7202502a60e18433015256c20abc47b267d006e344884706a5003e00d800f0335008601081572569106e151841b2d31198e8d8856a8bb3030425144f989f25a5a1d8cac3004d09be457845d09060b841d891cc84db09b413786c886870d0c1ae45c98b0616142c98726879b0f3447345438f86099a276c15d2c4911d6207827b0706535c4ed9325248a0bb40bd802488af118c95993f6862b119c118430f94ae282212cc7a904b2064e18e819285cb1b1c92642938e9a55d2119d0210af223420bcc579204101662198216800b00146cf8058800b01640048179000a08cc1728ce3013e356c242846309520a4c4708c9b10f641e4b419473285e3604060874d22b60bcc91184e302810a4e04f8d5b090a118c25488e120f24d246c092230f66061487b876d093a027c6ad94fb0c9a1f0c3e487d71ada474c2f0888d0b5a139427182910246115a119c29305ca00140048179061e08cc2428828861f0a4c1728005001205e4a7d876d244643dc2ec8ac30fae05043f0858f08c612a447388dd1bc619c44ae869918aa5cbc0b085bd19be138c2f0429385ca00140bc906905250b9612a8178852708cca7d85d88467118c33884a911be41cc2e48a0f0d12161c12480f70eda160a0bcc059001200141878d4102f2338c04f8d5b01fa120c23193970952195c46f88e12c1a49b4839887b0f421d341218d810342193418a8c9b28e63a7c06081610d0215c410a8587010608ca0bcc30f000a01640048d41211e35b44b980f723f6068424f848316a2118c04f90db1ab6237c47088f507fa056c9b788b310f61c5c14987b31b0255fc87981790eb6326c19d8e871d3e0b943ec431599c603f404f8d5b0906118c35990771a32195c88696952c19)))) (q (q (ReplayFast.packedGroup 6 0x63a2ebd2c30faa21722b0d2c30faa20bc18e455f9d1e0734107455b8b26215ca75454da3ea4a820f0c1e11bee38240fb8e108a5f3b2476381f903ee37e2145c66905151426443907310f641e449386b489df38ac0f88dfe80231e1400844e184f6554c85c43db9832189c60b43c990ae0ca21c5d00300ea1f62199c66510d64be43084321864e1bf4190432b8f1a598a145d69b08b108a687a87f50fbe1c7cb198616840f0ddc0b38fd6840714b42908e34836b16a431c925e82bf03049e340b39be643a4a504011a7320042015cacb24910046015801106821f2c40b881b10760c72008c02b02be1fe43e583410792081c015815f0fea1fe43f687cb0c8a18e41a09069016656f4008838a816719043228639068202cc10182290b0a18640da831d2dea5612114c4ff0aea2b0c40f802705125bea101c6450c720d0430283db0b0a561418e40b38afe160c28081b5063a02cc14496d882bf057c145815f038e00ac1018fc7101e4a343e583410ce211dc13d832b030e289401f80950e9a1d5c42b932b01ee0c7427f881f0afa14242c3889282bf00ac3e5847702be16a419987ad10da01f490f892102fe08a222bc48109062e9a101c7cb0682080c9ee85931032140c27b8075200601ca0afd0690056080c3e5834108520cac0af83db07930e0c1e4415f8f96185c205861502be5bd21edd1e122950f2698582788717065c195433f8f5e20da03ec5a90c2201f48f4422995ae0094888822900ba3662199c2250c721eb42d4921f0bae5c9a195c477085209ecad583bf063a5a8a192c48118250c4e13d8a2685eb0d04167d5ab063908d62c78a0e840f00ac101c3410f9625cc879811b0af21da418e88570f5647ecb778112837b19cc3378c8a827335bc644965d1a95001e30180068263368cb2e412d925224cc4748456825733643148bf8805700ac31c85a90a0600ac436863920d204ac11a86390b524764a2a868108aa11442ed9197103e1ea418e412b8c721c4201fc1bd038e1c9c56b93a2805700ac01f8671025604b427b91850c8a4ec41e487cb1032068409885871d2e1f443b1831d040e1cd4523854c82631a2434b85b9124e47e45de412da0d204ac0158645007e0a2c0d081c90ce20f249cc87b10d1204b43138bc916fa2eac230858901a104b65bd8bcf2d062ed2095cfc7005500fe0158645007d016613e8f18807f04c401f802b03ca41a420580592762185c30988570b623e7c7768f870256067475f82170fba1f9c7db8fa70b7a1454386862e825703c409c957480b304c4205803f005641a427b82f5062601649ce82b90f8a215c0958561040504ae7d68e7502563a742bb95bd0ade4aac1af8324825704b40958f931eaa38742ba82cf1f661dbc7d34059833a0162189c03f21b10c1e107809485eb102c078815f0f8a215c13a8f9f027239d474e8f770ade04ac2ba8f551c3a3ecc16780451f4e499c75f427590ae03c42bb857b0ade2b0c273802682bf03c4435861504ea16bc2738857004e15c42ba8ac2826300ac01f82f502621f2c39380df037a071c30886652762205c0af820085eb1f2c01581c3007e071c0de82f48263071c0de8131012a15dc101413181e239d40528e1d025604c474e85771f250bd60788e752732205c008815f21763a7201fc02b007e0a2a15cc2272a4d0a2e3e5861708161f2c30a85af10ae19a4435939d0a020a2c04a81230aee1f3c801857085171f2c20580f1027209d643586150ae616bc42b41398092014c10a403f8056070c01f84f727ba164c9d881390e4e037c28180738cca080201fd0690056070c0e381bd007e01cc8a681390246400c0ce90df27621f2c3088665040215e440f844501020a2caba82c9056a09d2145c32106520aec16782758e5a215a100c57d21960c7209cd399002101ce09c8584807f41a401581c7037a182c30784ff005e00fc10080a50e4e025456b80df0aee15ec40f844d088a02042b788570f2a1fac2c7832a807f183c30581c3038e06f40e4803f033a437a01fc4ff273203c488a80111bea15d4561843304fa0b643f5873b004e5a8c3ca403187fa23ca015d069005600c427b85050faa00bc9618763079606642f3864127621ef439a831d12ce25bc48e90ed224623ec4a1803f1d6a13bc757403f8dba1904282802f083a200438086ff007e3e5478d91531eb900fea05803f1ee100c6834802b0faa00bc24c93d92586450cadb83cb0332179c3de867112de23ec039861b0fea1fb43fc827500620a2c3d881a100d238641f98eaf036a0e24280857b01290a2e5b78b872d062e3a13ac02b228641a403987f90fda1fd43ea92c30ed212649ec95b704ea38641fa83f30712215c0da828b0af615e403b861920061b7a145c2a9012909d68a187f90fda1fd430d87d5005e179c1e587bd12ce448c33892c30ed24f640d086050c02075c0e7827510ae06d494a8025012a037c07b8579060e15bc9558a610b163dbc7c78ed31c1d09d61c59692836b1da418e885709ce0a2c3824073833201cc7f480311d6501ce3ea92c30ed201cc30a861710d616bc2d885010aea15ec18e8857012a139c2b54073a5861da424c87d527b256dc0eb81cf02be01cc2bd90032762184418e8665219501ce04a857f01e237d4a8b807305760b2c2b7969910ad057e2ba85790273227404ac1b501be) (q (ReplayFast.packedGroup 6 0x358a106c20d1aa2335c6868d350ea62cac2cb89551292214c07b81110216019c6478f9b05321c3c172868504460eec335406789160b843a9822108d219e485685bb018e20344bc8981110e22d446988b1048646ec19a957f06f60de451480670ebe09b24aac0c101d216ec6474949929a35dcb418c8f0d0a252414c494d8d0244ec4a4d1a70ad9251e0d896310495251624c87cd083e06ecb35480d88d241e4406420dab4a0db41064305890a436c46f88e120e609241828246841b0d9c1068d23198a33ec48f8c7f0d0a03a4242971721b6165c14c856d0cae237c8d390732906160a48fc4850c6719e4b8b441b8eea3d7a1ddc909255d0e5e2cb93390c660522106c36d072e08341b3840308360eec60e891f181d106e20d8cf12cf6319a20dc4030836247e24190db121f2544470441ba7ce423c60e420d872e0d9c106843511c241e49a4887b121e319c68b86791d3e04740b0841b181d243e2e98a5318e90e5e1b68367121d0e4e1708753072e0e4c55e9372921f0f9422e84a911c241e49a4890f128a247c20189511a7e525460e491f88ba0f9425488e120f24d2448f8945844632ac68b9495181e51545788d18923f11741f284a911c241e49a488df20e65c5c2e98657197234fc1239495034230744368af11a81243e22e83e509522384ab8890f2566319c48f8c74921f0f9421a88e120f24d2443d88df0252251468b8c67121e1a0484994730f9a1e5c060926b120525164eb85d318e9250e34292da921f41e443d88b320e6547422e95710d9a243ca17909328e63a7c3a787510f3605b40b1839d11a602dc0698855114e1afc374875f052e0ce4080806111ea333a487cc7518ae243c6438c990f821c6a48dc685123521c64388972927f1a144844397a6d60e5cb1b8300927b07ec4704937840624da49cd1490fbe43ca101c93904061dba49cc51b0a4e14a471c45159c92410c28a8e3e926f38dc72346bb82aa461a081d6471ae5018e03186bb020524d6055814e8007000c94b492b8b0e05220e8c0ab212905be24f8115049e05bc0e881cb01c924962cb814f013203920a5c31d0b0502be057859f0295246e4848fda923303dc00a491389ca15b229bd5470a6e0bfa276c74d0b0e1de2137c225022a093c2cb866b09da15fa0b7c597047615b201ec15102de00f2116c87b04de08b210ac0ab042922e645c91ba9203045c480490fa42a321a484c0e90446165c0c889f49207165c865827892031db442948ff8c3e351a460c45f118123f638386c0870f114c1c393f8907b118c1fe81fb285518ce088802484ff1cec13f82dc85df0bbcad1443b8876234a20dc0ab086656a21ecc2df12324922151c49910790a1620f87cd2aaa02ac1b392d9054618cc169841b07b20424142802480b702b402d417782ee061c01244f18b3213c247bc1a12b5923ce237837702c61e6c1d1879f11520f741738744910b2214a69426185da4ce212fc25f04c2234a478c57926d923be234846f17c123b64109148918323049ac48d795722382460d4290c2502660888098915b1f3413c45c58f421712450c46f2161138613d90b909c240fc4ed489f906612323c4c3fd087114867a48f4b0a423d0a3b7d039209e148c72446599f9a1bac71945cb83ba1962260c1510f1112d61b884bc8833127c8fd94772a6d0a6e338937e832f19c49f241958f9a1dba053c4130706089444980a705de4c2c3d3829a820f11c420c40e18b96065a06ac4b50982041c0ca870f0122111c07080d5059a4c5a156c2ad204522763d0920a8d53069c354489b83ba3b92354c3ff0d51225e343932691270894053841304f6554a440c7ad1b6d21c607b8338863711ec18d4607834e181a433c2ed014e5412432d4d319f9216608b885890bb208c96e4285850a099a42cc36705464e7a184c30913b50c6e24f831a8f07188c3c1484f8706103c13d83bf2c5a4afa41dc45308920f0a0cdd1a52cd6066a41bc4770a8b104c2a248358c92232235dc6bb10b120be245937e8ff7237ca5747f38b121a623f8d67906b91946242865083e31f7447041e988c219cc344848503e21a543c181e92d6d1f9e2408e6c8fbb41e473c47cf8b1e4f2a3e2d0e71cf1125622f845d172d07c623087c5092a4fdc43c81f123f11f1682d8461092a07dc9fb47b1872a316a3d7c0af029d09362c7824d1cf111ce239836f268d1cce2378732813302640a6473388d2312a1edc3db0c5a18a469b41e983d2251a23ac47b08e918de31b873284b7163c12d4439891210e224ac6731609049e2018126800f1814003420788ce081a1dbc3b72bc908ee112823a8837125420d4157884e055a3cac43321dd1e3630e92fe8a07190428144d98c3e13623bfc0110009151e23885468edf125451647578252004239fc46f15b91cb6237922c8e370ff46c4471188c23a1a386c48527691c06237871a8dff1214b5b46938ce61a4a37ec5211c95180e33886028def43a46f946f58ce611843c146b589ee16642bf46678b9e24ca317c1a107691866433800c8b0316642c043c7878e1d34a5b43b388ee0eca089c1131d1d184e22f897a889f420c22780be808f1fbc023460f86821eac01342d58ff21fd416a460b8af60072301c4630f05180687a86010c250ece83c930f0765180687a96ca8baf0e8476641cd8392175a0c7c24f039a) (ReplayFast.packedGroup 6 0x3532031c385028a090431b813316c22e5c3388bb316ea0b8423587852af6208c10f80091762452495884870eb6249c49488a9116621ec1be9707018e033c0314133870a051431b855f0c6e1a3409986870ce2225c494887b20f2193ca64860928e650bc67b80c10e9a0a4a327c20918b504ce099878519e652f463b4637875e2ecc67991cf0ce2163c10487530d0e41f46a7875b0039157e5b08c03297a2f821c2c49f2902157c0c383848abf0e14352838506e6524c9fe849f0f2208da2a6c58f0c3a17e2202c58f12750e16ad2802c822b127c00e8341022a1eac18e416f844a51540b7430998be322c64682cf9cf2439c3c6403b8ce2163c1ea86970e9a24a401d9574805b151c01642938476456a035d473285e03041494041849a3172016c145005a47ec008849f28ee029c0ef815508ee08944b9811b1b2e412c020838511021a344e6806a851b2de40598bc880d73d544248f48808310a4184402d8d1a0dcc035800512e6046c8fd81451eaa0a341e584130f9a0a8c0208f41005e15ec140802d080a3d1478888cf0bd2448c7a492a30fda3d42146c49f28ee47ec55381df0cca1a041c28155139a3d249529693059d01ae4b9849f0bce21bc00e83410f96157c9fe831d0af615e401784e7051a3ca47a28f471e863c4438b806b09ea141c2a6447588ea11e411293c30d0a03ccab694d10cd605ec53b820f0b6a094c36387a72c4a15fc895857306224012278c0f70ddd138634b94df1251132e2c9863710290516ad281448967433c73c445788ae167c26584b31835132e311862d1a71063e0c786230c5234f222bc45718361524259c621182d115e311862d0a9234e2229d24f02fe057490f418f9832187460d4115822a165c2bf84ff10ae063a051c0a3029d0fce06380628653189c3f9431388520bb20c7c0eb022a165cb77818e86170c2cb8b8bdc861718a4b8b8c6285f7167c2a4426f88c219cc241826f2c1a284c8a385bd2e2e302a137c673090602cc4a486232e2e34520b7c49f0d0205bc13742ed86da138214ac2ed017d0946338861d0c422fa429c8be6837f10ac326933283270454b2d937b037206fc2cb857f01ca160c278906e80c70cdc19d825d00c5061e4b9849f0856061c11b82fb2ac6132c3d38192828b0a540a283130efe1a1c1288ba50ce2118c241914701a2188430e858720d22ed45db854916e90946343858f074a19c423190c921fe1a5c23f84810e9a24a468d906910f6107c3e681c1128a0fcc634825107ea111c22996eb00ee030418582b106510e962c7848321910c4e14a814506262e5c20c8ba486270a540a2831319ca52f432743138b1e120c8648fc70009051621583a5096605144af845708c61dfc3438671028a08946f191470f2e186c30e83130f8e2df24afc4630ce21dfc343858f13ce1a5c0688481125231ac43d907920b63a244a9c161129f1e5c6db4893890220c6339846113cd0e96418867129260e945ca84572e2d0e96a4984a106e649f4418858f074a001434390c90412120467343a5885610440e187cb003a0e943ad8ce712a631aa418c463044a120c25488e711ba19c4b8b8de30f2e3f1c00286870f1a279cb7e8b9f0c361f1e0c588308ef73f1c192464f833e31a22b1c7c72ced12c613d952c830f127c27584cb030e193a192c68700090a5614a832516be2d84241867121b65c5c4738b5d093e23743bf8011014e1e345b48681154d0c9614a858f096230442b18c010efe029c19290c88ac719c4b8b82090e26120434383fb1826158c00244b18b1e120c25886712e2e43243bf8c028963120c2c784b121921dfa258c4830b1e1a3425890c902651a4611d90868963120c11283410f96106433890db2c1a51544738c0b11ba264c30d85bd0c4e4bdc3a08a13181206dc5ee441983e2436a14ac67108320a545d28691172a1dfc3c18897174e24a425888928d2319c434697171cf2115c4c1886f11ba225c099429588c619c425082250906436cb8b960d24da2384473875111ba225c002877f06e62e5c43787cb21b251545cc93fd173e100431482950d321fe43fb87752019106623186710d1a163c4af86910efe004434387830c46521487f89b1125224b43a683fb10f641e44218e890f2e106468d87cd05461d6c3bd872f1002253c34280f32ada2584a9e865492c317542b9494f98d225cc82d80f703e64f1220cc89308ee09ec20c469192be118c2c7825b094208943468ce512c211e4342869102661a1c3c190ff19ce1d34209838328020ed4151925b24ca253cad383c08d2321bcb108ce70d2233b24b0c3730ce208943468c5912e60e9c07b8ced28aa04cc3438623278a3d24044864919d5257e338858f04b6089424190db2c1a432447288e70f2e00143bf884311ba264c30d86290f9600743ad877b0e5e2004214945519ed255eab68087214525563d69610929319cc58943d78eb60432173c2a30eb646ea14acdd71f963fbc366829507ae1e0445482e70d711e0e343848108c619c42008782920718b49c2480d88ca0b8424592e514511c3e232848b07250eee34280e905320b9448143ab86ee119447083bb117a0eaa31dc63b28810eee46f88e111a641e4b22420d86e2083408a8973041b0db4106437baca6385c42b420d86ce08321bcc469166109b64bc88b511a646ec1bb875b0546))) (q (ReplayFast.packedGroup 6 0x10ac23a84c10c3a5ae2260c1ad18e511d617687cb0796115e242842b161241640d095bf21ea02ac99b42ed8efe121423186890ce2471c30e84b113ce2eaa0a5c14b01ce31b421581ad81d60bb20abc4890d1219c434a96b727fe24a40d6887b04ae02d4a39414b85421dfc0a58ba90d1219c4215858f0d2e16e44948d2529be0e0c0ab8c6c85430a842588cb4854310ac1508cb70f1a24a4a6f906918910a863e580110c8a17d4624928d08560a840e38190854319142fa8c49251a10acadf85010323023c176414b834206c41da8d2481f704540168191054203ec0c5952d0c9a1eb4141814a831f06845848246829712142318689141e12a42c388df20e6487c12485ab01ee052a07dc19108ae0a84242867108ea063c26080fb0c3a5b241da44c1ae2e33ba0c7c129054219142fa87cb031d11d6b8b8cec831f12143389717031e2c24313905919d6068440c445783220a8424284630d1219c450791c7095249b46f185870c36237c3a6879720e641640d083b5065e279cb60432f88561f2cadf880110d615c42b595392e110a863448ce9054234c410488cd0d3a2ea42c38d2f01565132150cce90d120a84674832f0c36187431388cd1a6634bc2c3834107090a863448209175106463388cb1193a118c0c882a1196a54b41358e792e2e260421e8681116214da150cc9d0ce239e4b8b898309022374657878d082232da0c8cc9d196219c415088cd2e2e1a1c2408191196d0f6e3c6803d8ce612143448927125241cc43d803c879b137c0124385815a1f4201ed0590492416c01e96ea81f718743c696b7126606c407d429b8ce239e42c492fc852f025c1244191882232ba04bc061098208ba04ac0970129063e34486710d2a24a483c8e7910f60cbc62c8a9108c64f0437f823100c202d412b40fb91d203ea08ac18f022a30440168cad03223484311867121020a4eabd8d1a83231e140c7c115182200b46568d1d090a063c14d8d20831f045468e8115182200b465681e918d21a1424286890ce2118cb8b89e719ca2e940a2c9092ad904562a38115005a2fc460a8485028a2f7c1878b5f080a0a4a0a2c115005a2fc43448c15090a19c423189e701f22d7a08ac02d03220a5c0c7811508ee0514311862d0c520e140f48c7318de171c63843859a6634bc2e38d30828b05140f48385076a19c40d086fe828b1a24636867108ea15148b341158d1204541e68c6d065e18b40a28456879b07a4242815318b10cbe338883f09c1063e0168191052e063c23b877f0c46069419784850ce25ada197c689175231b433884750b1e0f34349418f805a064414b818f0f5a0dcc7a88da91eaa0cbc7a48623074f5154002432f8b6e18e43fa87e1000a3d2c01781a50e161e0476d832f03ba256c1e591ca831f0454338801108ee1dfc0c7889726fe420449484851a4a15146364297996231241d38cb507b60a5c64e840581d60c4a14bc6730e2642b414b81f716690f6e6588405054211dc3bf8783290a32bc1e6c54512510e9e3148609074e32dc2c382a10b120d04659864127ba1f4409f8f48828b171c69741158d1204540f48145079a31c21ddc74d05310a862c78b8483234f0c23c8223005a0a847ed905102f619c41dd84fd07b606440c744fd8d121a54493892920e641e423a83b524b636640d0807b20b22b5c270ce7919d111d634490811a4a1214b6b43bb88f23f6c0bd93c3044632c423a8caf076a496c6cc87cd00f62b5c1dd44758d0a1e0c4848cb685431a1423c906925da470411e83730ce20bf420282a10c360f6c0c787cb09fa0e2ca2142a18d12015c7aa86951e92420449987f50fda1f844748f4b1ea200bc38587810f7625c445282a11e5201ec1da80fb81f63492202ccb1170a096c64e43d5836216e21c2cc49159e31aa1bec74d2ca50a5e3a990ad0b76260c2cb80c111ba451434c858919650a4e0a98c0082df117c33791c6822b32c460a8d31022a1a2437b4145872a316208acc1519d234c43518c6c81f70e5467340c7861e2f7a031c6712e0900b60168193005a018c0a280c71a3a1b4c0a28063005a031c5d28ce501f652f463440fb833e00b2063c6a508562ea493e8c6d0ce6031c3bf86870b1e1382063cba9297a33a2016c14500c600b4063964f1a39031eb2780f918da031c67480fb02de34c207dcc150c12045469940c7982a39e44c1906102de1a8c698402d80c600b45d280c7075e31a4b5494bd19c9031e03181451a3a305406380050c461a1c24f8ba90b1e089434c892901f631b48fd9477279a33a423b80a710ce365c82f8429260903ee0028687093e2ea4104847519d1031e5d4858f00220074674966f0eb646ca031d5a5070a03ec03180c7028a1b4c5d940fb818e018c1c2814508421dfc3698c770ce61a1c2c78697125241e443d89271166087c57083d51d3e51cc849874f0e9a1d4401b80c101860a4c6a685a5275a05943cc88bb0ab21b94391875f01f604ce14b8338818f018c1c28145018e2ecc5cb82e1211e25cc5d880f7090e39e44bc88b306761d6c4118874819f19cc20240c780c605141c280c70b8233cc63b86730b1e562449d40c7833e018e1c2814500c6031cb548bb2818f0e140a28063018e5aa461040c780c65aa40318385028a41a43bf8c77256224b4430897301ee1a1c2c781350d3603046a594ed0166) (q (ReplayFast.packedGroup 6 0x2492039c6730cde314a01fc03f000a045401680810916028403980630c3606b4215823d04ba118450984a902c2237c83994d520b1097607580630c361a242cb8a0f1bc6023458485890f2e1d341248c9305de15bc07b84d50afe05048f7423d8ce2018c30d8463047a12a450988df02c241cc82c81a10c5506b6338848b00c61a2409481ad05ee09740f48a11060909765f58629011a0df464b41ad8916118c25488df20e64164344824911c221ec03181ad0b6e08f40f48a11012d08f6b8b8c64835b09bc1854073891601ca050c48b000a04a4591867101423234150861b0b2e063c21581ad1a1603ac130823d1aea54b484587ad08a6594c897831722d508f6002848b02522c8c150861b0ce2165c0c7842b035a342c075846f0d12189c6b884d5015a0f6c404880b0f2e1d3417794e50282199440095450e6906b634480050d3a39e46b880ad07b5063e3468c37139a18b429a40a189160014346905124fa30dc4e696b7210206841da8d608103335424186710102315450997171bc605844a78ca881033354241800500e70eec046405f8142009201fc115005a01cc1a0808100be4a34322818f0ce206b401f877e835b006c344836f0906118c4ae84a90b0e162446f90730492416407b81a10b0615fc28081ad01ca1f2c18e886b219506b65bd891f1739063e322842b251a088c23c868503060974335823f0c1a116c04d821880bf0204344836f00be063c3bf8757080a06b411e8589141d06b634490db00c61c04314862717cd063e24180810d120dbc0d6818f0ce2118c00d895d0b1208f61ea8c90835b19bcb6f86290c4e5c5c604418f880a0dcc11e818e8103020440786710c8a4a3424187cb04ba0a340d6803f21b62384473907911ba0a24176832905250bb68568ca4851b19c4241801106e6436c470907905123d2450997171bc616f4653425da51a11e434293c3030608fc06e845b0e4e1f620c7c01129f9020624187cb00be063c3bf80eb0b2e00bc14685890102225466c874d0dbe140a040c77f0b2e03ac23b805f0906097486d8de3011a237c3cb874d0ee222ccb77928f0ae20cdc33282df0a060202146c77f06da3d1a12ec71704ba378c04687510f321d3c35c418f80be19c424190db11c2239c43d907911ba063c202846304ea0a248538292851339e4623427597b642b45f7418f80be0dcc7aa823d031e163c5ad8b8f25222dba0c7c6991e8e5b542c9818f0c4e04aa039c02d022a0f5c039828c835b165c176407389160d04202805f0ce201cc946842b0c8a0e140d6803f04ea322c1898d0884eb189c64483131a0d00fe1a0864508564a3402f859708ee09d43b48763063a183c42b82892ac600fc197427581d609842cb8853277615f401284ff04e90c4e24586891cf202ac1ed41ad8f96165c1a096b727fe068407b840b10d6185442981ad210a183c334831d01ca20044fa964080e701cc02fc7cb06821eb42d4863900be5154490807d067e50dc0134073880a165c0948341071603ac1898c8b163a0a84b85850309ee01ca189c48b068204a42cb8405071603ac338831317ca18a4b5b908103420ed4640438b8716322c58e84111a110e2e344838b016627f4603841185421d4cb8585bb0a0613dc060807287172f941c58c5e880b11e448d43db92f2260c8399061048e23dc74f438b8f8a37ca146c02d022a0f5c008837300221a2414684110ce2006c5cd8bbd05c239e4236869d12f225dc2e68bc6851b1a246d48f5528aa19c411e801b051a2d9200dc58f003508f63e5802f068211e434284ab238208f417c80570a023d1438a84f511f224743dc87811ea21eac3f6831d07164e821c2c6450b320e121ebc3db07ae313c21b8405194510de3e5846f043e0d041708e791302260c4c288b120c228a474f826b02c2255466994a117ee10ac20883c5198e1eac243831d11b6207c1ba8e6887b703e41ebc0111716328c1eb94bd189d0f5e2c7962119a619bc126875308da189c83e83d719a10a86339848b0d125adc9ff869500c203fc494907905410f5659983cd923e0c121b7c48b27ba043407b875b0492222c83988b711be10da176c4f7015a4f742a7811102160f32150d0ad04ad0a4eb8b8ca6835b165c9c1418f994e282c629414b88be4e5a08ac095022a052c0c78d1d035a0dbc15741ad805a02546568689174a163c0a5818f1a3a41a463486730d2e06b4493907329a60a4a0d6c095031e34743c28d20831f0254150818f18d211843398129035a00b465684850d122aec08a81e51612416412483db29b6025a150c095005a32b411a8ba4835b02540a5877f031e31a42308673005a32b42428689157604540f28b0920b209240d688e10e0221ec04b41ad82961dfc04a802d195a063c63484612d85063e4a1814b805a02546568689022a33940a58d1d0862063c5d2869d1cf2347c4c190e500b641847858c68831f0254672802d0bf632b20a5c09519ca00b41cc8cac812b151c04a40fb8b1e0f5204ac02d022a03ec150814b031e06b404a84b11a51025608a802d01f60a840a581ad05da115c242868908562c2482c824929a6068407b8d3d249e062c32687ad1242025410c44578f96045401680fb0542052c176818f08ad06b617680e7031e10ac23a81ac831f1214344818f076906b60d68c6a88eb0bb407384850ce2) (ReplayFast.packedGroup 6 0x11c44119347057a21a21f7c391007a0254245803f0d0e002c25784b10c361884264818b0f5a1354231939708a60f6c0d083ee89ab530468344c98c3a179c08683211a0112c624586872d6e1a540d889330b9e33f2257d60f0015114e3ca8b9c88231cc4aae43db81564fba1eac979130641cc8308247012f41cc110824904be025a01ec00b04aa00f4407952d0c9a1eb4215818b042e424403782b508a636640f1436397360d163388a3a865f24a4499907911d252bc24083d4832b2e6c07d8cfc807b00f493e800a821b342430e8d0a80831cd4400403d8082043401e825512022e0a0abc8651a1500f60868041007a24045b8403d821a0104338832d0722002c0f28157007a24040ca430988de21ec83c95d5045d065630d8b9f0c3a189c2158009032a2e7201ec48508de1a24110869527825adc494887b0d9a00f404b4157821a010400581570c360c248358d09085618743138d0b032a341a184cb9f17361874156c7850011055e2378689021a01043388695125221ec83c822f101205843cb8901133e2e6c0ab8ed117310436020867104aa0ab40868b6f001641ac0c7cc4f2e2e1204a7d8c4c821b09540c782ad008224045c78e7913062374a4783290eda00240868b8c855b063c338832e831f063c0208255055a24045c742ad801610ac30e89010c3621dc0ca8008831f063c9b186710fb64e64184418f808224049b1891f179218749cc80088083063c3388345055a1a2434a892720e604a49cc800529a653ec02042ad831e0c3c15686890ce20d1434a892720e604a49cc800529a64d8ca7d8cfc868b186c0c7800b08560ab41a28c630c3a189c632819518c10d16094830f2732001430e93631a110ab62fd818f8252063c15642ed8f0a32a20c7c00b025210ac0c78255297a186c629861d0c4e00140ca8c50855b09540c7861b001610ac65380a10c3a00140cac3410f960ab4a9a418f84aa063c1768c46831f4d0c0c793cd0d0e0c9a0c7c46f04aa328c12a8671032a3284240818f064f4e6400242adaace099a0c7c68713cd043e0d8870c82130504400400b831e0e4413a810f031e0e4413a800b2a5636641a282a280170e4413a818f00161dfc34380f107b641a433882ad02120c9c61580fb16c90c9e33886870b862d8c190cb0929a50ab65fb8b5b17ea224c5ed40f1831e0e4413a810f0efe188c008847707b603c41c190a91b9636ec1da8d99055a2122078c39104ea063c087906901e1043e24e950108ee0d8c0878da9095d03c61c88275031e0d7c1ed818f002207743bf8623072209d4005849d2a0211dc17590dd018203c459c876b064206946cd8eed1dca54343b287ed0ff2215c97843218ce2225c494887b06425bac3c18c4c86434334627410f88ee0bac1b180eb01b210441938321021e0092178cbfd0c422fe20c7c18f24f605ec976868504460e4413a93990f1d063e2a383db072209d40c7867109621354264839104ea0bc46068c07090a2c24a6990590c5e301226acbdb17de52f44808b5a89932f943ed8bdc85e3247ca5e890116c9063e2a3839104ea12c4178818f0992317c63284d3890a2c24b72418f8ce20e4413a84d103d2063c68586232102065467e418f8ce239e446689830b0e237444b818f0d290bc61c8827507b6151c25884d10ce20bc46548ca30f06065465044d18d0e240400244c99cf225e44c2907311d23a341ca84c1a9f63202258c391273209d21c3c63922710bc673c88cd0d3a260c2c388dd1be6225c66f8c550a92336a084c485091230aa06cc2f10212036405f410f821e0e1a255c68523820bf223ad6011251115e7e686590dd61b5c34f44378ff2382a20cc51320910a0614095da88230d8c175847728110f6e1c8825504e90396340811102160394489802484eb151c13a43d59cf2328213ac03f022a00b413a83d507b61064208822109061a1c031861d0ce2118c86d8b09141e2384a7982470b0e21ec83c86cd012e0942208c4830d0e2f6c338841108c2436cb6f80d111c218842c390790a722fe220cc3db25da104424180630c3a082c04683bb16d1104624186870ce22fec231810487b7179c3468bf713fa178c5b283db17ca0a8431089cd05f630ca1edcbf70ce2122c2f3868d25da2734b5b81a103620ed461543d587aa19c4333889687ab41a4338882f112e313c494846f0fc90e2e5fb94d3185509d601f8687022a00b41ea838b07b6120c23184a911be2384839907904ea0884a7982470906118c25488e711ba1e34470887b0ce25c5c366809717b90f6e34385e70d1a2f945fb89fd180e19c400d869d0542233461985d113990e2e338882f07150f561ea83d707aa122c34385e707b61044976840488231874031440582a6302a1edc68d180e23342c786711cf22d944c1905111ba273434a43d78ce220ba1eac3d517ee10645f743d58ce20e2e44b8929126641e447490db1cf2328a1bec493097900fe2a3803e86df19cc197c689062f1f1434a4313929a160a02fc1110216017a185c32304350bb61268b6e852f165c34084d1002a515415c84d3022203948af429385c2132473c428d88c21a2424190db0ff62384380907310f60a5c82c426f88de1a249ff96b70d2a43a404b425d88de142211ec685053203a499641ad88c64e5a095c12b0c4e18b45fd40a1994e189c65240818156))))) (q (q (q (ReplayFast.packedGroup 6 0x19c422f84850d12279a07fc0730312000c132899308ca05441d6876d000a160c310859318a101ce0c480030ce22dbc3ed8b7080c30ddcb0a94d28007000c030807301fe165c14b85831a1618840d68d0681ff01cc07f867308d6165c2c1894d018212cc11840ff800601840398597052e160c6468621035a3222001c90102de01840948193037a1a243398695125221ec01e8a9f19e633a418a95d3091600dc9ff96b701fe000a0dec16f06de064e0b7806100e6317c2cb8583032606b605684db0c9614fca0f89bc83271a2414d8c8882df01840398189189e05bc0b9c29719aa188417d8cd082df06240308c4f194601cc14b8cd50f8a523a030c90102e601840398193035a05bc0de82fb052e34420dec589143d05be344861b025218842cb8583037a02b426d816e837b33ac5528304835b01cc0308173123e064e242861b007a0e6462d845d0952237c2cb829720e6160c8428c650ed21884a698c6118ba107c3e682d70a7e5014400417380c201cc48081890d0205442cb8173193a436c17d88e1194a1cb43108ca882e719cc2c1894d018212ccb7541518312312486d825911c1018603981510b6e19c4030416f8a7e507c2ab40618d1207949e086ff0d2a24a4499887b11d20e540c9806082a324040398671031204e422e815112661f144748143193905460c48151291e1a642c4801505f6336a0a8c18904ca005434a868718a904e601e844b193d0186030803d0f622a5c82d96eb006e05440b980b50c3101ce4808073037a079c0c4816f0272322c68496431a1206246698689043235d401e8d4d08ce574c0b081ac84334f7434e8d6e835b06246698d310b2e122c344803d0c4235bc056843321c21cf410c91b92c3a0b640d090f507da091c46488870f2e41e4404413982de189c30e81ad007a04e44418985050a4f748568d06850b39e46854139827259749ee8d4e835b32249ee8c8c82df06f4094803d082205bc58e8c8b054234c20b7c6890d2a24a483c887b007a06b4b2e90ad19e5043e1fe810e80e701cc34481e7025205bc15e82852d062aa4480830519d90af615e803d123e33dc30e862719f24f7467a42bd88c219cc24286890dea5adc34a83fb034224a443d91e7045d05be039816f050a318c30e862718ca4f746304285873201ca116c49d010a0d743d98291111905be0c482bd02dd01ce094818900e60a1422e89010b2e119410f85830eb65a0c6538cb521b60b8424188df11c2284c459822d02da058c1f9446598a618743138464850b00f4660861d0c4e330c9ee8cbe80e7062403984af050a523c34c968319be16249ee8cd8895f0624629826506521e34232cc5127ba3152039c073007a327c480844b947a04520f3c1e7037a186c0c4803d08221a2434a892910f641e422584652cba39e468444658c361a2434a892920f200f473c8cf28897186c0f381bd007a062420881ad8d121a54494907903591046627829d997a5a0c66941e78c36079c14e82bd8ce2064a14ec1e7031201cc30d829d050a523c34a8699057a337c2c4864319b10af6b2e887b11c2436c32284d1196d0a16494893310f623a4b2e88291996436c1428cb4853b062462982650f1a0ca462a864318a109960c4892904b341e414441e78c36079c2428689031225240b741e7831200f46608c9f0f8a1e341948cc30c8632fa0c9c45d238d05be01e8c7b18b605bc6254189832606061128e17093e096424f8023046d010e34085df0bc216b4272844a804706242728e5a8027004c0c08043004506e6a5994990372079c14e4193833e064c3bd841104aa12bc24f82bd1a12423c2188264857b064c2088255005a12bc1048b9f16fa2f24232821f211e0af45e044af9f8e0954016845d0822064c0028687095e2e7c6318ced0ce612c624189e6895f1a1c25787cf005a117463884830cd912be3388a3d175510467e38255005a064c1f7c00507b7394c3c643179052436c69542bd86ee423c5e0897301ee208c981914926b61d6c48b8baa842f163c2fc41ad9cf2317a0c5c61d14e9043608b8146820b11b48d64095844e16b4335403d8ce204341c8803d007e00b404a81050a8e06b430e8217072200f401f81ad0c42151c04a8105021a00b4005818b0f5a28f4a608cd0842f28f466941ad872200f418b8105821a0e4401e803f0d0e00b404a800b0a8e328c2318105194e062c3d680d10b124fc46524105821a0e4401e802d0a8e328c2318095090600fc3438104821b002c0d6940f001606b40c18f9b057a186c0868217001606b40c1842b007a0f6c1c8803f012a122cb8b861d00362f221edc7ad2a5a422c81e9497234620ec14185ab089a15a418e874b0282207a10bc00b133206b63388391007a0254245800b007e1a1c08684af057a186c30e81ad07de085c1ed81a1048e0a363ee8886842f5c5c64541ad872200f401f82bd0c3a188430d84af021a1a1c04a800b042e06b40c5879516f6082c64441ad991606b45be42178722002c21581e508220a340c582170f2a06845a98bc6851b2f244df828c862f00fc343831687df0e4401e803f0c3a025424586870016079423783d51cf10af61c8803d007e1a1c34a89290fba04361c8803d012a122c005803f0d0e179c1f783b50f9a0684b5b82470c36188483988df057a446c30d842b021a485c68342bd9b32) (q (ReplayFast.packedGroup 6 0x124c41185be815b1a042cb809501ca0c4a02dc18f0312016c65380ad173e000c338801b26c633b2056c00321ca063c0c4805b194e318c01e8cf708d219c400181730c361e1468a80ad0c4204e20b9c003031e062402d8ca702522aa41508ced06d20aba02dc1ad0376063c00181cd03a2063c0dd81cd2d06000c3c2818f037607342188689031200f40b98c65040a062c2c4816100b631820e6c03d18b6000c0e68b970bc64d8c08a41cd807a2a5c00181290f0a208c67c93030c3a0da41508114837b163c9e441bb800626640c78003031200f464f8c4702e2062c176418f800626640dd818f000606240e685fb037907365c78e7912f206dc83994d32af62f020decc530f9e1a1c3c28cde837706b40dd818f000606f40e681d18f0a0fba0e6c689007a1f3c0ce41bd831e000c73c898311ba1e3415641bb8cde063c0018189007a06ec3c280050d0e15320ddcb6f2d062e1a0dbc785000906b64cc8002833b193c5ba4195861608720b9c6270c3a324cabd8172815b02b4344843102e6016c10d8161034206ec0ce804b045e21e443d90731252091434b80f71255064e34484750d29063e45f800282e710c402d8653015a595410d815782aa078a0a8c6870d12335209cc3db1a1d03fe32284f727620e12062c1c9212902860559590813b07240e8407383420852001c073013a001400180a10312328c5cd85e3273233a204ec0a1000619c40398b9b0312328c0ca85e30f9a488c67440038006088c06294550312000c03980a1018a03fc3e28685044619ac2d781390572190c27b85930fa2080406e809c827304e434483448273334c1948cd081ff2e2c344869d019e2f1a062c7c5014201cc00180050d0e1e341a2868517920254466869d030a161c5e394ed298214fc22d86f909f648f2050c46301fe028434484850cd9028606280ff0142000c11181890ce204e4a2a8ca90d0e28ea09cc0a1031200f464f893311d2436c414821881ff03fc03980a103122e0c3448003018a061433886970b0e06245c184850d122c242c48249173a14fc07b94c12c2e160a07fc073014206245c18485007a125476c40c5814201cc0018189018a08d407f8ca70f1a00140678329194903fe11a892920f200f464f9349194d03160508073000606245c18b9f0d1203143c6911f000a189c0678b9c818b00f47298b9681430e6406280730006088c0c480a1000a51549cc8671147a32d2050c68704120282062c66f014201cc0018189059e0014322939906e6033c07f858b0c4e031207fca3d1965033e11186850cd616bc15c87cb036e2062062c1890d323ffc0e6832e814301cc0018223031200f45c380a1171e515400286870ce239e4b8b869d130210f45c688b129de24ba050c6710f424d244fb8983130a2e2446e88e90f1a436c0028211170901ce0018067a8d211247cd8175296603a4a4a859726720e5c04e823c8007028407f800301ee062403380c50d1204e40398b9b06c6178c4938ce920e653ec9cc815680e7033c466869d0b0e01ca09cc189000603fc05080670d02025409840c58312000c07f80a100ce03dc65180cf1cf22e2c4c180c502e623743f98cd080cf00f414e806719e65a0c684406781ee033c033811717665a0c5e4406782725a0c58e80671a6104e63448d4d022a0974ab541318b2e0392062c5970216044407280c509b6192c2d69102814303fc0c48c4f0d12317c050818901fe313c3448c5f000603dc08b8c6d09160a3412440ff82a204c407f8689000603dc242824920e6237c8b283fb110e21ec82d8161124e0c3c09c803d172e59744148b9f173218ec0c7845282a303fc344800301ee121412490730ff503fe09c8131031200f40a880ff193e2e0c64e8483142605c46538265075a0c9207fc139031204c401e80ff037a2e1a0a8c189027205445c1803d193e04c4339858f03262384473887b11ba597434b8ca7075a13420c9c189007a327c41481e682a30cb40a8418f8a9600120a8c139026219cc0c4803d031e418c0a8418f831204e4098803d0902063c07fc1bd01fd063e01e81ad170d04e6098800302721214230868901ee508c12441398262000c0c4803d022e04e464f8c9d0906284c0b88597194e1a0404a80e48273045c09c8117031207c42cb882921b632bc4a2968301ca32d209cc673031204e2098c00301ee00f40c78689090a092483988df0261063e0c48c470512063c4c285cf1891063e338818e82631ec422e84a880e715245e34003826219cc0398189000600f40c98ca3173633cc344858f00361a5c6748927125241cc43d965d1a120eb4a7d8156832704c4039800303261a243e78689007a2ecc46685870b122f1cb4185491791064e09880730312000ca5e8b8a826306240398c4f0d12317c00180a184122de2039c0730326000c1878189007a06f464f858f04ca1a1c00283ad27ba329c050813084cb0c3c2c784610ce620c406882598902086664e81e7a9f632820dec30f08c219cc06693bf20c645c4832887f087a120445882ff035a0e84aad41ad997604543e795b709a1064e00181ad007a2e5c0398193090a287c50985870b1205c45ce8549173d06b6039891f032701cc0018189170600f40a8cb8701ff19cc529971707fa120c5c494fb170901ce01e807301fe054462d858f02df1174338895c82a3) (ReplayFast.packedGroup 6 0x19c42c7810483ab19c460587a113ee5834602848303aa526460042598d0e0f6c1048c0a828b41a4095824d001e088c11f8403028a0e9c0079069025609340ac823e82a319c40a841458ce21c4c0a2423f8ce22d74389971707fa120c5b194fb16bd0566338840302a35bdc44b412b801e41a40018671025605440ac845d0446515400286870ce208242c780d104b2279a0accb5b0e322e0a0a8c6710006003c22e82230d121214031926d0e9a515429f89e7200d05160018b5d079e2e7a095c0a9028a0044001800f08ba033c9cc83731eaa05440958f490fda1fe47a88f410f42100c5fd41518ce21a24242806313ce3fa20a2c0050d0e003c1ed9069017e2e3c1048ca6817f000c5788485080901a61ed86710d0e11740348b8f096232d2034c3db0ce21a1c22e8485021e279c5e0400f80d20fdc03487cb001e080c1c880bf01bb1a1407482230532070c9d28fdb234e5af205fc069001e1a140a24069801e569400780e904c202a400782030d1a2734338815107221a5449490790d0a03a4111829903861d34b818fda805315e42b6400f801e1a14034801d049a127c111839101520fdc067866b2e160ae42d7831d02b21a143ad858f0d3200a4496874d10c20374aba93fb226a139c11f86ef089202fa0accb65079e2f22007c069001e1a0c05480050d0e093411d81590b1e0c6c338846904121a5c87f8c07125a1d34430853f0ae61764683415996ca19c42348897125241e473c880b0f3a2e6a007c0a900d2093434689cd000a04d43438391001e0f6c1048d08801f1a14111866b093e11ecab680f3001e056418385b526e244d4022879321e615b4aba84590b2615e41868284849b10840014069844601a4a2a80a902a209348348295244653ec3d9829b0412301c651807919f90a6e5c58b6500f22ef214ac151000a0a542c78671119a328c00d8ce8852b2e2c1678b64849b01a4886800282eb41a400140698d0a088c05481750f96033c9cc801106e6000cb85802f1eaa3d243f687f90fea47c49548f511e823d2c76d8f450f020f4c385917d00d105d634280a90446001409a8175015219c40a8868d139a1a5449390730cd609343c7922321ee53ec0ac815d0fc61f848e2838a82eb1a1411180a9000655b40ba878f049b19c41ed8cd3003634c209ac3db1791037606080ef01ba13c409a421793622dba0e1c407274902a69b180a8836f000c01e8c0316c217ec5f940a990ba06dc0e180a9005a085c33883af0c460f8c44b89271186093414a96a918b10a561d788232bae14ec3d986072d523172137ce170b2613e42ad4217815200b411281c303ca208c3c283af2bae14ec002826f0f661a1c31183e309b22ddc5be8487034e505414a88ca8153070c0f28189042e04543c280050c4602a414d824d2d52327a14dc6712dcd085eb5481c30926208c3c280050d0e188c33884d90536225c49388c3042e0b5c64e93af10360af465042d78ce2188c34382170bc642049d78ce68537188c34382cf17062e1414d8b8f052653bc5c642cf8ce220bc44b87c517290af63d98606853f121c47941c3ad52070a146cbeb0a9230f20e1c1c3075e070c001828d17be3004a5e964f16bd0a360e1964f038600b40018225051a2f745ae9683181608eca2a9129000a1a1c01d428d838600b4001803d11de19c43a98e7905c225e4146946f0b1e082408286610d0e1d6c9718beb13c21f545f1428d96b2087c971961b16c5070e411853b0f66124c27586dd275e21d43c28003007a0b3c0e1828d18062fcc61382bd183d0a3600188750eb60a345f78bfd08d21d4c149868707b643fc0608bfb0b0e2532146c003051a178c8728b5c851b11a424586890442124c17087531cf21a744bc8981116656549718843066e040414f877683871d6c001803d0ce2070c5f08c0317e627bc613846f051a1a2424582a11cf218741ea42cf80062fc46098c1b18020af64428e788387000c01e81c317de1ccc5fa8bdb05c20ddc2438e79043e45a20e1c003038630345ee8c05055f534c42895928387000c01e88ef04421d6c170828d0386165c73c829312f2260c06092e320c225345f1965d185d070e0ee91591dd902a61eb8b8680274f4c05481c300250ab600c95f6852b2444a929128851b0d4c07e848b1171076e82e831480df01bc0ed406184420182137cba716be09bc5b942858caa39ea13ad5f52ba509be31186a884cb179c34689cd186a08d42d285c484c304c4056425d8806120c301425184062f741288c0a842b080c5f8848307b61a1c2f3820317b62fec10a96fd05f60bc2128c203042a152c17d8c08848b120c338868721b623848a390790406094211ec0d117bd08d60c4802d17e508be08a96831a61089e24286730c42152c096826e83e319340f8413181d6165c3409653012a432c3aa81310282160c3b4831d06f611548cb420380060db410180028433120c3398697042b119c49494f71265081605585971695080e0758597126907c620f87cd05461d8c3b482d724d601020f3c679061107462448946839b120c19b41bba5da12aa0d6c61b0405063e33a889c812b1a0404a418b822a348a078c1e501e106261c88274807f0e4401f40df81be0a5206bc0d704c105ce243882c8043089c0104139844a1b3a072c6ed0661016e2a08da68007000c02d84310c9a))) (q (ReplayFast.packedGroup 6 0x35d473c8e8d032634246af861b2e16165c94784dd0ac1003e02680291202003c008803b00b200a4034813104c20a5c0608c7305263192034c059080611741e78c53192e1a24242816f2d1a162407b86b5192101663438af10c460974624403b8152003c01d8c4f009b5694014403b801e02a4014803b120231b201dc0290022003c0548671105e0f3c6468297191500a6008803b018e016412a800f0152004402c8973093e00ec2018391005200143bf87cb003a4f641b9847d069a15ec7a0828b086e1842014c01100b2127c00780a903ca25cc8fd82250076179c34380690d0204e411d8e17154e22b4ac187a90af200a4b02804d0646519407a406988ba19c41e7806880b300ec00880c7002202fc01d800f00b20c9a05fc03b002202fc063c673023902fe008803b0806003c05480590efe53f41b98f410ff23d2401d801108060794007843511c241e46d480590efe001422e839128aa06641448ea903d60fe202cc40315e2188c10b403b8076095401d8225001e02a400881e5072201641f18167000a1dfca2a8373233d016601d849f001e02a400881e512e603dc1128b790b1e0f3c645868128aa2a9c002823b2b06188c0af80288077004401d805907c60c9a02cc00f0152004401d8671189e2de4344858f0d2e249c8398e8d098100ee00780a9002207941c8803b07c6059c002877f06e636a44518ea8807702a40078c4f16f2178c63640118022095401d401180765694008803b015202fc02c80c7000a1dfc00e83730b1e110a063c687032d016605f96830022016401d8b5f047e2da4241877f03ea284c6f186872dfa05843cb8690817f004402c800f16b22f7c2c784830ce25c5c864877f17b9004601d80bf04aa004205fc00f00b202a405f4011801e01640548be508ce19cc01d849f04822d944b9858f01ee24ec0ed8c07018200443bf868704ca43fc340874d154e15c42bc958280b300ec02c80c70ce2000ca9881810406000c3bf8687032e0f6c22e8bab090603448a38de3011a284c2c385890c361e5c1d1874d179e5bfc17780c10ade10cc39e84dd0211031e10180030efe0f6c338953108ba1a1c007818100d32df42588c7080b300ec054820300061dfc34395310ce211a41ed8069043e060409a822f163a163c34b90ff124e24a43a8874f118621ec83c92b32ba60c54455880902da058c1ce80c30f3601640638d5e80b3127cac181c112e62514b3e8059041d031e243817311e61edc0d986c880d302a410180030efe0f6c0078181191500ee03482030076003c063812b17b62ff4b41829717f504ae00782030ce2240422e868902565a0c0968697090a1a242cb820316121624a7880f7028a0a5c146414598821ad461d412b890a1a2411e8beb16121624a7885cd17cd031e034803b07b6031c0078901042a04b4a4784850d0e080c33897171612094482c81310bda1b6c0a240c78b2e2404101845d001e09145ef40698152003c01d8069000a1dfc9cc800306e636a4a2a80c717b65a0c5fd40c78d12031a034c03b001e1a1c03494fb025605645ed819716b50566343845d021e2f8c1878b62825701a4a7d83db0d0e19c401d845d001e04ac0ac81bd032f19c40cb41bd989a12044f3415980060bac91190f70fae53ec3b68b8f1712008c04a8123045904ae03492230f861f24a7d86870ce200ec22e848513ce1a1c22e810f00060f6c0078b77178226ac2ad8227177d01a6343803b001e01a40638bdb16b62fc42c78218818f04ac10580c682572d644c683cd16bd01a6343867108ba003c034812b02b2065e0fa8a3a82b312c4624412b87b61a1c5c78b8516de08642c385890a922e32034c6870ce2117424289e70d0e1174087800307b604ac096948f0a961a1c22e810f090a2c2482c85ed005e1f243e687c300d2156c5df412b801e2df45bb816f03e216245bd403b801e02a401d812b040602fe5f29683017d04ae3bf8003180e2d942fd8bf6807702a41ed803b040602fe61a8203015224041308131182a03041498c06807702a400783db0076127487b92230eda53ec3d987d70fc21f7c05f8bf719a6000c011809501f7048c88740bf81f60f6c23486710d0e02fc2c7869721fe249c3a690730a7e57a4a6986211ab903ee5bc82af177902fe09a80fb1abd00ee054800f07b611a43388687017e1a040958bf7189e2e2c53780030c9a087c2c7869721fe249c494874d0ea21d3c43d907911420bbc18a88090b4600ec2d580c30f36236427187590e0e009a095c12b16ca178c60a412b8c9a04ac06094ed02a231b4697854b0c42249c49490732566534c7ae841f1a490546338801b16f226cc1508621178d04ae3388687025631b45d481bd28e504ae338801b16f226cc15085bb0c421d3429f8bc6817f34c409a801b19a5003e09580e904c202fc007815902a102fe09595a5025603a413080bf02a304ac34280e90406003c111839112020a640e193a50e9a55b48d3819701ba0a8c4c287cb11d20c5a05fc12b01d209841ed812b0d0a080c0078bfb25b602fa0a2c45d17f6043c617412ba0d2003c11181450256100c1e781d502a20e9a0eac671086a239c46e8903112e001412d80cf1a1d04ae11181d5074e1a1c095824d20d2003c0a2867108ba163c10480d104aa30020eac12b049a41a4007814504b2001400e875b03aa) (q (ReplayFast.packedGroup 6 0xb2440040b384421c3a04bc0eb28f1004e001808d20d2125400f80050c8a2eec5d18013172608842428003003e001404b8863295655bc5eb409780060ff41c98bc504222eba046c01f000a191436a8b4f000641a40468d51003e0014322801319ae000c1108096811b023400f863f00090236001801f000a1914834808d00264e641f283f70165025e9cc8d35091603f404b40b38952238483c80dd01e202cc66240dd80060372078c4a911c241e4078878b031503c60018221269234fc38785d281bb33ec9a48d1681a3000c67d88631a2d02fe49b81ad017e1dbc28f903a817f14ac81b408d8006519a042c003011a2eea00fd27d1b3e007a034c6752e2d00fe24087a12955007e001801f00d2095405f8d49007e26646a8403f800612041908cc4803f01a400f803e8083000cafc403f817e00fc068800300d20cb411181b90d0a547483480dd1516333c655837707fa20a43a988630082237c472883d19c21e5c3cf879b1186210c17181850c9a17848e994c109c616ac66e82670b1a02143bc877d0f661c2447583df0d8206cc4ba40dd80061274234868b021e488c335876d1a0a0e54b1f875311c203dc0fd85c90b0a0b7c03f835c81a302fc01f8003178a12041fe837700d206e43428b93036212748348ba30ea652aca4d8863107a1e5c46f8bd705be41cc46181850c9a092c1ee8e5b0bbe03dc14884e30b56099c1ae40c7849657bc1ee404188d2129478b865d075500fe00190691a1a2f34234806900821d4c05f8d6306ee06e466b80c712f24d248ab8d770f2e061432694c123a6396c6b985ab2372138c2c68267010a1f8c0a082f30aba00fa063c489044212742f3907311a6092c16f80f70eda0d0c1ac40bfa9f601a66cf800300d202fc0c58baf013f000c04f40bf9332067c034927d00062eec6628d5116525572046d34917ad01a60cf808d00d202fc1b08003030a128423483e5197244349cd8cab06e6030417087532c7223041d18d95072502fe04680691b3e02ce00184a108d20e441f28ce119721e8433a8f1720d232ac1b983930ea6376c3688dd8811b02343268b4f000602cc0468069090a1a2c2348baf021e12a469688e520d212643e681f1108633c440f8d3b0ea61d6c3f440b3811a01a41b0868b08d24e5c0018221221a4e6c5d180c10e1e1d4c460408d9b3e000c0348485011a34fc054c7a10cea5832046c069011a1a2c2349396811b000c034836117ae02345d7409b844211a41bb9615049502361b087a100061214110906917461c3ca5540699b3e000c034899919ad01a60018069133234d2034c003044201a407e848b013652a48868d0d05c21d4c1bc8887116a092c046409b891601a407e822120d2266404bc00308d235dc686934905c21d4c1bc826c811b0b9c6b14069800626645e640638d164e5a02cc41f038a0aa404d93aa809b000c4394041800657e45e6403f8bae3c6201ec649008100eeab087970bb5006e0e09118801f41e443d846f28e6424ca1786cd01861b9c3ac400b88ba050a001c00f0016006c001402d88ee09ec15388572bcd006e01e8011893a540487b92230eda10ac3eb956301f5003e0018901001e006c0088003007609540db802d03d21a240ce403b80360044001877f0d0e00ec007953129f6312c5c38893197500ee3bf8687001e19c40088003090a118c58489e729a653ec5d8401b8006240411180110006003c834868500360954016c1b700762e1a00dc00f0022000c1208485036e4e64911866b000a1ecc2d186230dc1004600780a9002232f412a80028023000c480800f015219c434480031766163c2fd869719e6249c3bf907329a653ec6a14003801e00b408a80110906000c1018189003608d4338971721b6327c47088e710f641e446e889719860a5c0148cc12522102200dc011001e045400182030312006c0f48689090602a401f91cf0952237c839824901ee0134338971718b5013634280e90b2e4214a738298807f07a4007803f00c604c43148c7a807f080c014c6852ada088c07585970386451443e401b8d12080c094848313de19c4b8b808d060a1d3414c8be080070044007802d000603c400d8b8700521dfc01dc25b193d006e054800f000603c408a801109061a2401d91cf272e054c5cb4003801e00b4008801b022a08d4001877f074a1a1c241867108c63e3404691470b0e16243a6861d171a53ac5c7401b801e0454008820b001e0454008801b007641a4338877f0d12120c23190db1612018c46f88e129a6091c30e887b0342025c1da8b7680770044007811504160bdc3448483134e0c140468a0f081a2dd2014c115090600b47018b8680371a2401e80031806052c5b04011801e045401680a90022080c0c48cbd18421a24338882f1a9e1f2c14b8d4d016631dc49f956d01b900460078115005a02a400880f1197a178c5d94011801e00b405480290d0e06dc338801b171632f42c78697125221ec83c801106d6313a00dc00f022a006c007802d036e00a408a80a9136641a45bc81510542164c2a4861d179100a600780a9007e1dfc0018c208023003c0ba8234801f00a400780c7002100a601495a5007600440078767110626141f18029015239e409882971a1500ee00780110ece220c4c2942f0e9a0f3c43c907302ce0f8c2338673005207941c880a9053a) (ReplayFast.packedGroup 6 0x135c0dd81ac8733127c1128683072751545534237873256947e38005003e052c847824d23f6068424f947705ee0cb41b9893107361d6c87987b3046e0e4c3c881ac8727121c235821f06ee0e7c462839307c10e7e1bb8487043e47321cdd08f049a121c17095a504ca3f1c002801f029603344b980f706764d9c45a439984aa04721c5c753071604b409c8403072f120c170893d0c250e3e2cf87ae871b103ca45438b8cf2118c4058b57130a059c47490db03150e1623b960d24da1e5c1e3437ba03e0dec815877520510dee80f837b0ee6409a1bdc771203d0de61b785111c990dbe1b1836b0a4e143c721436b8a5614a420c4365904213aa1b1c515208614b428b904486b3144c13643539eb63d7c28e8f56869b175435d434587364072166c2cd10722ba42ce4343890a0ca219bc1f91dc90cc60c9832903d50cbe0ee961f0b62140a194c4632b190c9634583cc85db384c7c5851f1ee10b3641c82cd0a3e141c72142cd9c72144c819423388ee213a0cac2cd2cd600920c7c255020105e63a9846d09021004991416b8d16557484e8887010621ec785821c82a3209c576413d80f2311c0a8813d295a2344412849f02d60fec25d847118b62b4c62e83ff02f22f720b5c151027a01e4623816b17ba08cca56416b82a204f403c8c47146a151c9738ad318ca316c6318c5d08d21e841bb818f02d6242a09ecc5f064a2dc409e8bdd00f2311c0a88a3515a6319462e81a70802415c471808709e60bb4630413b8276065203cc07917ba04f66cf815080f304f462f878518ca0c9403c8b70827b05444108151027a5ca4632432783461c6a192c6b702a104f60a88821275e3174b72840120e6237cb66407982a220849d78c5d0d1645044448841036214ec24987b3216601e46318c5b0c8e109425e87ad062e52d409e8c60864752f40c9432184aa080a0bec17d03710c7e16f84410fe1036e06d87270d650c5e1b283710dc60a2418ac82300810c4e2ca867d0cc651e2187c01920de0e7a186c48b01fa22e4aae430b8ea641ec856430990460132183c25d09ae062a0f0c7ed03c10c164ab88e285ff07c404f9683040505ee0bd8ff885f70a0c1f340f581ea0422179c46326450bc610a94d3049900061e8878123261efc000921c85db1894b7942eb8cf623c2007c00f11b10b9e34581a50bc9000e00183e485af000ca9041038006040a106c00304190b3e001838e857b000c31842af80065522154c00327cd0a9e001951c8543000ca89429d800635b214dc00317fd0a560018ab28527000c607428d8006273a145c00317890a260018bae850b000c678427f800632e2139c003183909b6001859084cb000c5e6425d800634b212dc003190d09660018d4884a3000c6b3424d8006358a125c0031af909260018bd6848b000c670423f8006310a11ec0031ad508d60018d76845f000c69f422d80063462113c0031afd08660018ce2842f000c64d4215800635e2108c0031515083e0018cdc8417000c62b42098006333a101c003198907d60018cd683e3000c5c941eb800630e20f4c0031655076e0018d7283ab000c57b41c5800633ea0e1c003177506f60018c288373000c6ac41b78006356a0d6c0031aa1067e0018a18833b000c6224197800630c20c9c00317d906260018c3e82eb000c5d1416f800634120afc003195505660018d0c82a7000c68b41518006319a0a5c003191d05160018c948283000c5284139800631fa09ac003193104ce0018b808263000c5b6412d800631d2095c0031a8104760018d34822b000c5e9410980063552080c0031a7503ee0018d1281b309fc06c40f18cfe427c04640a386da028a06cc82101b2127440d40d98a864e2a069c003179a2f141fe8bba80db01b4955405b9c123d7c6d6852b1ede14942968f5b1eae3d7402d80d312b215d42fe946080b738247af852d1eba14947ab852b1eb636b416c870300aa016a069ce091ebe14ac7b785771eb501ce00180592b4a335c6a88c8f1af2083469a848b040a343417080731ac6026c07b808f8156165c0a6407380063434170848b08ce087c3e68499083e0a8c3ad8753215a0de44bc88b50875016600195a51b3e0834094805900e62bdc63f8d5b198a3524345891f08720c14a698cfb07f6062c44380ab054e09fc83c90cd214a424c18f931504fa1e5c17980d9004e05041c6802480e7000c02c8d9f2b4a55c4094807301a64d0404740d38006118c64d8c57095a321a063c1b120e6230c063408f8006547404783fd199e247c682408f8006275c05b8caa80e7000cad28d9f00b2547409480f100e6321c1fe808e80e7000c17b951d2ae208340948073016e59ec9f340b78cf2118c8b296ff0e22393c46f88e10f361e7c3a788b304be21ec74f816302da0e7446980b701a6215437488a70d7e04043af813280e7000cab880032d0619e4a8e84631972333c67090db07fa0ddc13989f70c9a237c47096ff04d6230c97180b704ea05840b6807311e5016600195a51b3e04a402c8af718fe356c662868b123e0c1467d9341031501664a295a51b3e04a49d794fb05460164078408f8006218c0988c9880b3599c02c808e81e3000c1f2957101e2315c63a8c670ea602cc170949b11ae52aa078c00307ca19e4b8b8cab1a3233c455980f081eb000c64a96831af903c6345830481bb)))) (q (q (ReplayFast.packedGroup 6 0x5a409c402b8e9200aa034cad301c2100424093510c3618f43238005034e118c82b84cd11c6021c0fe81612ada025c66c80691949025e41084371ed101e603c8c89028a0544628810f00f232240a2815118a252b40658c9311a2025c5f384d905d632420a8c1451b3e01e464481450482032c649815101c220942e5415195a60512087c15118f101e603c80cba726051203ccc93012e2f9c03c8b7b08c605140878c51044a127c569882111da0384a3e87210902069cae384010f661f0c46f88e102b6230c457907918f20f84220837506fe032c6308847086e5232065c7530e26550c8b195470cea032c07240979b3e051203cc145006e569462881450b42061446f88e120e641e4a698c9300f231e49a491d5192101e6ad28c51030a237c83994d31926238483c8481028a025c03c87532e2e2d4c8b1867503461e5c648863517cd025e0a285a10cfa0db40758da9052e15b404b8c9128d64aac33a8384830b56943478c50826741cc2508c610cfe04cc5ce80f118125b942ca93b3000904ce23185a11f3603e467a93491a1e06148ea8c0914063442089c485016b118c33b403795a60382006c6790d16121411084632b3a12a4194926d2c1a237c470874f20e6097c43d824728e606bc0d580b5006e003412b86bd0e46018c1748559115223543c3839d0701043e345846316f6018c83b849b18dd038612880e1022635740998cc9021e30b40c38d6510b65b945788b53110e351467f931106da09ec8528c82830f094431e898701c2166c1284133ab4a03860708d5d02271b8c12840e1826633242428463095204cc664848504a2208425088df022641cc64180e1185a5234a43863d1ac904ce128831904a2320c21f8d932b82349a089ce6304a1043e6ce825081c309440788bbe81a7534c10740b7813e0042054c20d062e0db4976811d050a04b4ad2891f04fd029e00180a7015208ba053c0a704e611a41c8864d0d0202dc096867901a6238443d9079114201ac2d587cd09c609e2069c003095102de25094950025029e13f8003235e2bc4096812b024e0fdc11740218cf204b433a9495045d00460088021016e1b4c05b80a7004200440998265051603840c380d281c3120423084a511c241e40c08187010902de053828b002208940998131016e09942408401093e39b41248681072502de0108011092202dcaa681c2816f0e4418440a78022423c05b826500420044099813112e6029c09281c30512120c8d740b7a6ea00860108175002202dc144961b026619e451e8264816f0954008402180420c24010828b02ea04cc13280d30902275a010c28b004200b623f8481090e099418b906c804304cc0ba8011004204c4352863304c900860998175002208940f2849f0cf25c5c132882308e2109489884bd22920c5c19693fd063a1d8c39d87ab2b562014089802101c100460f8813300220a2401685470512122c33c8265123e05d419489532c1900b60f8813303860c24245821f04ca247cb3d80b6802304cc237802d03e24e643b6936300120a8c132868b0516004408781c28023247c0088174805b04cc33c8379026207c401687850a8e0024b8c81c2805b0de409881f104ca11bc33c9717235e05d40e18477051a0a24016824905ce002434594870ca2221c2a2828a85cf0d04a9a85a90c720cfc133402da35e070c1738005068200b2146d1af03860a341e6868b065200140b083a686f307c42458489090a0a2414584b904c90dbe231846d02b101d68fd807512e50dae1b581ad08c204e21b5c45d08ce052a1b4c1f5035a052cb30823484fb1cdc13e82d886c711e4111838324b61f5496192490e4a1d2430782fb07810ae604f839a84a70994342809f0d020e6a11cc36306de0dac1bc8e40846f1d4c0e24201882a123c1b484b7089229720e9c67d0cd5063609493770119000638b800082270a0483f40ef8802100c12c401d835a08d426b824c800f08dc112849f003a044c0038685057247c433582532cfa16bc07782008227063436c82370f961d040e992f702261844332845b047106360c682368227127c089804500a60f3c1cc84f70aa64ec439c831d12710e661cc8fc704d20eac11b83af031204240ed83d1824e092a1ccc3cf0226014c0228399017e0f4422b4399879e0e64305908287330e6402093b110210f462bb9082879f08dc342822523e23a3a1e3c1890212100c0ed41139f8e09a41d58fd502250eae1fb8236874b5a0c0c984d704b50c1e1398307045d08de3c282691f8e09549ec8237027206f40c58259035a120c2008e6d2e2206e211bcfc727b208dc0c981eb032e00c4b88823e846f4f6412a83a5046e0a848d743a5844a052c0939455026905a60b481b8873356947e3813104d2070c11293d90516515426b824884d31e14134886f1f8e08941cc809f2b4a0e86098828b02ea05e433a83a084d309a4ad2886f2a623f1c112809f02620a2c1448133090e1e141cc840107490e9e0b4895504910e9673683a1a8aa09221cfc18b025a5974117439b835a052cb41823482871184786814287334f6411bc24d2b4a0894a2a823504ca3f1c0f5809f09ae06b20e5c73d09b61a820ddd5a504ca127c4b991fb28ee06ec0e582f7054652f40a585790d0a116c86590d70ae106ee24f9477046e07acad28265049a52f40a58399046a) (q (ReplayFast.packedGroup 6 0x1134222831d0de61ff205cd52f21b5024e0208008809b208c0264089813e002203fca4f0bd617a477f406d9df6293c2f68ffa80bb022400a405580ba03b402a943300da14c4381872b15120ac403f814d001101fe02a943300da19f429985310d4d017602e870300aa50cc076835100fe0d2c3a5872b004e048c08b85b303a6002202ec05d00ff15a402a9433056201b41c7805528660ac403680ed012614c429986a7001101763818055056e50cc158806d056603b402e85310a6614143958a8900fd024e33e8567021d01fe2bd837b200203ec073807e80bb43d408380ed00aa50cc03685310a66141415987030e562a2415882b70202042402e857b0b4e159480080fb0a5e01fe13692a70125017602a943321ea04041f4872901da01b4298853305660ac403f82b7004a02f402e80b923720ee440040b981720c442b8867d021f0e3c004410980aa1c0c0aa8017017a01741db92cb051d041e02a943309b601b2076c055286601b429887030e562a2415880ed2a2104061a783eb21e903ee7148e2d0ee638ba076c12900aa50cc395807f0e0603b405c80250ace03eca8d866b0b6615ec1d840fb81da159c03f80b901e60bf48dc40ed80aa50cc15887030e562a2403685312ae501a60348f4a81cf13bc0fc81ed1df902fe05f85570029038604f800908260ed42f395a51b3201ec81180e11d523d040f981f71c0e3d2415a96d281c30ac415d81e10789036e0cc80971d5101361be804c81770c5404f81ad0176120c2428321031502ee04f81ad04560dac25488df11c22394839887b10c24a440dc80bb04065b940db84cb28aa00546d4869b094603f4066818b06be071205dc09f035a08ac1b584a911c221ec94881b90d0241e4112823b00d619aa05ac483024a062a042c19707fa06f2016c55504720052009c551059a0052008d06902b100260168011002611e41118413010a496c1da8d9906c601ec004902305f202f405d844e8057120c936400980260044016940104920214098841301b60d8c00486750f9a088c23c925b04ca0e0c99896290f2e1e9c01595b921e625e405a81f081b7151c00940b5834a1a2c839890d238642ccacb8288805b004c016854704c900b606d8009005a245444780b50262004c00896e503e201d413140db8026036c098927d0021036e3c2826503ca00441119069074100b614580130022007c09880e10f6614ec132802d08c6100412484cd207a07c406090f301b653440ba8a850eda0a22016c011003e04c430f8675051609940bc81750516004400f813104ca100423181a7002600b418284a681c30a2c008801f0262069c07082490cea42cc34581f1075e0994231840102f205d4a98828912f6187c18240e180224bb400940db802600443a994d102e90216008927d0027004c8348010802705d418482650386004400981310806117406d81f115e24fdc00288e120f202143e08b5281b709540ba830904ca070c00880130262100c2e98288816b004400f800880f3057c87e80b5030601e4073821903e2063407680da816b057c10280b680f3039c00f40378cf211bc43d90790bb9005600a80370cbe076a034cf470ee63d3a01bc037104e1aac01bc823062a0454ad2820f016a03842448069031200dc03c867909260d6c1139719096a042205ac03700f20c5408a86792b4a083c03481890402040424588232286089cb8c8107021101a6371806910464c0c033c547041900de033803721ca01a618a811480cf1b8c01bc01503b600dc2d08685098500de00a8bc703b61a1411185950632334401b948d21ee4da4335887d1a5e207440d8d070eb617fc1868004806f005441081da802b01a42318015090612a403388e0802b01a403c80372b4a04cc00a8113196501a600a89fb006f005401b8483016a005418c8361045600dc0348b6717f21ac43a687530b2a48fc07d40378266005401b8d9f182d00de00a810f0266118c01b88e120f221ec85694731d3e133c849942f19d603040b087b51a3d04ce21f8014821f01a403c40fb802a1a3c46f88e120f204ca033c06700f100de00a95c7006d03d620784c681a716541898571061e527205ac0b500f1019e6c980158942005408a809f00ce02340c480d301c203d4107906903462d4c07d40f5831e005408a82cf0942027c033808d0312049c12583c70ba60c6c07d40d380ce034c34184a1002a045404f808d078e10d447288430f9a03d4b3b810e81eb128400a81150f9a0b3c04f8067011a0f1c07980f4821f1f3413c82a309c6432c3ad84ed0ae503d607d85d324460402069c4a1002a045404f8067011a06241e882ce80cf019c2418485020209541074067802a0b3c03c867908ba045404f91af01ea12a40c4864d075a1a0446f88e111420014839887b20f216ac03584e3030222b406980e0802b56941078485002a081407d863300ce01e200ac189028a56941078485002a089ca43907311be2164087401582a2092c2d481450faa4b0c31c86110af600520a8c1452b4a083c24281890cea049c08483b508260d8c0e781d72e2e01e40c880fa828b56940c4814500f203842408401082e237c8398e6d0496034c14b8226828b0624070840108c6569410796570ca2238432b907907764f92087d0db0201032e3ff832b1005025e04b8193037a05c411f409785ae) (ReplayFast.packedGroup 6 0x120405440ef848a000427980cf19bd02b635b824481532b4c665406786da03fc054875300cd02a607f836d0152019e0338158815303fc07d95a50152122c1b881f4815303ec054867506da02b4078880b130222c49ac80c1145209ac4c1906112f222cc07f837105c202a410680ef0b2e109c055814901ee0444085833b066a05dc3ad829126a6084c2be853d05b103fe07d80ad2b4a02a433a836d0252120cb8b829502be04f41e6868b01d903ee07d95a506ce09fa07dc36d015219d407d84852e2e0d9c14240fb862e240408e40ef8296429c0f540ad81f20832054c20d06da0dc4ad280a9046a03e407740a986ce02a41b68371041a4bb407d82e101fe052c41580c1015903fead2836700060db41b8820d25da02a407d875308da1a042549717150a18cc46f86570182082c83994f1270e4e942cb80f7234e160a07dd5a502520a540ac815f027a0f343458297045903c6237846d027903be0a98135123e0912076c00104590056291801481cf163400a40e38a3e005206dc51d002903462948014819f189400a40cb8a320052062c517002902de28880148167143400a40a78a160052051c507002901862448060813b119c13a409b892e065204ac489013502360978358810b038c051407d825203c2038c129011901a6110880c80cb120441e402f8cf2228200ec51b002900069c980010f96007431c91e90b5201f4003802f0d0201942ed87a90f4a025413c81d880cb0fdc00e402f875a0076003801c8043082c17f8244803b0074010800900021e143e59399000600bc1b584a911be2384472907310f641e4430839f00ca01a407e820326920912034c00300d206840e482430412080c9b7824480d3191440c80150b1a04dc041959080cb0dac25488e510c2237c8398097066200ec07e82430d36068440c8014807701a4101402f803a4e640018021001200043c2808d005e0c1c014843511c241e483480d10ba605f2017c7cb005e179c1e587bd12de23ec961802100124e643c280cf20d200541b9858d1e8e15e42ba8e8b1e8a019438a84f4803b008400480010f0a00ec04681eb00e2007411a92c30cea1d6c8348159020a1634067801480e30fdc01dc7850042002401d83ad057100ee3c2800107361e1400081ad029607ac0b380210f9618e48f485a904a600ea034c29b235e082a01fc029037a0a4c11f803f032d00a6077808480434e6401082050051017e33a8679026900a60108001041a03ac130802901b500863c28021023a0564ad281f5000206b410687cb0ea602cc02f81e50c8a10cc05580ff1fda3fac7128071002a148c96191a71fc9017e01087852b4a07d408e8159000206b405981eb00be0a5c00e405f80020834a6e4021ab4a0004010809d00be07140af829308060c9c034816e80bf027401080012b4a000c17080a707961d4c41e81bd01de017a053c001004202740538259032e100c02f40a7ab4a000c00084630042027496180690eb612a446f88e1116641e44a891bb123205f204ec0ab086619140f28001041a1f2c05381c5013a01c41fe816e814f02ac32280212b4a029c05b80c5041102de3228001016e02f605985d2816f02ac0628258814f008417080ab086619140f2800108c6569410687cb079601c41fe80a70406525448f8138814f10cc32280a721ea18049d886170cca19a40e380cb222a08a436140a7815610cc10682d302fa1d4c13592f480e33fac7f78e25057a3f9c87a82d3035246e400a85231fc9008614295a504fe000402d825d00421e8c13940218002569402d82a9050a118c00180210ea64c8a034d5a50002016c02f81bd0ba60a4a02fd5a500061e141b784a511c241e4000805f038a05f41fb838a80bf00042e991af01a20fdc09e405b814e062a000c429272602243e58071102e207c2228001089a0f0c3f587ad077e212496195a500d2016c00a92ab0a420b1402f407180020bd2034c0010c8a4d4a02fc597017d00069c98001011203fc9c980010c820224ad287cb2ace0d043208561063a016e3e58581065e2062000d3990001014e955801280034e4c00085970111000602f80bd06821f2c05b805b10261da43b1831d0c1e2004029828300d201c437d800121ea49cc2bf40018bce00bc07380ed00021dd407d40019e3e3cdc0008fa881cf3d6c20d8f6080e30a0c00a85e700e200bc1a980e701da147407dcf351e3a00047d140ed9e323e3c0008f3081cf3c5479680011ee501c615d90f5002501a63e58d99253e0d8c15d8605069a004a029c7cb016e016c3b487630c1e20041a0831d017a204c1c3805f05f601a4382805305aa532cb058071253e490c907406990261bc4a65929f06c60a048a5405b8f9602dc1c3805f272602f43c2881f2586113407387ed2df64aac00a85e7257e160c0348373027e0ac4176802f00b603b4b768f8e81db14ac28e87731c75039e1348801077a42342c180bf113257c409f840b2c1502de9c9826900be02f400a87cb0fd61fd405b881f2586113422284512df608a41998583113221b495581b529fe179c16482c7124616343358009127e5bd205bc34101cd017e9c98341030602dc076805f01ce4eec0bb810b0b05017e9c98183016e4a3432283410f9620043d5908d063a160c02f80be81db4e4c0c18597016d039e39d831c817b0d043e5946d06b6))) (q (ReplayFast.packedGroup 6 0x341d9822c807353ec005c00b0026001c1fd80010072022403395a500aa000c31980f5045a03847aa4055823a07d410a848b290e221c83c83b3215a056201cc00b00261f3400380392b4a00244b980bb01ee059c20182b92566558442f8797106a017407381368073002c0098001000e00e40038003080600ec0ea804d03160c940db40398cf207d400080388017002c1b5800700aa56944b991fb27b20684002805f03d606b447f8167046a560c9ed833d0af6040c04181ca80bf5694004843511c221ec74f801902ce02ea02ac00b000e000402a81f5000600ea02ac679079600e4529800d068606740b381b6807307ac08e81ad217a0852005c00701120004ad2800b03d6047410a81f52386221c83c90ad106e0562005c46f0006294c25388e1106e057c14984cd0459001e00395a5001604f4003820503260154105806b0296096c2008463099a00e202ac0550b2e001a02ac00700ce002c09e820500c6026406b8085004a082c0c98001000e002c09e806b0296085c02a96e50272221c1c6817f120e04d402f823280c75944003c03900ca082c0048007025a01ac0a5809f06d6018a003c00729f6096a032c06500d6001c12d897301ee002404f81390296100c0c9945d0f9a0a8c00d812d0eb63f82032c06b000e096c4b980f70012027c09c814b024a04b42418863026a019442280832b0610743ad857b0172072c0658579203101961128009001604f413780e6800f01ac0a58009013e04e4003820b075200e60008216800f002404f8139000e01ac0a583fd090200e2003c007044a0f2c004809f23f601d40ef815d225200c201cc863030204d2005c00b02720224ad2820b001604e401c825b00d6052c1da81a116a50166067805d03fd002e1c8806b02960164004800b034201945a9820a80cb01ac0a5803904b607044b98193024a0e2a02cd5a50416000402ac39100d6052c10b805915e2064a005c03904b6015424b806b0296093ca4c80f7025a002c24188df116646ec3ad958280ab00e412d806b0296117c1058001042e018ca7d812c805b00b402a80be807301ac0a5803907fa04e4044806b029600e41fe81390802064c24081bf00be5c5a01cc75300d6052c240845f0282526c17988df11c2197433a88b3115e41e4403803900ca04b42e982e11452234c0e686ed06fe1d743af86c480cb1db4035814b0902526c46f90732a6a085ca698255041500e6035814b08be1d4c240949b11c241e440388e51086050414894c5012204b401c82df05c601943cf879b0d9625044a5876d0ec201ac0a587790eee12741aa80ff001257740734065828201ac0a58091025a1db409c814100d6052c048812d0522027c004806706ad00e6035814b0ea61204a4d845f11c241e440388af11be0bcc33a865d2a860194469830100720dfc07240918ea61204a4d88e51086531422f88e120f2201c45782f30cba196c46f88c10ba60b84514803911a61bb41bf827711221afc3ae874280d70c5442e8008805300a406881ea809b02ec09c40318062064c11f9683037900c60188097009a01ac09c80bb2942002443c95a520e6033400081b680d7025c01883a5009b04d411e81b900be2d5c1bb83ff013a1d343a9826b02a65c9418a800880630e6c0148031009a04d411e81b9090246ba026c12704b21f9c09c40318326065c11f80310379010e7fb8ffd016638c2020cf791eda029c7c5403fab4a002200cc65f0027004c14d803f052601041398043001211b400c404380ce0134139829b03d6010c05e81bc808709cc14d8001033a1a2c094819f079a03e40c9404185260a6c020804303d6247c0c980f905261d4c033849d000206740de806b10b2065a035c48506ee0ff4032882905be031c46f40438082019c0264041a6c600040ce829b03d602240de83a929f6065a01fc001033a004c14d82f7007e00240448041037a208c0f583a920d200340c9403fa68209cc14d8001033a1a2c0cf803f0252019c07596a903d6118c1e681932b3a165c07b80af10f900fe139829b001202240de8469003300040ce868b00824e5c41181ea80270894009953101b2569413980090082208c0f590db013e23840de887b20f24d2411f831b047644a40358192802700640098292803300fc009c49f1042431c47684f30cfa000418c83650b2a034c865873b0df60064156906f002500fead28009011206f40208753104607ac01f876d04e6436c1cb8483121d00fead280090082208c0f58753064602240de849f254a0a8c8798197007e00a43d987d700ca174c0ad888d05be09cc0d0829106ba046408f8091008503664b9867d098615e447640d1805209341ff81ac819b080ca698258803f007c002405392b2014a00ec2592d0608f200ac01501a2007471340159c5200547f940b1869202c480d85f3204902c62f58344815b38247ae81ef1db902a6a918152814b01f466996a9194e02b45c78245098a314c066821f2af6332c078842f104e12fc2a383171982121c1bb875326e501f603e8bfb015a2e3c122846309e6017403e8bfb048a2b4c00080ef1996337c2009657034e0c0a03ec4a1015a2e3c122807d18a619e423080fb0152036411880a5016203042fb40fb848a108c65a40d9894202b45c7824500fa314ca5e8ca706be10cc06c40a9848a118443d88e10952) (q (ReplayFast.packedGroup 6 0x1fac3ef8dcd01421cec0aa807b03c6445424790d5088e11243e980250096099c59c4025802a0014004871f00461fd4050807b222a0154160810c80470014004842d003b007487b8015003a0a94000800f000a00243fa80a102ae373200ec001002a0adc15f82c103ca1c7c39780050012015487a911500ae01ec03b8f11003a001c039839100461fd410d4023800a002402a8e311ffa3a84019808b10962134891890504e20234185401d800a002402a80e9028d005600e801505a21f7c01187f5000a0024055800f000243140ee800500120154356805d0539008e00280090156003c1fa849900020fc41c4806e8043003c856897920e6008417881f48043003c1538632802b00543fb801c80231fd40084015800a002402a82d3002a1fd400e40158e7a001400480550b2e05340888005001201546d480210e3a0052010c005001201547a28f49018a381a00fc74d01510076002800900aa3d5200bc00500b5004e016864d0ca6014a007c005007d0036b70805500920102002c315025200340078391000a004c0f5807103020ae2007c09f000a01ac0d64005802604a42508001001a0064015801f000e118404f800504b2120433c84a92c1a49b446f88e10ea21d3c459887b1d3e51cc06480c3030206e40f3879902ca09549fe839f0e8a21c43ad834712724a947ef40058942000409480130032007c003809f001a00ac00281810039001600081290026006400f800708c20ff4b2b88e110f641e446f88c309020ddc10f8005212650bca5e8e9f28e6097c454874f02da058c061800f05d220cc35e848d03661edc475400f90f651cc0618e9f02c605b483c90930f3e1e6c33c88c306ee087c0b9829f0be21edc2f7800e8027004c1208020802704a40008315002607d4015849f03ca094c5534013802604a418a82550019004e09480930002001404f8315004610d44718087004e016401288e1117a005c0f2800d00564ff4014802f2ada004c1b9873d060e011c9f8402f83ca001c01894e1040d004e049800d00564ff4ab683730e7a011c9f885d3002500a6150809f007a00e42e9956d02dd009e09481a1062a47ec0064025813e080c04f80010056127c02681e50d0a2a9a011c1e501a2100c015820280430c54094800c802f04a418a800d23f6000401581e51b2e541400b89728027071426b81528023020c05681ed066d00360068009013e01c400980930002001400884d30406118c093840300fa10d447088e320f2021c834815f0ea6174c403827f29f6077415782091db63b7447a815b00b21fdc3fc871709b60b2c773805f1dbe37f401a86fc8023002404f80710026024c000800500ce07d401094fb023a0a8c3ad830d002100860fa81a5035a00a40ee824d2b263b6c76e87b70fee1fe43f78ee700be0b0c1658ee9019e3b5c6fe80330dfa136c76f400d8012027c1b5801b000e0004002802101ee00dc15384a911be2384839887b20f20334b2e800d00fa084401d8681297a51cc74f9093285e19340af80c302c21e5c3cd879f0e9a1d3c01780df004617842d685ab004a138c02b82ef0e8e23f4013400d8f1252f4006403781ee027c1b5801b000e09340d681f529a606c4244806101fa221c444811d2566231c24e876d063d0086004809f06d6006c0038001000a008401b81e9049a06b40fa94d303621224a5e8377012a1a2c443971b10f641e4959816d02c651cc849942f26360744061879b0f3e1d3c3db8745113d00de003809f054e567425482030076238447286790c9a21ec43095d3006e05842c381370106437a010c0212b3a018a020c04f029d00f613f825d0057586c015801b01aa024c4b981210236158c3e682a3083a22b4408809b0ec615e42bd87a909d200f40204039800e46bc026402b84aa00e4015847b2b4a586c044908f092e006400080052b0610743e6875b00ce011420181b90316436c33a848311be49b44598050808b586cad28089211e0064000800500ce560c3ad87cd00721074015847b092e10d446f88b3008a06e40c58675090649b4028c3d92ada03cc3a686af03350116ad2961b0112423c00c8001000a019c21a95830eb61f3401c802b092e089446f88b3083a11ec26c822f2ada03cc241819b07b201440228065227a0f22033c23509b206b2015d5a50112586c033908f003200ac201837329b900ae0dc8237031619d4015406783760562032c41d055609f201cd08f2c3600e2031c08906d2093202fc2af1135017603f806c80b7165c00440558d6e019a00ac0151fea3ffc0718e2a8083010402a8f7101463df202ac0db016e3daa00dc0390036251403380808037015400082150f9a00e420f8007011206b402d945d12e643cc0e0801b023a03dc2bd875b05220e6c19c864d116a4acc058405b80aa022401c8009000208543e6841f000e07d41cd864d00b6488c08e405baaba05ac4438587006d015602a8009000e0004002808929f61f3401c841f079652f4006805b12e643cc0e0801b01ee15ec3ad829100ba120c05a9683030208ba02ec0070cf21184254960d11be2384459887b06720e7c74f818b0c9a0e8c058405b800e19e4230841f0006016c1018021095258340a1864d11c21e5c0b0821d01ba1cfa02ad4fb0072000420f83cb2b4a000c0398067000e0154319807880ab1184b61891f11c2) (ReplayFast.packedGroup 4 0x30d560002001c821000300140048003000211cc4a1801a8003000400681e5001e077415780050012015476d40038022004c00681e5000a002402a806b1b520004001800700160082001c00300020854006800500121a14074829904c219ac172806702f616d2009c00302b2001400490e5050a003c0af848b001e057c002800d0012165c0098887290e03b2009c0f1000e003443d907928e6429c00f942e8007003c0088003001a079400080130c66005400382af16a6005a00ac4a100360004009800f0022000c00a801784fe0b843a9800f295e5c5c54288e10cea03040fd80a5207a080a00ac753000200341ca8b5311be23840d081a5115e41e41da812b22c601a40db4013801e0044001800d02be0a141168b29290d00460028901001100360008019001a00140048055086602ac16d82dd002e004a006c01d002a0b0415f800d001e000400c82af03ba3bb40088dfc803b0f2c00a82b7000a002402a8f1105820afc7aa8f411c0e1fd43f580331e920a1c7a8400d800a002439e801d0fea193401185970019008e002800900aa000400a89590582010a00ec01d083e005401182c1000a002402a813b002e053a011c00500120154047401d802a1c7c00780050012015400e80230fea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42517 : (runProg 6 (evenMask 217) (s42517,get4 s42517 0) p42517).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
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
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h56 h62 h64 h80 h84 h102 h103 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s42517 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3102 124),(R Z7661 u24 24),(R u1 Z3 1)⟩,⟨Z593,Z4079,Z593,Z593⟩,⟨Z1419,Z4952,Z1419,Z1419⟩,⟨Z2219,(R Z6778 u64 64),Z2219,Z2219⟩⟩,⟨⟨Z139,Z3456,Z139,Z139⟩,⟨(R u84 Z923 84),Z4228,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u29 Z1554 29),Z5127,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R Z7035 u64 64),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩⟩,⟨⟨Z317,Z3665,Z317,Z317⟩,⟨(R Z1117 u24 24),Z4471,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u103 Z1809 103),Z5447,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2557 113),(R (R Z7342 u24 24) u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z496,Z3877,Z496,Z496⟩,⟨Z1278,Z4763,Z1278,Z1278⟩,⟨(R u103 (R Z2026 u101 101) 103),Z5838,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨(R u49 Z2895 49),(R (R Z7457 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u127 (R u124 Z3296 124) 127),Z7707,(R u65 Z28 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4122,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u84 Z1450 84),Z4980,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2247,Z6807,Z2247,Z2247⟩⟩,⟨⟨Z178,Z3503,Z178,Z178⟩,⟨Z962,Z4326,Z962,Z962⟩,⟨Z1606,Z5210,Z1606,Z1606⟩,⟨Z2475,(R (R Z7117 u24 24) u64 64),Z2475,Z2475⟩⟩,⟨⟨(R u103 Z344 103),Z3739,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1142,Z4527,Z1142,Z1142⟩,⟨Z1832,Z5515,Z1832,Z1832⟩,⟨(R u113 Z2612 113),(R (R Z7407 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z512,Z3990,Z512,Z512⟩,⟨Z1322,Z4807,Z1322,Z1322⟩,⟨(R u102 Z2071 102),Z6266,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u62 Z2965 62),(R (R Z7475 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3333,(R Z7758 u64 64),(R u1 Z45 1)⟩,⟨Z724,Z4152,Z724,Z724⟩,⟨(R u29 Z1477 29),Z5036,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u124 Z2276 124),Z6849,(R u124 Z2276 124),(R u124 Z2276 124)⟩⟩,⟨⟨Z247,Z3570,Z247,Z247⟩,⟨(R u84 Z1025 84),Z4372,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1658 u80 80),Z5240,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2505 49),Z7202,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z391,Z3794,Z391,Z391⟩,⟨Z1179,Z4572,Z1179,Z1179⟩,⟨Z1855,Z5572,Z1855,Z1855⟩,⟨(R u49 Z2688 49),(R (R (R Z7423 u16 16) u24 24) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z544,Z4022,Z544,Z544⟩,⟨Z1355,Z4842,Z1355,Z1355⟩,⟨Z2157,(R (R Z6330 u16 16) u80 80),Z2157,Z2157⟩,⟨(R (R Z3024 u60 60) u63 63),(R Z7500 u64 64),(R (R Z3024 u60 60) u63 63),(R (R Z3024 u60 60) u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3395,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4200,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1503 29),Z5092,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2305 45),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z284,Z3615,Z284,Z284⟩,⟨(R u29 Z1044 29),Z4425,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1754,Z5293,Z1754,Z1754⟩,⟨(R u49 Z2524 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z459,Z3847,Z459,Z459⟩,⟨Z1229,Z4738,Z1229,Z1229⟩,⟨(R u102 Z1965 102),Z5657,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R (R Z2813 u39 39) u63 63),(R (R Z7439 u16 16) u80 80),(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩,⟨⟨Z563,Z4056,Z563,Z563⟩,⟨Z1383,Z4908,Z1383,Z1383⟩,⟨Z2186,Z6526,Z2186,Z2186⟩,⟨(R u124 Z3084 124),Z7614,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z7665 u24 24),(R u1 Z14 1)⟩,⟨Z600,Z4084,Z600,Z600⟩,⟨(R (R Z1438 u20 20) u60 60),Z4956,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2229,(R (R Z6782 u16 16) u80 80),Z2229,Z2229⟩⟩,⟨⟨Z159,Z3463,Z159,Z159⟩,⟨Z927,Z4232,Z927,Z927⟩,⟨(R u29 Z1565 29),Z5138,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2386 45),(R (R Z7069 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z329,Z3710,Z329,Z329⟩,⟨Z1122,Z4486,Z1122,Z1122⟩,⟨Z1820,Z5457,Z1820,Z1820⟩,⟨(R u49 Z2576 49),(R Z7352 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z500,Z3902,Z500,Z500⟩,⟨(R u93 Z1292 93),Z4772,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u56 Z2047 56),(R Z6098 u64 64),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z2916 u61 61),(R (R Z7461 u16 16) u80 80),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3317,Z7719,(R u65 Z32 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4134,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z4986,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨Z2255,(R Z6821 u24 24),Z2255,Z2255⟩⟩,⟨⟨(R u84 Z183 84),Z3524,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z970 84),Z4341,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5216,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2484 u80 80) u111 111),(R (R (R Z7190 u16 16) u24 24) u80 80),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨Z353,Z3759,Z353,Z353⟩,⟨Z1146,Z4532,Z1146,Z1146⟩,⟨Z1836,Z5525,Z1836,Z1836⟩,⟨(R u113 Z2616 113),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z524,Z3998,Z524,Z524⟩,⟨Z1328,Z4815,Z1328,Z1328⟩,⟨(R u109 Z2110 109),(R (R (R Z6302 u16 16) u24 24) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2986 124),(R (R Z7480 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3351,Z7776,(R u65 Z65 65)⟩,⟨(R Z748 u16 16),Z4165,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1486 93),Z5059,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u124 Z2282 124),Z6857,(R u124 Z2282 124),(R u124 Z2282 124)⟩⟩,⟨⟨Z258,Z3577,Z258,Z258⟩,⟨(R u84 Z1031 84),Z4378,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5248,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2509 113),(R Z7231 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3806,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1184,Z4652,Z1184,Z1184⟩,⟨Z1859,Z5593,Z1859,Z1859⟩,⟨(R u113 Z2720 113),(R (R (R Z7427 u16 16) u24 24) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z548,Z4026,Z548,Z548⟩,⟨Z1359,Z4852,Z1359,Z1359⟩,⟨Z2164,(R (R (R Z6345 u16 16) u64 64) u80 80),Z2164,Z2164⟩,⟨(R u127 (R u124 Z3030 124) 127),(R Z7560 u64 64),(R u127 (R u124 Z3030 124) 127),(R u127 (R u124 Z3030 124) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3418,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4206,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5102,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2324 109),(R (R Z6938 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u102 Z288 102),Z3619,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1065,Z4430,Z1065,Z1065⟩,⟨Z1758,Z5420,Z1758,Z1758⟩,⟨(R u49 Z2529 49),(R (R Z7304 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z472,Z3853,Z472,Z472⟩,⟨Z1235,Z4744,Z1235,Z1235⟩,⟨(R u102 Z1969 102),Z5687,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 (R u103 Z2830 103) 127),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨Z568,Z4066,Z568,Z568⟩,⟨Z1400,Z4914,Z1400,Z1400⟩,⟨Z2197,(R Z6597 u64 64),Z2197,Z2197⟩,⟨(R u124 Z3088 124),(R Z7635 u24 24),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3244 127),(R (R Z7672 u24 24) u64 64),(R u65 Z20 65)⟩,⟨Z611,Z4097,Z611,Z611⟩,⟨Z1442,Z4966,Z1442,Z1442⟩,⟨(R Z2236 u111 111),(R (R Z6786 u16 16) u80 80),(R Z2236 u111 111),(R Z2236 u111 111)⟩⟩,⟨⟨(R Z165 u20 20),Z3488,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z936,Z4313,Z936,Z936⟩,⟨(R u93 Z1582 93),Z5150,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2456 u64 64),(R (R Z7073 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u103 Z333 103),Z3719,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1128,Z4492,Z1128,Z1128⟩,⟨Z1824,Z5467,Z1824,Z1824⟩,⟨(R u49 Z2587 49),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z504,Z3975,Z504,Z504⟩,⟨Z1307,Z4778,Z1307,Z1307⟩,⟨(R (R Z2052 u38 38) u39 39),(R (R Z6174 u16 16) u80 80),(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨(R u113 Z2934 113),(R (R Z7466 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3321,Z7734,(R u1 Z37 1)⟩,⟨(R Z695 u16 16),Z4142,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u124 Z1458 124),Z4997,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R Z2267 u60 60),(R (R Z6828 u24 24) u64 64),(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨(R u84 Z187 84),Z3531,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1016 84),Z4347,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1643,Z5224,Z1643,Z1643⟩,⟨(R u49 Z2492 49),(R (R Z7194 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z366,Z3763,Z366,Z366⟩,⟨Z1161,Z4536,Z1161,Z1161⟩,⟨Z1845,Z5535,Z1845,Z1845⟩,⟨(R u56 Z2634 56),(R (R Z7415 u16 16) u80 80),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨Z531,Z4004,Z531,Z531⟩,⟨Z1341,Z4826,Z1341,Z1341⟩,⟨(R u109 Z2122 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2997 u126 126),(R (R Z7484 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3357,(R Z7802 u64 64),(R u65 Z69 65)⟩,⟨(R (R Z772 u80 80) u111 111),Z4169,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u93 Z1491 93),Z5063,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u124 Z2287 124),(R Z6873 u64 64),(R u124 Z2287 124),(R u124 Z2287 124)⟩⟩,⟨⟨(R Z269 u38 38),Z3585,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u84 Z1035 84),Z4395,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5258,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2515 113),(R Z7271 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3827,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1193,Z4673,Z1193,Z1193⟩,⟨Z1867,Z5603,Z1867,Z1867⟩,⟨(R u62 (R u56 Z2745 56) 62),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z555,Z4030,Z555,Z555⟩,⟨Z1369,Z4862,Z1369,Z1369⟩,⟨Z2175,(R Z6398 u64 64),Z2175,Z2175⟩,⟨(R u124 Z3034 124),(R Z7576 u24 24),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3430,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z904 u20 20),Z4210,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1527 93),Z5108,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6943 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R u102 Z292 102),Z3639,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u93 Z1082 93),Z4446,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1788 u39 39),Z5426,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2549 113),Z7317,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z478,Z3857,Z478,Z478⟩,⟨(R u84 Z1244 84),Z4753,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u102 (R Z1974 u101 101) 102),Z5711,(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨(R u56 Z2843 56),(R (R Z7447 u16 16) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z575,Z4070,Z575,Z575⟩,⟨Z1408,Z4923,Z1408,Z1408⟩,⟨Z2208,(R Z6706 u64 64),Z2208,Z2208⟩,⟨(R u124 Z3092 124),(R (R Z7642 u24 24) u64 64),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 (R Z3259 u125 125) 127),Z7697,(R u65 Z24 65)⟩,⟨Z615,Z4101,Z615,Z615⟩,⟨(R u124 Z1446 124),Z4972,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R Z2241 u111 111),(R (R Z6790 u16 16) u80 80),(R Z2241 u111 111),(R Z2241 u111 111)⟩⟩,⟨⟨(R u84 Z173 84),Z3495,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z957 u20 20),Z4318,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5173,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7078 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z340,Z3732,Z340,Z340⟩,⟨Z1135,Z4514,Z1135,Z1135⟩,⟨Z1828,Z5494,Z1828,Z1828⟩,⟨(R u49 Z2591 49),(R (R Z7403 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z508,Z3980,Z508,Z508⟩,⟨Z1315,Z4801,Z1315,Z1315⟩,⟨(R u103 Z2063 103),(R Z6230 u64 64),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u62 Z2952 62),(R (R Z7470 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3326,Z7742,(R u1 Z41 1)⟩,⟨(R Z719 u80 80),Z4147,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1471 29),Z5007,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u124 Z2271 124),Z6842,(R u124 Z2271 124),(R u124 Z2271 124)⟩⟩,⟨⟨(R u65 Z221 65),Z3542,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1020 84),Z4352,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1654,Z5230,Z1654,Z1654⟩,⟨(R u49 Z2497 49),(R (R Z7198 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3771,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R Z1171 u24 24),Z4564,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1849,Z5545,Z1849,Z1849⟩,⟨(R u124 Z2668 124),(R (R Z7419 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z539,Z4010,Z539,Z539⟩,⟨Z1351,Z4832,Z1351,Z1351⟩,⟨Z2150,(R (R Z6321 u16 16) u80 80),Z2150,Z2150⟩,⟨(R (R Z3020 u60 60) u63 63),(R (R (R Z7488 u16 16) u64 64) u80 80),(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3384,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z830,Z4194,Z830,Z830⟩,⟨(R (R u93 Z1499 93) u125 125),Z5088,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2298 45),(R (R Z6917 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u102 Z277 102),Z3595,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u84 Z1039 84),Z4402,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1737 u38 38),Z5270,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2519 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3840,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1198,Z4733,Z1198,Z1198⟩,⟨(R (R Z1894 u38 38) u39 39),Z5633,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7435 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z559,Z4051,Z559,Z559⟩,⟨Z1378,Z4889,Z1378,Z1378⟩,⟨Z2182,(R Z6473 u24 24),Z2182,Z2182⟩,⟨(R u124 Z3080 124),(R Z7596 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3451,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z908,Z4215,Z908,Z908⟩,⟨(R u93 Z1532 93),Z5117,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z6970 u64 64),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z302,Z3647,Z302,Z302⟩,⟨Z1101,Z4450,Z1101,Z1101⟩,⟨(R u103 Z1797 103),Z5437,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2553 113),(R Z7332 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z489,Z3873,Z489,Z489⟩,⟨(R u29 Z1260 29),Z4757,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2013 103),Z5738,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R Z7453 u16 16) u80 80),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z585,Z4075,Z585,Z585⟩,⟨Z1412,Z4927,Z1412,Z1412⟩,⟨Z2212,(R Z6752 u24 24),Z2212,Z2212⟩,⟨(R u124 Z3097 124),(R Z7653 u24 24),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u124 Z3103 124),(R Z7662 u24 24),(R u1 Z7 1)⟩,⟨Z594,Z4080,Z594,Z594⟩,⟨Z1425,Z4953,Z1425,Z1425⟩,⟨Z2223,(R (R Z6779 u16 16) u80 80),Z2223,Z2223⟩⟩,⟨⟨Z141,Z3458,Z141,Z141⟩,⟨(R u84 Z924 84),Z4229,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u29 Z1555 29),Z5128,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2362 109),(R (R Z7038 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R Z322 u39 39),Z3668,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R Z1118 u24 24),Z4472,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1815,Z5448,Z1815,Z1815⟩,⟨(R u113 Z2558 113),Z7344,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z497,Z3878,Z497,Z497⟩,⟨(R u93 Z1281 93),Z4769,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u111 111),(R (R Z5970 u16 16) u80 80),(R (R u103 (R Z2027 u101 101) 103) u111 111),(R (R u103 (R Z2027 u101 101) 103) u111 111)⟩,⟨(R u49 Z2902 49),(R (R Z7458 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u127 (R u124 Z3297 124) 127),Z7708,(R u65 Z29 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4123,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1451,Z4981,Z1451,Z1451⟩,⟨Z2249,(R Z6817 u64 64),Z2249,Z2249⟩⟩,⟨⟨(R u84 Z179 84),Z3505,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z967 84),Z4327,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5211,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2478,(R (R Z7173 u16 16) u80 80),Z2478,Z2478⟩⟩,⟨⟨(R u103 Z345 103),Z3741,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1143,Z4529,Z1143,Z1143⟩,⟨Z1833,Z5516,Z1833,Z1833⟩,⟨(R u113 Z2613 113),(R (R Z7408 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z518,Z3991,Z518,Z518⟩,⟨Z1323,Z4808,Z1323,Z1323⟩,⟨Z2083,(R Z6290 u64 64),Z2083,Z2083⟩,⟨(R Z2970 u60 60),(R (R Z7476 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3335,Z7769,(R u65 Z62 65)⟩,⟨(R Z745 u16 16),Z4162,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5037,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2277,Z6850,Z2277,Z2277⟩⟩,⟨⟨Z249,Z3572,Z249,Z249⟩,⟨(R u84 Z1026 84),Z4374,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1659,Z5241,Z1659,Z1659⟩,⟨(R u113 Z2506 113),Z7224,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z392,Z3797,Z392,Z392⟩,⟨Z1180,Z4649,Z1180,Z1180⟩,⟨Z1856,Z5587,Z1856,Z1856⟩,⟨(R Z2705 u61 61),(R (R (R Z7424 u16 16) u24 24) u80 80),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z545,Z4023,Z545,Z545⟩,⟨Z1356,Z4843,Z1356,Z1356⟩,⟨Z2158,(R (R Z6338 u16 16) u80 80),Z2158,Z2158⟩,⟨(R u127 (R u124 Z3026 124) 127),(R Z7501 u24 24),(R u127 (R u124 Z3026 124) 127),(R u127 (R u124 Z3026 124) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3397,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4202,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5095,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6935 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨Z285,Z3616,Z285,Z285⟩,⟨(R u29 Z1051 29),Z4426,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u102 Z1755 102),Z5298,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2525 49),(R (R Z7299 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z465,Z3848,Z465,Z465⟩,⟨Z1230,Z4739,Z1230,Z1230⟩,⟨(R u102 Z1966 102),Z5658,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u127 (R u103 Z2827 103) 127),(R (R Z7440 u16 16) u80 80),(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨Z564,Z4062,Z564,Z564⟩,⟨Z1386,Z4909,Z1386,Z1386⟩,⟨Z2187,(R Z6530 u64 64),Z2187,Z2187⟩,⟨(R u124 Z3085 124),(R Z7617 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z7666 u24 24) u64 64),(R u1 Z16 1)⟩,⟨Z605,Z4094,Z605,Z605⟩,⟨(R (R Z1439 u20 20) u60 60),Z4959,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2230,(R (R Z6783 u16 16) u80 80),Z2230,Z2230⟩⟩,⟨⟨(R Z162 u20 20),Z3464,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z928,Z4233,Z928,Z928⟩,⟨(R u29 Z1567 29),Z5141,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2395 45),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u103 Z330 103),Z3715,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1124,Z4487,Z1124,Z1124⟩,⟨Z1821,Z5458,Z1821,Z1821⟩,⟨(R u49 Z2577 49),(R Z7376 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z501,Z3923,Z501,Z501⟩,⟨(R u93 Z1293 93),Z4773,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2048,(R (R Z6110 u16 16) u80 80),Z2048,Z2048⟩,⟨(R u113 Z2921 113),(R (R Z7462 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3318,Z7723,(R u65 Z34 65)⟩,⟨Z671,Z4135,Z671,Z671⟩,⟨(R u124 Z1455 124),Z4991,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2257,(R Z6822 u24 24),Z2257,Z2257⟩⟩,⟨⟨(R u84 Z184 84),Z3525,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z971 84),Z4342,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5217,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2485 u80 80) u111 111),(R (R Z7191 u16 16) u80 80),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩⟩,⟨⟨Z354,Z3760,Z354,Z354⟩,⟨Z1147,Z4533,Z1147,Z1147⟩,⟨Z1837,Z5526,Z1837,Z1837⟩,⟨(R u113 Z2617 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z525,Z4001,Z525,Z525⟩,⟨Z1329,Z4819,Z1329,Z1329⟩,⟨(R u109 Z2115 109),(R (R Z6305 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2987 124),(R (R Z7481 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3352,(R Z7781 u64 64),(R u65 Z66 65)⟩,⟨Z750,Z4166,Z750,Z750⟩,⟨(R u93 Z1487 93),Z5060,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2283,(R Z6862 u64 64),Z2283,Z2283⟩⟩,⟨⟨Z259,Z3578,Z259,Z259⟩,⟨(R u84 Z1032 84),Z4380,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5251,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2510 113),(R (R Z7237 u24 24) u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z402,Z3820,Z402,Z402⟩,⟨Z1186,Z4654,Z1186,Z1186⟩,⟨Z1862,Z5598,Z1862,Z1862⟩,⟨(R (R Z2731 u101 101) u125 125),(R (R (R Z7428 u16 16) u24 24) u80 80),(R (R Z2731 u101 101) u125 125),(R (R Z2731 u101 101) u125 125)⟩⟩,⟨⟨Z550,Z4027,Z550,Z550⟩,⟨Z1360,Z4853,Z1360,Z1360⟩,⟨Z2166,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2166,Z2166⟩,⟨(R u127 (R u124 Z3031 124) 127),(R Z7567 u24 24),(R u127 (R u124 Z3031 124) 127),(R u127 (R u124 Z3031 124) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3422,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z883,Z4207,Z883,Z883⟩,⟨(R u29 Z1508 29),Z5103,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R (R u109 (R Z2328 u101 101) 109) u111 111) u125 125),(R (R Z6939 u16 16) u80 80),(R (R (R u109 (R Z2328 u101 101) 109) u111 111) u125 125),(R (R (R u109 (R Z2328 u101 101) 109) u111 111) u125 125)⟩⟩,⟨⟨(R u102 Z289 102),Z3620,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u93 Z1070 93),Z4432,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1762,Z5421,Z1762,Z1762⟩,⟨(R u49 Z2530 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z475,Z3854,Z475,Z475⟩,⟨(R u84 Z1238 84),Z4745,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u102 (R Z1971 u101 101) 102),Z5688,(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨(R u127 Z2831 127),(R (R Z7444 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z569,Z4067,Z569,Z569⟩,⟨Z1403,Z4915,Z1403,Z1403⟩,⟨Z2198,(R Z6626 u64 64),Z2198,Z2198⟩,⟨(R u124 Z3089 124),(R Z7636 u24 24),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3246 127),(R (R Z7681 u24 24) u64 64),(R u65 Z21 65)⟩,⟨(R Z612 u80 80),Z4098,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u124 Z1443 124),Z4967,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R Z2237 u111 111),(R (R Z6787 u16 16) u80 80),(R Z2237 u111 111),(R Z2237 u111 111)⟩⟩,⟨⟨(R Z166 u20 20),Z3489,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z953,Z4314,Z953,Z953⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5151,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R Z2457 u16 16),(R (R Z7074 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z334,Z3722,Z334,Z334⟩,⟨Z1132,Z4494,Z1132,Z1132⟩,⟨Z1825,Z5468,Z1825,Z1825⟩,⟨(R u49 Z2588 49),(R (R Z7400 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z505,Z3976,Z505,Z505⟩,⟨Z1309,Z4779,Z1309,Z1309⟩,⟨(R u103 (R u102 Z2057 102) 103),Z6182,(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨(R u113 Z2939 113),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3323,Z7735,(R u1 Z38 1)⟩,⟨Z714,Z4143,Z714,Z714⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5002,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R Z2268 u60 60),Z6839,(R Z2268 u60 60),(R Z2268 u60 60)⟩⟩,⟨⟨Z189,Z3536,Z189,Z189⟩,⟨(R u84 Z1017 84),Z4349,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1647,Z5225,Z1647,Z1647⟩,⟨(R u49 Z2493 49),(R (R Z7195 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3764,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1167,Z4561,Z1167,Z1167⟩,⟨Z1846,Z5536,Z1846,Z1846⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z7416 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z532,Z4005,Z532,Z532⟩,⟨Z1345,Z4827,Z1345,Z1345⟩,⟨(R u109 Z2128 109),(R (R Z6313 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2999,(R (R (R Z7485 u16 16) u64 64) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3359,(R Z7816 u64 64),(R u65 Z70 65)⟩,⟨(R (R Z773 u80 80) u111 111),Z4170,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u93 Z1493 93),Z5066,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u124 Z2288 124),(R Z6882 u64 64),(R u124 Z2288 124),(R u124 Z2288 124)⟩⟩,⟨⟨(R Z270 u38 38),Z3589,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u84 Z1036 84),Z4398,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1712,Z5261,Z1712,Z1712⟩,⟨(R u113 Z2516 113),(R Z7277 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3829,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1195,Z4674,Z1195,Z1195⟩,⟨Z1868,Z5610,Z1868,Z1868⟩,⟨(R u62 (R u56 Z2749 56) 62),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z556,Z4031,Z556,Z556⟩,⟨Z1370,Z4863,Z1370,Z1370⟩,⟨Z2176,Z6406,Z2176,Z2176⟩,⟨(R u124 Z3035 124),(R (R Z7577 u24 24) u64 64),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3433,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z905 u20 20),Z4211,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1528 93),Z5109,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2333 45),(R (R Z6944 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u102 Z293 102),Z3641,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u93 Z1083 93),Z4447,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1789,Z5432,Z1789,Z1789⟩,⟨(R u113 Z2550 113),Z7318,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z483,Z3861,Z483,Z483⟩,⟨(R Z1251 u120 120),Z4754,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u102 (R Z1975 u101 101) 102),Z5712,(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R u56 Z2846 56),(R (R Z7450 u16 16) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z579,Z4071,Z579,Z579⟩,⟨Z1409,Z4924,Z1409,Z1409⟩,⟨Z2209,(R (R Z6716 u16 16) u80 80),Z2209,Z2209⟩,⟨(R u124 Z3094 124),(R Z7644 u24 24),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 (R (R Z3260 u111 111) u125 125) 127),Z7698,(R u65 Z25 65)⟩,⟨(R Z616 u80 80),Z4102,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u84 Z1447 84),Z4973,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2242,(R (R Z6791 u16 16) u80 80),Z2242,Z2242⟩⟩,⟨⟨(R u84 Z175 84),Z3496,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R Z958 u20 20),Z4319,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 Z1593 93),Z5178,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7080 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R u103 Z341 103),Z3733,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1136,Z4516,Z1136,Z1136⟩,⟨Z1829,Z5509,Z1829,Z1829⟩,⟨(R u113 Z2603 113),(R (R Z7404 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z509,Z3982,Z509,Z509⟩,⟨Z1316,Z4802,Z1316,Z1316⟩,⟨(R u103 Z2065 103),(R (R Z6234 u16 16) u80 80),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u62 Z2953 62),(R (R Z7471 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3327,Z7748,(R u1 Z42 1)⟩,⟨(R Z720 u80 80),Z4148,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1473 29),Z5014,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2272,Z6844,Z2272,Z2272⟩⟩,⟨⟨(R u65 Z226 65),Z3559,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u84 Z1021 84),Z4369,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1655 u80 80),Z5235,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2500 49),(R (R Z7199 u16 16) u80 80),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z380,Z3773,Z380,Z380⟩,⟨(R Z1172 u24 24),Z4567,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1850,Z5546,Z1850,Z1850⟩,⟨(R u124 (R u84 Z2669 84) 124),(R (R Z7420 u16 16) u80 80),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z541,Z4011,Z541,Z541⟩,⟨Z1352,Z4833,Z1352,Z1352⟩,⟨Z2151,(R (R Z6322 u16 16) u80 80),Z2151,Z2151⟩,⟨(R (R Z3021 u60 60) u63 63),Z7490,(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3385,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4195,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1500,Z5089,Z1500,Z1500⟩,⟨(R u45 Z2299 45),(R Z6931 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z281,Z3596,Z281,Z281⟩,⟨(R u84 Z1040 84),Z4403,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u102 Z1749 102),Z5271,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u113 Z2521 113),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3842,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1199,Z4734,Z1199,Z1199⟩,⟨(R u102 Z1961 102),Z5638,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2787,(R (R Z7436 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z560,Z4052,Z560,Z560⟩,⟨Z1380,Z4904,Z1380,Z1380⟩,⟨Z2183,(R Z6481 u24 24),Z2183,Z2183⟩,⟨(R u124 Z3081 124),(R Z7604 u64 64),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3452,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z920 84),Z4216,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1534 93),Z5120,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2356 109),(R Z6975 u24 24),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z306,Z3649,Z306,Z306⟩,⟨Z1102,Z4451,Z1102,Z1102⟩,⟨(R u103 Z1798 103),Z5438,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2554 113),(R Z7334 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z491,Z3874,Z491,Z491⟩,⟨(R u29 Z1261 29),Z4758,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u103 Z2022 103),Z5768,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R Z7454 u16 16) u80 80),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z586 u16 16),Z4076,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1413,Z4930,Z1413,Z1413⟩,⟨Z2215,(R Z6763 u64 64),Z2215,Z2215⟩,⟨(R u124 Z3098 124),(R Z7658 u24 24),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u124 Z3104 124),(R Z7663 u24 24),(R u1 Z10 1)⟩,⟨Z595,Z4082,Z595,Z595⟩,⟨(R (R Z1435 u20 20) u60 60),Z4954,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2224,(R (R Z6780 u16 16) u80 80),Z2224,Z2224⟩⟩,⟨⟨Z146,Z3460,Z146,Z146⟩,⟨(R u84 Z925 84),Z4230,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u29 Z1556 29),Z5132,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 (R u102 Z2364 102) 109),(R (R Z7053 u16 16) u80 80),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩⟩,⟨⟨(R Z323 u39 39),Z3691,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1119 u24 24),Z4474,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1818,Z5449,Z1818,Z1818⟩,⟨Z2574,Z7346,Z2574,Z2574⟩⟩,⟨⟨Z498,Z3879,Z498,Z498⟩,⟨(R u93 Z1286 93),Z4770,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R u103 (R Z2029 u101 101) 103) u111 111),(R Z6026 u64 64),(R (R u103 (R Z2029 u101 101) 103) u111 111),(R (R u103 (R Z2029 u101 101) 103) u111 111)⟩,⟨(R u49 Z2908 49),(R (R Z7459 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 Z3300 127),Z7716,(R u65 Z30 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4124,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u124 Z1452 124),Z4984,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2251,(R Z6818 u24 24),Z2251,Z2251⟩⟩,⟨⟨(R u84 Z181 84),Z3506,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z968 84),Z4329,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5212,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R Z2482 u111 111),(R (R Z7188 u16 16) u80 80),(R Z2482 u111 111),(R Z2482 u111 111)⟩⟩,⟨⟨(R u103 Z346 103),Z3756,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1144,Z4530,Z1144,Z1144⟩,⟨Z1834,Z5521,Z1834,Z1834⟩,⟨(R u113 Z2614 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z519,Z3994,Z519,Z519⟩,⟨Z1325,Z4813,Z1325,Z1325⟩,⟨(R u45 Z2084 45),(R (R Z6294 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2975 124),(R (R Z7477 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3337,Z7770,(R u65 Z63 65)⟩,⟨(R Z746 u16 16),Z4163,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1484 93),Z5042,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u124 Z2278 124),(R Z6855 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨Z250,Z3574,Z250,Z250⟩,⟨(R u84 Z1027 84),Z4375,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5242,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2507 113),Z7225,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z398,Z3799,Z398,Z398⟩,⟨Z1181,Z4650,Z1181,Z1181⟩,⟨Z1857,Z5588,Z1857,Z1857⟩,⟨(R u113 Z2708 113),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z546,Z4024,Z546,Z546⟩,⟨Z1357,Z4844,Z1357,Z1357⟩,⟨Z2159,(R (R Z6341 u16 16) u80 80),Z2159,Z2159⟩,⟨(R u124 Z3028 124),(R (R Z7511 u24 24) u64 64),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3399,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4203,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1505 29),Z5096,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2314 109),(R (R Z6936 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u102 Z286 102),Z3617,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u29 Z1056 29),Z4427,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u102 Z1756 102),Z5418,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2526 49),(R (R Z7300 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z466,Z3850,Z466,Z466⟩,⟨(R u84 Z1232 84),Z4740,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u102 Z1967 102),Z5666,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u127 Z2828 127),(R (R Z7441 u16 16) u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z565,Z4063,Z565,Z565⟩,⟨Z1394,Z4910,Z1394,Z1394⟩,⟨Z2188,Z6542,Z2188,Z2188⟩,⟨(R u124 Z3086 124),(R Z7633 u24 24),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u62 (R Z3183 u61 61) 62),(R Z7667 u24 24),(R u1 Z18 1)⟩,⟨Z606,Z4095,Z606,Z606⟩,⟨Z1440,Z4960,Z1440,Z1440⟩,⟨Z2231,(R (R Z6784 u16 16) u80 80),Z2231,Z2231⟩⟩,⟨⟨Z163,Z3465,Z163,Z163⟩,⟨Z929,Z4234,Z929,Z929⟩,⟨(R u93 Z1580 93),Z5142,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2435,(R (R Z7071 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z331,Z3716,Z331,Z331⟩,⟨Z1125,Z4490,Z1125,Z1125⟩,⟨Z1822,Z5459,Z1822,Z1822⟩,⟨(R u49 Z2578 49),(R Z7382 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z502,Z3973,Z502,Z502⟩,⟨(R u93 Z1299 93),Z4774,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u56 Z2049 56),Z6170,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u113 Z2927 113),(R (R Z7464 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨Z35,Z3319,(R Z7726 u64 64),Z35⟩,⟨(R Z692 u16 16),Z4136,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u84 Z1456 84),Z4992,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2260,(R Z6823 u24 24),Z2260,Z2260⟩⟩,⟨⟨Z185,Z3527,Z185,Z185⟩,⟨Z979,Z4343,Z979,Z979⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5222,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2486 u80 80) u111 111),(R (R Z7192 u16 16) u80 80),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩⟩,⟨⟨Z357,Z3761,Z357,Z357⟩,⟨Z1148,Z4534,Z1148,Z1148⟩,⟨Z1838,Z5527,Z1838,Z1838⟩,⟨Z2626,(R (R Z7413 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z529,Z4002,Z529,Z529⟩,⟨Z1330,Z4820,Z1330,Z1330⟩,⟨(R u109 Z2116 109),(R (R Z6306 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2988 124),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3353,(R Z7786 u64 64),(R u65 Z67 65)⟩,⟨Z767,Z4167,Z767,Z767⟩,⟨(R u93 Z1489 93),Z5061,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u124 Z2284 124),Z6863,(R u124 Z2284 124),(R u124 Z2284 124)⟩⟩,⟨⟨Z261,Z3581,Z261,Z261⟩,⟨(R u84 Z1033 84),Z4382,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5252,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2513 113),Z7240,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3821,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1190,Z4655,Z1190,Z1190⟩,⟨Z1865,Z5601,Z1865,Z1865⟩,⟨Z2734,(R (R (R Z7429 u16 16) u24 24) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z551,Z4028,Z551,Z551⟩,⟨Z1365,Z4854,Z1365,Z1365⟩,⟨Z2170,Z6350,Z2170,Z2170⟩,⟨(R u127 (R u124 Z3032 124) 127),(R Z7570 u24 24),(R u127 (R u124 Z3032 124) 127),(R u127 (R u124 Z3032 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3427,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z900,Z4208,Z900,Z900⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5104,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2329,(R (R Z6940 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z290,Z3633,Z290,Z290⟩,⟨(R u93 Z1076 93),Z4442,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1765,Z5424,Z1765,Z1765⟩,⟨(R u49 Z2531 49),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z476,Z3855,Z476,Z476⟩,⟨(R u84 Z1239 84),Z4746,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u102 (R Z1972 u101 101) 102),Z5693,(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨(R u127 (R u103 Z2833 103) 127),(R (R Z7445 u16 16) u80 80),(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩,⟨⟨Z573,Z4068,Z573,Z573⟩,⟨Z1406,Z4916,Z1406,Z1406⟩,⟨Z2199,(R Z6650 u64 64),Z2199,Z2199⟩,⟨(R u124 Z3090 124),(R Z7638 u24 24),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3255 127),(R (R Z7686 u24 24) u64 64),(R u65 Z22 65)⟩,⟨(R Z613 u80 80),Z4099,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u84 Z1444 84),Z4968,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R Z2238 u111 111),(R (R Z6788 u16 16) u80 80),(R Z2238 u111 111),(R Z2238 u111 111)⟩⟩,⟨⟨(R Z167 u20 20),Z3491,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z954,Z4315,Z954,Z954⟩,⟨(R u93 Z1590 93),Z5152,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7075 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u103 Z335 103),Z3724,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1133,Z4495,Z1133,Z1133⟩,⟨Z1826,Z5488,Z1826,Z1826⟩,⟨(R u49 Z2589 49),(R (R Z7401 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z506,Z3978,Z506,Z506⟩,⟨Z1310,Z4799,Z1310,Z1310⟩,⟨(R u103 (R u102 Z2058 102) 103),(R Z6185 u24 24),(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨(R Z2942 u125 125),(R (R Z7468 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3324,(R Z7740 u64 64),(R u1 Z39 1)⟩,⟨Z715,Z4144,Z715,Z715⟩,⟨(R u29 Z1468 29),Z5005,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2269,Z6840,Z2269,Z2269⟩⟩,⟨⟨(R u1 Z195 1),Z3538,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1018 84),Z4350,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1650,Z5228,Z1650,Z1650⟩,⟨(R u49 Z2494 49),(R (R Z7196 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3765,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R Z1169 u24 24),Z4562,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1847,Z5537,Z1847,Z1847⟩,⟨(R u124 Z2662 124),(R (R Z7417 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z533,Z4006,Z533,Z533⟩,⟨Z1347,Z4828,Z1347,Z1347⟩,⟨Z2133,(R (R Z6314 u16 16) u80 80),Z2133,Z2133⟩,⟨Z3015,(R (R Z7486 u16 16) u80 80),Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3372,(R Z7831 u64 64),(R u65 Z71 65)⟩,⟨(R (R Z774 u80 80) u111 111),Z4171,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u93 Z1494 93),Z5067,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2290,(R (R Z6886 u16 16) u80 80),Z2290,Z2290⟩⟩,⟨⟨Z275,Z3591,Z275,Z275⟩,⟨(R u84 Z1037 84),Z4399,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1735 u38 38),Z5262,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2517 113),(R Z7291 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3830,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1196,Z4675,Z1196,Z1196⟩,⟨Z1869,Z5612,Z1869,Z1869⟩,⟨(R u102 Z2770 102),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z557,Z4032,Z557,Z557⟩,⟨Z1374,Z4883,Z1374,Z1374⟩,⟨Z2177,(R Z6446 u64 64),Z2177,Z2177⟩,⟨(R u127 Z3044 127),Z7578,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3434,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z906 u20 20),Z4212,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1529 93),Z5110,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z294,Z3642,Z294,Z294⟩,⟨Z1091,Z4448,Z1091,Z1091⟩,⟨(R Z1791 u39 39),Z5433,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2551 113),(R Z7320 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z486,Z3866,Z486,Z486⟩,⟨Z1254,Z4755,Z1254,Z1254⟩,⟨(R u103 Z2009 103),Z5732,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u56 Z2852 56),(R (R Z7451 u16 16) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z580,Z4072,Z580,Z580⟩,⟨Z1410,Z4925,Z1410,Z1410⟩,⟨Z2210,(R (R Z6733 u16 16) u80 80),Z2210,Z2210⟩,⟨(R u124 Z3095 124),(R Z7645 u24 24),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u127 (R (R Z3261 u111 111) u125 125) 127),Z7703,(R u65 Z26 65)⟩,⟨(R Z617 u80 80),Z4103,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z4974,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨Z2243,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2243,Z2243⟩⟩,⟨⟨Z176,Z3498,Z176,Z176⟩,⟨(R Z959 u20 20),Z4322,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5208,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨Z2472,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2472,Z2472⟩⟩,⟨⟨(R u103 Z342 103),Z3735,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1137,Z4525,Z1137,Z1137⟩,⟨Z1830,Z5510,Z1830,Z1830⟩,⟨(R u113 Z2604 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z510,Z3983,Z510,Z510⟩,⟨Z1317,Z4803,Z1317,Z1317⟩,⟨(R u102 Z2067 102),Z6238,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u62 Z2963 62),(R (R Z7472 u16 16) u80 80),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3328,Z7750,(R u1 Z43 1)⟩,⟨(R Z721 u80 80),Z4150,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1474 29),Z5015,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u124 Z2274 124),(R Z6847 u64 64),(R u124 Z2274 124),(R u124 Z2274 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3564,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u84 Z1022 84),Z4370,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1656 u80 80),Z5236,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2502 49),(R (R Z7200 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z382,Z3774,Z382,Z382⟩,⟨(R Z1173 u24 24),Z4568,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1852,Z5566,Z1852,Z1852⟩,⟨(R u124 (R u84 Z2674 84) 124),(R (R Z7421 u16 16) u80 80),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z542,Z4012,Z542,Z542⟩,⟨Z1353,Z4838,Z1353,Z1353⟩,⟨Z2152,(R (R Z6326 u16 16) u80 80),Z2152,Z2152⟩,⟨(R (R Z3022 u60 60) u63 63),Z7498,(R (R Z3022 u60 60) u63 63),(R (R Z3022 u60 60) u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3392,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4198,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1501 29),Z5090,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2301 45),(R (R Z6932 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u102 Z282 102),Z3613,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u84 Z1041 84),Z4404,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u102 Z1750 102),Z5272,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2522,(R (R Z7296 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z447 65),Z3843,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1200,Z4736,Z1200,Z1200⟩,⟨(R u102 Z1962 102),Z5653,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u56 Z2791 56),(R (R Z7437 u16 16) u80 80),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z561,Z4054,Z561,Z561⟩,⟨Z1381,Z4906,Z1381,Z1381⟩,⟨Z2184,(R (R Z6490 u24 24) u64 64),Z2184,Z2184⟩,⟨(R u124 Z3082 124),(R Z7611 u64 64),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3454,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z921 84),Z4226,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1552 u126 126),Z5121,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z6981 u24 24) u64 64),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩⟩,⟨⟨Z308,Z3651,Z308,Z308⟩,⟨Z1114,Z4452,Z1114,Z1114⟩,⟨Z1800,Z5443,Z1800,Z1800⟩,⟨(R u113 Z2555 113),(R Z7336 u24 24),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z492,Z3875,Z492,Z492⟩,⟨(R u29 Z1266 29),Z4761,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u111 111),Z5769,(R (R u103 (R Z2024 u101 101) 103) u111 111),(R (R u103 (R Z2024 u101 101) 103) u111 111)⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R Z7455 u16 16) u80 80),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z588 u16 16),Z4077,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1414,Z4931,Z1414,Z1414⟩,⟨Z2217,(R (R Z6764 u16 16) u80 80),Z2217,Z2217⟩,⟨(R u124 Z3100 124),(R (R Z7659 u24 24) u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7664 u24 24),(R u1 Z11 1)⟩,⟨Z599,Z4083,Z599,Z599⟩,⟨(R (R Z1437 u20 20) u60 60),Z4955,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2225,(R (R (R Z6781 u16 16) u24 24) u80 80),Z2225,Z2225⟩⟩,⟨⟨Z148,Z3462,Z148,Z148⟩,⟨Z926,Z4231,Z926,Z926⟩,⟨(R u29 Z1564 29),Z5133,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2383 45),(R (R Z7068 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z328,Z3708,Z328,Z328⟩,⟨(R Z1121 u24 24),Z4476,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1819,Z5454,Z1819,Z1819⟩,⟨Z2575,Z7351,Z2575,Z2575⟩⟩,⟨⟨Z499,Z3881,Z499,Z499⟩,⟨(R u93 Z1287 93),Z4771,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2030,(R (R Z6042 u16 16) u80 80),Z2030,Z2030⟩,⟨(R u49 Z2913 49),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u124 Z3309 124),Z7718,(R u65 Z31 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4130,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u84 Z1453 84),Z4985,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2253,(R Z6819 u24 24),Z2253,Z2253⟩⟩,⟨⟨Z182,Z3517,Z182,Z182⟩,⟨(R u84 Z969 84),Z4330,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5215,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2483 u80 80) u111 111),(R (R Z7189 u16 16) u80 80),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨Z347,Z3758,Z347,Z347⟩,⟨Z1145,Z4531,Z1145,Z1145⟩,⟨Z1835,Z5522,Z1835,Z1835⟩,⟨(R u113 Z2615 113),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z522,Z3997,Z522,Z522⟩,⟨Z1327,Z4814,Z1327,Z1327⟩,⟨(R u45 Z2095 45),(R (R (R Z6301 u16 16) u24 24) u80 80),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u124 Z2976 124),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3339,(R Z7775 u64 64),(R u65 Z64 65)⟩,⟨(R Z747 u16 16),Z4164,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1485 93),Z5058,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u124 Z2280 124),Z6856,(R u124 Z2280 124),(R u124 Z2280 124)⟩⟩,⟨⟨Z255,Z3575,Z255,Z255⟩,⟨(R u84 Z1028 84),Z4376,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5247,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2508 113),(R Z7227 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3800,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1183,Z4651,Z1183,Z1183⟩,⟨Z1858,Z5592,Z1858,Z1858⟩,⟨(R u113 Z2714 113),(R (R (R Z7426 u16 16) u24 24) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z547,Z4025,Z547,Z547⟩,⟨Z1358,Z4849,Z1358,Z1358⟩,⟨Z2161,(R (R Z6342 u16 16) u80 80),Z2161,Z2161⟩,⟨(R u124 Z3029 124),(R Z7551 u64 64),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3417,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4204,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1506 29),Z5097,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2317 109),(R (R Z6937 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z287,Z3618,Z287,Z287⟩,⟨(R u29 Z1057 29),Z4428,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u102 Z1757 102),Z5419,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2527 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z471,Z3852,Z471,Z471⟩,⟨(R u84 Z1233 84),Z4741,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R u102 Z1968 102),Z5667,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u103 Z2829 103),(R (R Z7442 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z567,Z4064,Z567,Z567⟩,⟨Z1396,Z4911,Z1396,Z1396⟩,⟨Z2189,Z6574,Z2189,Z2189⟩,⟨(R u124 Z3087 124),(R Z7634 u24 24),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3242 127),(R Z7671 u24 24),(R u65 Z19 65)⟩,⟨Z607,Z4096,Z607,Z607⟩,⟨(R u84 Z1441 84),Z4961,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2235,(R (R Z6785 u16 16) u80 80),Z2235,Z2235⟩⟩,⟨⟨(R Z164 u20 20),Z3467,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z934,Z4235,Z934,Z934⟩,⟨(R u93 Z1581 93),Z5143,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2440,(R (R Z7072 u16 16) u80 80),Z2440,Z2440⟩⟩,⟨⟨Z332,Z3718,Z332,Z332⟩,⟨Z1127,Z4491,Z1127,Z1127⟩,⟨Z1823,Z5466,Z1823,Z1823⟩,⟨(R u49 Z2579 49),(R (R Z7398 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z503,Z3974,Z503,Z503⟩,⟨Z1304,Z4777,Z1304,Z1304⟩,⟨(R u56 Z2050 56),(R (R Z6173 u16 16) u80 80),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u113 Z2933 113),(R (R Z7465 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3320,Z7733,(R u1 Z36 1)⟩,⟨(R Z694 u16 16),Z4138,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z4995,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R Z2266 u60 60),(R Z6825 u24 24),(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨(R u84 Z186 84),Z3528,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z988,Z4346,Z988,Z988⟩,⟨Z1641,Z5223,Z1641,Z1641⟩,⟨(R u49 Z2490 49),(R (R Z7193 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z360,Z3762,Z360,Z360⟩,⟨Z1160,Z4535,Z1160,Z1160⟩,⟨Z1840,Z5532,Z1840,Z1840⟩,⟨Z2628,(R (R Z7414 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z530,Z4003,Z530,Z530⟩,⟨Z1332,Z4821,Z1332,Z1332⟩,⟨(R u109 Z2121 109),(R (R Z6309 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2992,(R (R Z7483 u16 16) u80 80),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3355,Z7797,(R u65 Z68 65)⟩,⟨(R Z771 u80 80),Z4168,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1490 93),Z5062,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u124 Z2285 124),(R Z6868 u64 64),(R u124 Z2285 124),(R u124 Z2285 124)⟩⟩,⟨⟨Z264,Z3582,Z264,Z264⟩,⟨(R u84 Z1034 84),Z4384,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5253,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2514 113),Z7265,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z405 u80 80),Z3823,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1191,Z4656,Z1191,Z1191⟩,⟨Z1866,Z5602,Z1866,Z1866⟩,⟨(R u62 (R u56 Z2736 56) 62),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z554,Z4029,Z554,Z554⟩,⟨Z1368,Z4861,Z1368,Z1368⟩,⟨Z2171,Z6358,Z2171,Z2171⟩,⟨(R u124 Z3033 124),(R Z7571 u24 24),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3428,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z901,Z4209,Z901,Z901⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5105,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2330 45),(R (R Z6941 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u102 Z291 102),Z3637,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u93 Z1077 93),Z4443,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1786 u39 39),Z5425,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2532 49),Z7307,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z477,Z3856,Z477,Z477⟩,⟨Z1241,Z4751,Z1241,Z1241⟩,⟨(R u102 (R Z1973 u101 101) 102),Z5710,(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨(R u56 Z2841 56),(R (R Z7446 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z574,Z4069,Z574,Z574⟩,⟨Z1407,Z4922,Z1407,Z1407⟩,⟨Z2205,(R Z6685 u64 64),Z2205,Z2205⟩,⟨(R u124 Z3091 124),(R Z7641 u24 24),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 (R (R Z3258 u111 111) u125 125) 127),(R (R Z7687 u24 24) u64 64),(R u65 Z23 65)⟩,⟨(R Z614 u80 80),Z4100,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1445,Z4969,Z1445,Z1445⟩,⟨(R Z2240 u111 111),(R (R Z6789 u16 16) u80 80),(R Z2240 u111 111),(R Z2240 u111 111)⟩⟩,⟨⟨Z172,Z3493,Z172,Z172⟩,⟨Z955,Z4317,Z955,Z955⟩,⟨(R u93 Z1591 93),Z5172,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7076 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u103 Z336 103),Z3729,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1134,Z4496,Z1134,Z1134⟩,⟨Z1827,Z5489,Z1827,Z1827⟩,⟨(R u49 Z2590 49),(R (R Z7402 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z507,Z3979,Z507,Z507⟩,⟨Z1311,Z4800,Z1311,Z1311⟩,⟨(R u103 (R u102 Z2060 102) 103),Z6190,(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,⟨Z2946,(R (R Z7469 u16 16) u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3325,Z7741,(R u1 Z40 1)⟩,⟨(R Z718 u80 80),Z4146,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1470 29),Z5006,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2270,Z6841,Z2270,Z2270⟩⟩,⟨⟨(R u1 Z200 1),Z3540,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u84 Z1019 84),Z4351,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1653 u80 80),Z5229,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2496 49),(R (R Z7197 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3767,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R Z1170 u24 24),Z4563,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1848,Z5544,Z1848,Z1848⟩,⟨(R u124 (R u84 Z2663 84) 124),(R (R Z7418 u16 16) u80 80),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z536,Z4007,Z536,Z536⟩,⟨Z1350,Z4831,Z1350,Z1350⟩,⟨Z2136,(R (R Z6318 u16 16) u80 80),Z2136,Z2136⟩,⟨Z3019,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3019,Z3019⟩⟩⟩,⟨⟨⟨Z88,Z3375,Z88,Z88⟩,⟨(R Z776 u111 111),Z4172,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u93 Z1496 93),Z5068,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2297 45),(R (R Z6902 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z276,Z3594,Z276,Z276⟩,⟨(R u84 Z1038 84),Z4400,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1736,Z5263,Z1736,Z1736⟩,⟨(R u113 Z2518 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3832,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1197,Z4676,Z1197,Z1197⟩,⟨Z1870,Z5632,Z1870,Z1870⟩,⟨(R u102 Z2779 102),(R (R Z7434 u16 16) u80 80),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z558,Z4050,Z558,Z558⟩,⟨Z1375,Z4884,Z1375,Z1375⟩,⟨Z2180,(R Z6449 u24 24),Z2180,Z2180⟩,⟨(R u124 Z3079 124),Z7582,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3437,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z907 u20 20),Z4214,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1531 93),Z5116,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2336 45),(R Z6958 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z300,Z3644,Z300,Z300⟩,⟨Z1095,Z4449,Z1095,Z1095⟩,⟨(R u103 Z1796 103),Z5436,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2552 113),Z7325,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z488,Z3868,Z488,Z488⟩,⟨(R u29 Z1255 29),Z4756,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2010 103),Z5733,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z581,Z4074,Z581,Z581⟩,⟨Z1411,Z4926,Z1411,Z1411⟩,⟨Z2211,(R (R Z6749 u16 16) u80 80),Z2211,Z2211⟩,⟨(R u124 Z3096 124),(R (R Z7651 u24 24) u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u127 (R (R Z3263 u111 111) u125 125) 127),Z7706,(R u65 Z27 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4104,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u124 Z1449 124),Z4979,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2246,(R Z6805 u64 64),Z2246,Z2246⟩⟩,⟨⟨(R u84 Z177 84),Z3500,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z960 u20 20),Z4325,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5209,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨Z2473,(R Z7111 u24 24),Z2473,Z2473⟩⟩,⟨⟨Z343,Z3737,Z343,Z343⟩,⟨Z1139,Z4526,Z1139,Z1139⟩,⟨Z1831,Z5511,Z1831,Z1831⟩,⟨(R u113 Z2605 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z511,Z3989,Z511,Z511⟩,⟨Z1321,Z4806,Z1321,Z1321⟩,⟨(R u102 Z2069 102),Z6250,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u62 Z2964 62),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3331,(R Z7753 u64 64),(R u1 Z44 1)⟩,⟨Z722,Z4151,Z722,Z722⟩,⟨(R u29 Z1475 29),Z5016,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2275,Z6848,Z2275,Z2275⟩⟩,⟨⟨(R Z244 u101 101),Z3566,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨(R u84 Z1024 84),Z4371,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1657 u80 80),Z5237,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2504 49),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u49 Z2504 49),(R u49 Z2504 49)⟩⟩,⟨⟨Z385,Z3793,Z385,Z385⟩,⟨Z1177,Z4571,Z1177,Z1177⟩,⟨Z1854,Z5567,Z1854,Z1854⟩,⟨(R u49 Z2682 49),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z543,Z4021,Z543,Z543⟩,⟨Z1354,Z4839,Z1354,Z1354⟩,⟨Z2156,(R (R Z6329 u16 16) u80 80),Z2156,Z2156⟩,⟨(R Z3023 u60 60),Z7499,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3393,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4199,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1502 29),Z5091,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2302 45),(R (R Z6933 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R u102 Z283 102),Z3614,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1042,Z4422,Z1042,Z1042⟩,⟨(R u102 Z1751 102),Z5292,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2523 49),(R (R Z7297 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z455,Z3845,Z455,Z455⟩,⟨(R u84 Z1228 84),Z4737,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u102 Z1963 102),Z5656,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u56 Z2794 56),(R (R Z7438 u16 16) u80 80),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z562,Z4055,Z562,Z562⟩,⟨Z1382,Z4907,Z1382,Z1382⟩,⟨Z2185,Z6522,Z2185,Z2185⟩,⟨(R u124 Z3083 124),Z7612,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3455,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z922 84),Z4227,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1553,Z5122,Z1553,Z1553⟩,⟨(R u109 Z2359 109),(R Z7021 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z314,Z3656,Z314,Z314⟩,⟨(R Z1116 u24 24),Z4470,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u103 Z1808 103),Z5444,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2556 113),(R Z7341 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z495,Z3876,Z495,Z495⟩,⟨(R u29 Z1267 29),Z4762,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u111 111),Z5774,(R (R u103 (R Z2025 u101 101) 103) u111 111),(R (R u103 (R Z2025 u101 101) 103) u111 111)⟩,⟨Z2893,(R (R Z7456 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R Z590 u16 16),Z4078,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1416,Z4932,Z1416,Z1416⟩,⟨Z2218,(R Z6767 u24 24),Z2218,Z2218⟩,⟨(R u124 Z3101 124),(R Z7660 u24 24),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42517 ok42517)
